/* รู้ทาง v4 · joins the road sections (edges) of a route into the one line the app drives on.
   Runs before the app. Sets the globals the app reads: ROUTE_HI, ROUTE_ELEV, CURVES_S, CURVES_N, CORRIDOR, STATIONS, INC_DATA, HOT_DOH, NET_ROUTE.
   v4.4: RT_NET.build(route) does it for any route — one of NET.routes, or a path worked out on the network from where the truck is to
   where it goes (RT_NET.plan) — so the app can change the line it drives on without reloading (a reload loses the GPS and the voice).
   A route is a list of [edge id, 1 forward | -1 backward]; its "S" direction (the app's) is from the first node to the last. A gap between
   two edges (the two roads meet at a junction or an interchange) is bridged with a straight piece and counted in the distance.
   The route is kept in localStorage: "rt304_route" (a route id) or "rt304_path" (a planned path, JSON). */
(function () {
  "use strict";
  if (typeof NET === "undefined") return;
  var get = function (k, d) { try { var v = localStorage.getItem("rt304_" + k); return v === null ? d : v; } catch (e) { return d; } };
  var BIN = NET.bin, O = NET.o;
  var r2 = function (v) { return Math.round(v * 1000) / 1000; };
  var node = function (id) { return NET.nodes[id] || { n: id }; };

  function decode(e) { // [d km along the edge (forward), x, y metres from O]
    var p = [[0, e.hi.x0, e.hi.y0]], j = 0, x = e.hi.x0, y = e.hi.y0;
    if (e.hi.enc) e.hi.enc.split(";").forEach(function (s) { var a = s.split(","); j += +a[0]; x += +a[1]; y += +a[2]; p.push([j * BIN, x, y]); });
    return p;
  }
  var DEC = {};
  var dec = function (id) { return DEC[id] || (DEC[id] = decode(NET.edges[id])); };
  var KY0 = 110574;
  var llAt = function (id, d) { var P = dec(id), k = 1; while (k < P.length - 1 && P[k][0] < d) k++; var a = P[k - 1], b = P[k], f = Math.max(0, Math.min(1, (d - a[0]) / ((b[0] - a[0]) || 1)));
    return [Math.round((a[2] + (b[2] - a[2]) * f + O[1]) / KY0 * 1e5) / 1e5, Math.round((a[1] + (b[1] - a[1]) * f + O[0]) / NET.kx * 1e5) / 1e5]; };
  // fuel stations as places to deliver to (v4.4: the oil depots' trucks deliver to them): on the road, so the way in is the station,
  // on the side the station is (a station with no side is left out). Kind G
  var PUMPS = {};
  var pumpsOf = function (id) {
    if (PUMPS[id]) return PUMPS[id];
    var e = NET.edges[id], out = [];
    (e.sta || []).forEach(function (x) {
      if (x.kind !== "fuel" || !x.side || x.d < 0 || x.d > e.L) return;
      var nm = x.name || x.brand || "ปั๊ม", ll = llAt(id, x.d), flip = { L: "R", R: "L" };
      out.push({ id: "g-" + x.id, n: nm, s: nm.replace(/\s*\([^)]*\)/g, "").replace(/ปิโตรเลียม/g, "").replace(/\s+/g, " ").trim(), sy: nm, k: "G", al: "ปั๊ม ปั๊มน้ำมัน " + (x.brand || "") + (x.grp ? " " + x.grp + " po oil" : ""), town: "", prov: "", br: 0,
        lat: ll[0], lon: ll[1], F: { d: x.d, side: x.side, off: 0, u: 0 }, B: { d: x.d, side: flip[x.side] || x.side, off: 0, u: 0 } });
    });
    return (PUMPS[id] = out);
  };

  // the part of an edge's line between lo and hi (km along it), the ends cut where they fall between two points
  function clipLine(P, lo, hi) {
    if (lo <= 1e-9 && hi >= P[P.length - 1][0] - 1e-9) return P;
    var at = function (d) { var k = 1; while (k < P.length - 1 && P[k][0] < d) k++; var a = P[k - 1], b = P[k], f = Math.max(0, Math.min(1, (d - a[0]) / ((b[0] - a[0]) || 1)));
      return [d, a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f]; };
    var out = [at(lo)];
    P.forEach(function (q) { if (q[0] > lo + 1e-9 && q[0] < hi - 1e-9) out.push(q); });
    out.push(at(hi));
    return out;
  }
  var decXY = function (p) { var x = 0, y = 0; return p.split(";").map(function (t, k) { var a = t.split(","); if (k === 0) { x = +a[0]; y = +a[1]; } else { x += +a[0]; y += +a[1]; } return [x, y]; }); };

  // v4.13 (line 3 round 10, P21; line 6 L6-93): the N leg of a route drives the other way's own ramp where there is one — NET.joints of the
  // reverse movement (pb driven back, then pa driven back), in the route's terms: it leaves pa where that ramp joins it, joins pb where that
  // ramp leaves it, its line run from pa to pb; its bends (as met going N) counted back from where the piece ends (rampBack). Up to v4.12 the
  // return leg drove the outward ramp's line (Korat 304 <-> Hwy 2: the real ramp 125-175 m off it, Nong Khai 547 m; the position jumped
  // 0.6 km; P29 put the whole piece at its tightest bend's speed). A turn with no ramp of its own the other way (Sikhio Hwy 2 -> 201, Ban
  // Phai Hwy 2 -> 23, 304 onto D) keeps the outward ramp and its "cr", as before
  var jkey = function (pa, pb) { return pa[0] + "." + (pa[1] > 0 ? "t" : "f") + ">" + pb[0] + "." + (pb[1] > 0 ? "f" : "t"); };
  var rkey = function (pa, pb) { return jkey([pb[0], -pb[1]], [pa[0], -pa[1]]); };
  var JR = {}, CUR = null;
  var jointFor = function (pa, pb, back) {
    var J = NET.joints && NET.joints[jkey(pa, pb)]; if (!back || !NET.joints) return J;
    var k = rkey(pa, pb), V = NET.joints[k]; if (!V) return J;
    return JR[k] || (JR[k] = { o: V.i, i: V.o, P: decXY(V.p).reverse(), u: V.u, m: V.m, dl: V.dl, vc: V.c || "", sig: V.sig, ln: V.ln, lnL: V.lnL, rev: k });
  };
  // (line 1R, v4.45 release · line 1I v4.41 ข้อ 7 · แม่งาน 30 Oct 2026: A) route km on the data's 3-decimal grid when the float sum is within
  // 1e-9 of it, so a section cut into more pieces gives the same km: v4.41 cut E1q at jh204 / e290 (E1q E1j E1k), korat-prathai207 going S
  // reached L2 at 66.22500000000001 (5.6 + 49.3 + 11.325 = 66.225 before), its bend at Prathai (L2 36.38) at 102.60500000000002, "102.61" to
  // two decimals (fmtC) where it was "102.60", and the light there (102.635, 30 m into the bend, P77) lost "ไฟแดงหลังโค้ง". A km off the grid
  // (a joint's length) is as before
  var snap = function (v) { var r = Math.round(v * 1000) / 1000; return Math.abs(v - r) < 1e-9 ? r : v; };
  function build(R, leg) {
    var back = leg === "N"; CUR = R;
    // route km: each edge starts where the one before it ends, plus the piece across the junction. v4.6 (line 6 L6-51): where the network
    // has the real road for the turn (NET.joints, tools/net_joints.py: OSRM's route through the interchange), an edge is driven only up to
    // where that road leaves it ("o") and the next from where it joins ("i"), with the joint's line in between; elsewhere a straight piece
    var segs = [], pts = [], endD = 0, i, n0 = R.path.length, lo = [], hi = [], jp = [], ju = [];
    R.path.forEach(function (pe, k) { lo[k] = 0; hi[k] = NET.edges[pe[0]].L; jp[k] = null; ju[k] = 0;
      // (v4.74) a stop of "ไปไหน": the way drives the section up to it or on from it only ([id, dir, lo, hi], src/ui.js wayVia)
      if (pe.length > 3) { lo[k] = Math.max(0, Math.min(+pe[2] || 0, hi[k])); hi[k] = Math.max(lo[k], Math.min(+pe[3], hi[k])); } });
    for (i = 1; i < n0; i++) {
      var pa = R.path[i - 1], pb = R.path[i], J = jointFor(pa, pb, back);
      if (!J) continue;
      if (pa[1] > 0) hi[i - 1] = Math.min(hi[i - 1], J.o); else lo[i - 1] = Math.max(lo[i - 1], J.o);
      if (pb[1] > 0) lo[i] = Math.max(lo[i], J.i); else hi[i] = Math.min(hi[i], J.i);
      jp[i] = J.P || decXY(J.p); ju[i] = J.u ? 1 : 0; // v4.9: a joint that comes back along itself (the U-turn onto 224 at Korat)
    }
    R.path.forEach(function (pe, k) {
      var e = NET.edges[pe[0]], fwd = pe[1] > 0, P = clipLine(dec(pe[0]), lo[k], hi[k]);
      P = fwd ? P.map(function (q) { return [q[0] - lo[k], q[1], q[2]]; }) : P.slice().reverse().map(function (q) { return [hi[k] - q[0], q[1], q[2]]; });
      var gap = 0, off = 0;
      if (pts.length) {
        var last = pts[pts.length - 1], lx = last[1], ly = last[2], acc = 0;
        if (jp[k]) jp[k].forEach(function (q) {
          acc += Math.hypot(q[0] - lx, q[1] - ly) / 1000; lx = q[0]; ly = q[1];
          var jj = Math.round((endD + acc) / BIN); if (jj > pts[pts.length - 1][0]) pts.push([jj, Math.round(q[0]), Math.round(q[1])]);
        });
        var tail = Math.hypot(P[0][1] - lx, P[0][2] - ly) / 1000;
        gap = acc + tail;
        if (gap <= 0.005) { P = P.slice(1); gap = 0; } else if (jp[k] && tail <= 0.002) P = P.slice(1); // the joint ends on the edge's first point
        off = snap(endD + gap);
      }
      P.forEach(function (q) { var jj = Math.round((off + q[0]) / BIN); if (pts.length && jj < pts[pts.length - 1][0]) jj = pts[pts.length - 1][0]; pts.push([jj, Math.round(q[1]), Math.round(q[2])]); });
      endD = snap(off + (hi[k] - lo[k]));
      segs.push({ e: e, fwd: fwd, off: off, end: endD, gap: gap, k: k, lo: lo[k], hi: hi[k], joint: !!jp[k], u: ju[k], cutLo: lo[k] > 1e-9, cutHi: hi[k] < e.L - 1e-9 });
    });
    var L = endD;
    // edge km (forward) <-> route km
    var map = function (s, x) { return s.fwd ? s.off + (x - s.lo) : s.off + (s.hi - x); };
    // what an edge has beyond where the route leaves or joins it is not on the route (only at a cut end; an uncut end is as before)
    var turnA = function (a, fwd) { if (fwd) return a; a -= 180; return a <= -180 ? a + 360 : a; };
    var inR = function (s, x) { return !(s.cutLo && x < s.lo - 0.02) && !(s.cutHi && x > s.hi + 0.02); };
    var clip = function (s, a, b) { var a2 = s.cutLo ? Math.max(a, s.lo) : a, b2 = s.cutHi ? Math.min(b, s.hi) : b; return b2 < a2 - 1e-9 ? null : [a2, b2]; };

    // centreline
    var enc = [], p0 = pts[0];
    for (i = 1; i < pts.length; i++) enc.push((pts[i][0] - pts[i - 1][0]) + "," + (pts[i][1] - pts[i - 1][1]) + "," + (pts[i][2] - pts[i - 1][2]));
    window.ROUTE_HI = { o: [O[0] + p0[1], O[1] + p0[2]], bin: BIN, enc: enc.join(";"), kx: NET.kx };

    // elevation every 100 m (v4.26: a piece of a cut with "elo" in tools/net_build.py SPLITS starts at the uncut edge's sample at or
    // before the cut, elo tenths of 100 m before it)
    var single = segs.length === 1 && segs[0].fwd && !segs[0].cutLo && !segs[0].cutHi && !segs[0].e.elo;
    var EV = {}; segs.forEach(function (s) { EV[s.e.id] = s.e.elev.split(",").map(Number); });
    var elevEdge = function (s, x) { var a = EV[s.e.id], u = Math.max(0, Math.min(a.length - 1, x * 10 + (s.e.elo || 0))), q = Math.floor(u), f = u - q; return q >= a.length - 1 ? a[a.length - 1] : a[q] * (1 - f) + a[q + 1] * f; };
    if (single) window.ROUTE_ELEV = segs[0].e.elev;
    else {
      var ev = [], n = Math.round(L * 10) + 1, si = 0;
      for (i = 0; i < n; i++) {
        var d = i / 10;
        while (si < segs.length - 1 && d > segs[si].end + 1e-9) si++;
        var s = segs[si], v;
        if (d < s.off - 1e-9 && si > 0) { // in the joint before this edge
          var pv = segs[si - 1], a = elevEdge(pv, pv.fwd ? pv.hi : pv.lo), b = elevEdge(s, s.fwd ? s.lo : s.hi), f = (d - pv.end) / ((s.off - pv.end) || 1);
          v = a + (b - a) * Math.max(0, Math.min(1, f));
        } else { var t = Math.max(0, Math.min(s.hi - s.lo, d - s.off)); v = elevEdge(s, s.fwd ? s.lo + t : s.hi - t); }
        ev.push(Math.round(v * 10) / 10);
      }
      window.ROUTE_ELEV = ev.join(",");
    }

    // curves: S = as seen going from the first node to the last, N = the other way; both in route km
    var curveList = function (str, s, drop) {
      if (!str) return [];
      return str.split(";").filter(Boolean).map(function (c) {
        var a = c.split(","), da = +a[2], sp = clip(s, +a[0], +a[1]);
        if (!sp || !inR(s, da)) return null; // a bend on the part of the edge the route leaves before (or joins after)
        // (line 3 round 28, P107) the half of a split bend at a cut end the route crosses straight onto another section (dropN / dropS below)
        if (drop && ((drop.lo && s.lo <= 1e-9 && +a[0] <= 0.003 && +a[1] <= 0.12) || (drop.hi && s.hi >= s.e.L - 1e-9 && +a[1] >= s.e.L - 0.003 && +a[0] >= s.e.L - 0.12))) return null;
        var x0 = map(s, sp[0]), x1 = map(s, sp[1]), xa = map(s, da);
        // (v4.11, P24) a bend at a roundabout (OSRM's, ± 150 m): flagged "o" (8th field)
        var rb = (s.e.rb || []).some(function (r) { return +a[0] - 0.15 <= r && r <= +a[1] + 0.15; });
        return [Math.min(x0, x1), Math.max(x0, x1), xa, a[3], a[4], a[5], a[6]].concat(rb ? ["o"] : []);
      }).filter(Boolean);
    };
    // (line 3 round 28, P107) a route straight across a cut onto a third section, at the node (no joint; OSRM's own line of the movement has
    // no bend there: NET.nodeS, tools/net_joints.py NODE0): the bend that tools/net_build.py split_edge put on both pieces of the cut (P27) is
    // the through road's own turn, not the route's — v4.31 cut Hwy 23 inside its turn onto the 291 bypass at Maha Sarakham (R 42 89°), Hwy 12
    // inside its left turn from Khon Kaen at the Yang Talat crossroads (R 57 66°) and Hwy 22 inside its left turn from Udon at the 241 junction
    // (R 43 89°): Hwy 213 / 241 run straight on there (OSRM, OSM), and the sign read 30 / 25 / 30 or 35 / 30 / 35 with a tractor's
    // "โค้ง…หักศอก" on a straight road. Per way (S: the movement, N: the movement back)
    var NS = {}; (NET.nodeS || []).forEach(function (q) { NS[q] = 1; });
    var cutEnd = function (id, end) { return [NET.split || {}, NET.splitK || {}].some(function (M) { return Object.keys(M).some(function (q) { var P = M[q], i = P.indexOf(id); return i >= 0 && (end === "t" ? i < P.length - 1 : i > 0); }); }); }; // (line 6 round 30: + NET.splitK, D's cuts)
    var dropS = segs.map(function () { return {}; }), dropN = segs.map(function () { return {}; });
    if (NET.nodeS) segs.forEach(function (s, k) { if (!k || s.joint) return; var pa = R.path[k - 1], pb = R.path[k], ea = pa[1] > 0 ? "t" : "f", eb = pb[1] > 0 ? "f" : "t";
      [[jkey(pa, pb), dropS], [rkey(pa, pb), dropN]].forEach(function (x) { if (!NS[x[0]]) return;
        if (cutEnd(pa[0], ea)) x[1][k - 1][ea === "t" ? "hi" : "lo"] = true;
        if (cutEnd(pb[0], eb)) x[1][k][eb === "f" ? "lo" : "hi"] = true; }); });
    var CS = [], CN = [];
    segs.forEach(function (s, k) {
      // cF: bends as met going forward along the edge; cB: going backward (direction letters already flipped)
      CS = CS.concat(curveList(s.fwd ? s.e.cF : s.e.cB, s, dropS[k]));
      CN = CN.concat(curveList(s.fwd ? s.e.cB : s.e.cF, s, dropN[k]));
    });
    // v4.11 (P20; user 18 Oct 2026, answer 1 "ข"): the bends of the ramps — NET.joints "c", found on the line driven over the joint (the
    // corner where the ramp leaves the road included), and "cr", the other way's ramp for the return leg — in route km, flagged as a
    // ramp's (8th field); a section's own bend where a ramp's bend is goes (the ramp's is on the line the truck drives)
    var rampList = function (str, base) { return (str ? str.split(";") : []).filter(Boolean).map(function (c) { var a = c.split(",");
      return [base + +a[0], base + +a[1], base + +a[2], a[3], a[4], a[5], a[6], 1]; }).filter(function (c) { return c[1] > 0 && c[0] < L; }); };
    var RS = [], RN = [];
    // (P21) the N leg on the other way's own ramp: its bends, counted back from where the piece ends (km from that ramp's start)
    var rampBack = function (str, end) { return (str ? str.split(";") : []).filter(Boolean).map(function (c) { var a = c.split(",");
      return [end - +a[1], end - +a[0], end - +a[2], a[3], a[4], a[5], a[6], 1]; }).filter(function (c) { return c[1] > 0 && c[0] < L; }); };
    segs.forEach(function (s, k) { if (!k || !s.joint) return; var J = jointFor(R.path[k - 1], R.path[k], back);
      if (J && J.rev) RN = RN.concat(rampBack(J.vc, s.off));
      // (v4.15, line 3 round 11, P41) no ramp of its own the other way and no "cr": the way back drives this ramp's line backwards (Sikhio
      // 201 -> Hwy 2, Ban Phai 23 -> Hwy 2 north, 304 in Pak Thong Chai), so its bends are this line's own, met the other way (L <-> R) — the
      // sign stayed 80/60 through Sikhio's 98-118° (R 125 / 138) and 60 through Ban Phai's 108° (R 85)
      else if (J) { RS = RS.concat(rampList(J.c, segs[k - 1].end));
        RN = RN.concat(J.cr || !J.c ? rampList(J.cr, segs[k - 1].end) : rampList(J.c, segs[k - 1].end).map(function (c) { return c.slice(0, 3).concat([c[3] === "L" ? "R" : "L"], c.slice(4)); })); } });
    // (v4.20 draft, line 3 round 17, P73) a turn at the node itself — no joint, the two sections meet where the route turns (NET.nodec,
    // tools/net_joints.py NODE: OSRM's own bend there, km from the node): in route km at the node, flagged as a ramp's like a joint's bends
    // (Talat Khae, Hwy 2 northbound right onto Hwy 206; Ban Phai, Hwy 2 northbound right onto Hwy 23, and Hwy 23 right onto Hwy 2 northbound)
    if (NET.nodec) segs.forEach(function (s, k) { if (!k || s.joint) return; var d = segs[k - 1].end;
      RS = RS.concat(rampList(NET.nodec[jkey(R.path[k - 1], R.path[k])], d)); RN = RN.concat(rampBack(NET.nodec[rkey(R.path[k - 1], R.path[k])], d)); });
    var over = function (l, r) { return l.filter(function (c) { return !r.some(function (q) { return c[0] < q[1] && c[1] > q[0]; }); }).concat(r); };
    // (line 3 round 27, P105) a bend that tools/net_build.py split_edge put on both pieces of a cut (P27) is one bend again on a route straight
    // through the cut: the two parts meet end to end with the same side, radius and turn — v4.30 cut P2 (Hwy 23) inside its turn onto the
    // Yasothon bypass, and a tractor going back to Roi Et got "โค้งขวาหักศอก" twice for the one corner (R 50 75°). The apex: the part's whose
    // apex is not at the cut
    var rejoin = function (l) { l.sort(function (a, b) { return a[0] - b[0]; }); var out = [];
      l.forEach(function (c) { var p = out[out.length - 1];
        // (v4.65) a roundabout's bend (8th field "o") as well: both parts flagged (tools/net_build.py split_edge puts the roundabout on both pieces)
        if (p && p.length === c.length && (p.length === 7 || (p.length === 8 && p[7] === c[7])) && Math.abs(p[1] - c[0]) <= 0.002 && p[3] === c[3] && p[4] === c[4] && p[5] === c[5] && p[6] === c[6])
          out[out.length - 1] = [p[0], c[1], Math.abs(p[2] - p[1]) <= 0.002 ? c[2] : p[2]].concat(p.slice(3));
        else out.push(c); });
      return out; };
    CS = rejoin(over(CS, RS)); CN = rejoin(over(CN, RN));
    var fmtC = function (l) { return l.sort(function (a, b) { return a[0] - b[0]; }).map(function (c) { return c[0].toFixed(2) + "," + c[1].toFixed(2) + "," + c[2].toFixed(2) + "," + c.slice(3).join(","); }).join(";"); };
    var one = single && !segs[0].e.rb; // (v4.11: a roundabout's bend is flagged in curveList)
    window.CURVES_S = one ? segs[0].e.cF : fmtC(CS);
    window.CURVES_N = one ? segs[0].e.cB : fmtC(CN);

    // the corridor: waypoints, roads, km posts, town zones, and the places the team checked by hand
    var cor = { L: r2(L), wps: [], roads: [], amp: [], km: [], towns: [], zones: [], ramps: [], tunnel: null, places: [], offhot: [], signals: { S: [], N: [] }, dests: [], nolane: { S: [], N: [] }, rail: [], jx: [], gx: [], lanes: [], lanesV: [], und: [], clear: { S: [], N: [] }, utAlt: { S: [], N: [] },
      route: { id: R.id, n: R.n, roads: R.roads, dest: R.dest, plan: R.plan || null } };
    // one waypoint per place: the same name within 1 km (a junction bridged by a short piece) or any two within 300 m
    var RC78 = /^(y\d{4}x\d\d[ab]|v\d{1,4}[ab]|v\d{4}x\d\d[ab])/; // (v4.78 P78) a road's cut node (RC66): it never keeps a waypoint's place from a node of the network 0.3 km on (Prasat's ps214 on Hwy 24, 0.3 km past สร.2019's cut)
    var addWp = function (w) { if (!w.dest) delete w.dest; if (!w.ns) delete w.ns; for (var q = 0; q < cor.wps.length; q++) { var o = cor.wps[q], dd = Math.abs(o.d - w.d); if (dd < 0.3 || (o.n === w.n && dd < 1)) { if (o.id && w.id && RC78.test(o.id) && !RC78.test(w.id) && NET.nodes[w.id] && !NET.nodes[w.id].mj) { if (/^แยก/.test(o.n) || !/^แยก/.test(w.n)) { o.n = w.n; o.d = w.d; } o.id = w.id; if (w.ns) o.ns = 1; if (w.dest) o.dest = true; return; } if (/^แยก/.test(o.n) && !/^แยก/.test(w.n)) { o.n = w.n; o.d = w.d; if (w.id) o.id = w.id; if (w.ns) o.ns = 1; }  /* (v4.42) a town the signs pass over keeps it at a junction (หินดาด at hd206) */ /* (v4.29) a town over a junction 0.3 km off */ if (w.dest) o.dest = true; if (w.id && !o.id) o.id = w.id; return; } } cor.wps.push(w); };
    var ends = function (s) { return s.fwd ? [s.e.from, s.e.to] : [s.e.to, s.e.from]; };
    segs.forEach(function (s, k) {
      var ft = ends(s), first = k === 0, lastSeg = k === segs.length - 1;
      var nf = node(ft[0]), nt = node(ft[1]);
      // (v4.6: across a joint the two ends are one place, however long the joint: Korat, the end of 304 and Hwy 2 2.8 km apart along the
      // ramps; Sikhio 1.35 km. The place is where the route leaves the first road)
      var pe = k > 0 ? node(ends(segs[k - 1])[1]) : null;
      // (v4.9: a route of the list can name its first and last node, R.names: Korat – Buriram starts at the 224 fork, "นครราชสีมา")
      var nmF = (first && R.names && R.names[ft[0]]) || nf.n, nmT = (lastSeg && R.names && R.names[ft[1]]) || nt.n;
      // (line 6 round 30) no waypoint at a quiet node inside the route (D cut at Kabin Buri before Hwy 33 meets it: src/build2.py D_CUTS)
      // (v4.36, line 1C) nor at a place node the route only passes through along a road it cuts (NET.nodes nst: pt207 on Hwy 202, W2a W2c): the
      // route's signs name the towns on 202 as before the cut ("บัวใหญ่", not "ประทาย (แยก ทล.202–207)" 83 km on); a route that ends there keeps it
      var nsT = function (n_, e_) { return !!(n_.nst && n_.nst.indexOf(e_) >= 0); };
      if (!(pe && s.joint && pe.n === nf.n) && !(nf.quiet && !first) && !(nsT(nf, s.e.id) && !first)) addWp({ d: r2(s.off), n: nmF, dest: first || !!nf.dest, id: ft[0] });
      (s.e.wps || []).forEach(function (w) { if (inR(s, w.d)) addWp({ d: r2(map(s, w.d)), n: w.n, dest: !!w.dest, ns: w.ns }); });
      if (!(nt.quiet && !lastSeg) && !(nsT(nt, s.e.id) && !lastSeg)) addWp({ d: r2(s.end), n: nmT, dest: lastSeg || !!nt.dest, id: ft[1] });
      (s.e.roads || []).forEach(function (r) { var sp = clip(s, r.d0, r.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); cor.roads.push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), ref: r.ref }); });
      // (v4.58, user 12 Nov 2026 08:46) the districts along the edge (tools/amphoe.py): the top-left sign names the one the truck is in
      (s.e.amp || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); cor.amp.push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), n: z.n }); });
      (s.e.km || []).forEach(function (m) {
        var sp = clip(s, m.d0, m.d1); if (!sp) return;
        var kk = function (x, k) { return x === (k ? m.d1 : m.d0) ? (k ? m.k1 : m.k0) : Math.round((m.k0 + (m.k1 - m.k0) * (x - m.d0) / ((m.d1 - m.d0) || 1)) * 1000) / 1000; };
        var a = map(s, sp[0]), b = map(s, sp[1]), k0 = kk(sp[0], 0), k1 = kk(sp[1], 1), o = a <= b ? { d0: r2(a), d1: r2(b), k0: k0, k1: k1 } : { d0: r2(b), d1: r2(a), k0: k1, k1: k0 };
        if (m.approx) o.approx = true; cor.km.push(o); });
      (s.e.towns || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); cor.towns.push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), rigid: z.rigid, tow: z.tow, name: z.name }); });
      // hand-checked places: positions for both directions; the Pu Thon descent, its check-in stop and ramps only going down (forward)
      (s.e.zones || []).forEach(function (z) {
        if (z.dir && !s.fwd) return;
        var sp = clip(s, Math.min(z.from, z.to), Math.max(z.from, z.to)); if (!sp) return;
        var a = map(s, sp[0]), b = map(s, sp[1]), o = Object.assign({}, z, { from: r2(Math.min(a, b)), to: r2(Math.max(a, b)) });
        if (z.hot) { var h0 = map(s, z.hot[0]), h1 = map(s, z.hot[1]); o.hot = [r2(Math.min(h0, h1)), r2(Math.max(h0, h1))]; }
        if (z.down) o.down = (z.down === "F") === s.fwd ? "S" : "N"; // (line 3 round 28, P110) the route's way it is a descent on
        cor.zones.push(o);
      });
      if (s.e.ramps && s.fwd) s.e.ramps.forEach(function (x) { if (inR(s, x)) cor.ramps.push(r2(map(s, x))); });
      if (s.e.tunnel && clip(s, s.e.tunnel.d0, s.e.tunnel.d1)) { var t0 = map(s, s.e.tunnel.d0), t1 = map(s, s.e.tunnel.d1); cor.tunnel = { d0: r2(Math.min(t0, t1)), d1: r2(Math.max(t0, t1)) }; }
      (s.e.places || []).forEach(function (p) { if (inR(s, p.d)) cor.places.push({ d: r2(map(s, p.d)), n: p.n }); });
      (s.e.offhot || []).forEach(function (h) { var sp = clip(s, h.d0, h.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); cor.offhot.push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), name: h.name }); });
      // no-lane-change zones (v4.1, the traffic officer's order at Noen Klang Dong): per direction of travel
      if (s.e.nolane) ["F", "B"].forEach(function (k2) { (s.e.nolane[k2] || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]);
        cor.nolane[(k2 === "F") === s.fwd ? "S" : "N"].push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), rule: z.rule }); }); });
      // places to deliver to (v4.1): the way in for each direction of travel on the route (S = the route's way), side as seen going that way
      (s.e.dests || []).concat(pumpsOf(s.e.id)).forEach(function (x) {
        var a = s.fwd ? x.F : x.B, b = s.fwd ? x.B : x.F, o = { id: x.id, n: x.n, s: x.s, sy: x.sy, k: x.k, al: x.al, town: x.town, prov: x.prov, br: x.br || 0, ds: x.ds || 0, cn: x.cn || 0, nv: x.nv || 0, ck: x.ck || 0, lat: x.lat, lon: x.lon };
        if (a && inR(s, a.d)) o.S = { d: r2(map(s, a.d)), side: a.side, off: a.off, u: a.u, st: a.st || 0 };
        if (b && inR(s, b.d)) o.N = { d: r2(map(s, b.d)), side: b.side, off: b.off, u: b.u, st: b.st || 0 };
        if (!o.S && !o.N) return;
        // (v4.9: a place whose ways in are on two pieces of a cut edge — Korat, the markets reached from the 224 fork — is one place)
        var tw = cor.dests.find(function (y) { return y.id === o.id; });
        if (tw) { if (o.S && !tw.S) tw.S = o.S; if (o.N && !tw.N) tw.N = o.N; } else cor.dests.push(o);
      });
      // traffic lights (v4.1): F = met going the edge's way, B = the other way (the nodes of each direction's own route)
      if (s.e.sig) { (s.fwd ? s.e.sig.F : s.e.sig.B).forEach(function (x) { if (inR(s, x)) cor.signals.S.push(r2(map(s, x))); }); (s.fwd ? s.e.sig.B : s.e.sig.F).forEach(function (x) { if (inR(s, x)) cor.signals.N.push(r2(map(s, x))); }); }
      // level crossings (v4.11): one place for both directions · (v4.13, P32) on a divided road each direction where its own carriageway
      // crosses: d for the route's way (S), dN coming back (the edge's "dB" is met going the edge's other way)
      (s.e.rail || []).forEach(function (x) { if (inR(s, x.d) && !cor.rail.some(function (y) { return y.id === x.id; })) { var xb = x.dB == null ? x.d : x.dB;
        cor.rail.push({ d: r2(map(s, s.fwd ? x.d : xb)), dN: r2(map(s, s.fwd ? xb : x.d)), n: x.n, id: x.id, bar: x.bar, a: x.a == null ? 90 : turnA(x.a, s.fwd) }); } });
      // (v4.12; user 18 Oct 2026 13:56, 14:10) side roads, bridges and underpasses for the road picture (no alert): the edge keeps them in
      // 10 m units as "d,a,c;..." and "d0,d1,K,a;..."; an angle is turned round on a piece driven the other way
      if (s.e.jx) s.e.jx.split(";").forEach(function (t) { var q = t.split(","), d = +q[0] / 100; if (inR(s, d)) cor.jx.push([r2(map(s, d)), turnA(+q[1], s.fwd), +q[2]]); });
      if (s.e.gx) s.e.gx.split(";").forEach(function (t) { var q = t.split(","), sp = clip(s, +q[0] / 100, +q[1] / 100); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]);
        cor.gx.push([r2(Math.min(a, b)), r2(Math.max(a, b)), q[2], turnA(+q[3] || 0, s.fwd)]); });
      // (v4.16, user 22 Oct 2026 "ทางจริงทีกี่เลนก็แสดงตามจริงเลย") the Department's lanes for the road picture: [d0, d1, lanes both ways,
      // median 1/0, median m, lane m]; a ramp piece between two sections (a joint): one lane, one way ([.., 1] at the end)
      (s.e.lanes || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); if (Math.abs(b - a) < 0.005) return;
        var row = [Math.round(Math.min(a, b) * 1000) / 1000, Math.round(Math.max(a, b) * 1000) / 1000, z.n, z.div, z.dw, z.w]; cor.lanes.push(row); cor.lanesV.push(row); });
      // (v4.23 draft, line 4 round 18 L4-37) no lane row of the Department and OpenStreetMap one way for both directions (tools/net_build.py
      // und_for): ข้อ 5 in src/core.js buildRoadCaps; not for the road picture
      (s.e.und || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp) return; var a = map(s, sp[0]), b = map(s, sp[1]); if (Math.abs(b - a) < 0.005) return;
        cor.und.push({ d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)) }); });
      // (v4.24, user 24 Oct 2026 07:20) height limits (tools/net_build.py clear_for): per direction of travel — an item of one way of a
      // divided road ("leg" F: met going the edge's way) only on that way; a U-turn under the road ("ut") for both
      (s.e.clr || []).forEach(function (z) { var sp = clip(s, z.d0, z.d1); if (!sp && !(z.d0 === z.d1 && inR(s, z.d0))) return; sp = sp || [z.d0, z.d1];
        var a = map(s, sp[0]), b = map(s, sp[1]), o = { d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)), k: z.k, n: z.n, id: z.id };
        if (z.h != null) o.h = z.h; if (z.h2 != null) o.h2 = z.h2; if (z.hgv) o.hgv = 1; if (z.km != null) o.km = z.km; // (P81) a U-turn bridge's km
        ["S", "N"].forEach(function (lg) { if (z.leg && (z.leg === "F") !== ((lg === "S") === s.fwd)) return;
          if (!cor.clear[lg].some(function (y) { return y.id === o.id; })) cor.clear[lg].push(Object.assign({}, o)); }); });
      // (v4.24, line 7 round 24 L7-69) where a big truck turns instead of the U-turns under the road past a place on the right (net_build
      // "utAlt": Ubon's ring road going to Dong U Phueng, the roundabout): per direction of travel, its place along the line even past a
      // piece cut at the place (a trip to it ends at its way in)
      (s.e.utAlt || []).forEach(function (x) { ["S", "N"].forEach(function (lg) { if ((x.leg === "F") !== ((lg === "S") === s.fwd)) return;
        cor.utAlt[lg].push({ d: r2(map(s, x.d)), n: x.n }); }); });
      if (k > 0 && s.joint && s.gap > 0.02) {
        var j0 = segs[k - 1].end, j1 = s.off, jr = [Math.round(j0 * 1000) / 1000, Math.round(j1 * 1000) / 1000, 1, 0, 0, 4, 1], JL = jointFor(R.path[k - 1], R.path[k], back);
        cor.lanes.push(jr);
        // (line 6 rounds 12 and 14, L6-119) the picture (lanesV, view.js) draws the one ramp lane only where OSRM's road has no name; a named
        // stretch the lanes of the road it is on (tools/net_joints.py "ln", km along the joint's line; the other way's own ramp counted back
        // from where the piece ends, as its bends), none where that road has no data (the picture of a road with no data). The rules
        // (RCAPS, laneRoom) keep the one-lane row above, as before
        if (JL && JL.ln) { var f = s.gap / (JL.lnL || s.gap);
          JL.ln.forEach(function (z) { var a = JL.rev ? j1 - z[1] * f : j0 + z[0] * f, b = JL.rev ? j1 - z[0] * f : j0 + z[1] * f;
            // (v4.20, L4-29) [.., ramp, 1]: a frontage road (tools/net_joints.py PAR), ข้อ 7 in src/core.js buildRoadCaps
            cor.lanesV.push([Math.round(Math.max(j0, a) * 1000) / 1000, Math.round(Math.min(j1, b) * 1000) / 1000].concat(z.slice(2, 6), z[6] || z[7] ? [z[6] ? 1 : 0] : [], z[7] ? [1] : [])); }); }
        else cor.lanesV.push(jr);
      }
    });
    cor.lanes.sort(function (a, b) { return a[0] - b[0]; }); cor.lanesV.sort(function (a, b) { return a[0] - b[0]; });
    cor.rail.sort(function (a, b) { return a.d - b.d; });
    ["S", "N"].forEach(function (lg) { cor.clear[lg].sort(function (a, b) { return a.d0 - b.d0; }); });
    cor.jx.sort(function (a, b) { return a[0] - b[0]; }); cor.gx.sort(function (a, b) { return a[0] - b[0]; });
    // (v4.10, L6-67) the places reached from a joint's own line, at their point on it (the S direction: the route's way)
    segs.forEach(function (s, k) { if (!k || !s.joint || back) return; var pa = R.path[k - 1], pb = R.path[k], key = pa[0] + "." + (pa[1] > 0 ? "t" : "f") + ">" + pb[0] + "." + (pb[1] > 0 ? "f" : "t");
      jointDests(key).forEach(function (q) { if (cor.dests.some(function (o) { return o.id === q.id; })) return; var x = q.p;
        cor.dests.push({ id: x.id, n: x.n, s: x.s, sy: x.sy, k: x.k, al: x.al, town: x.town, prov: x.prov, br: x.br || 0, ds: x.ds || 0, lat: x.lat, lon: x.lon, S: { d: r2(segs[k - 1].end + q.s), side: q.side, off: q.off, u: q.u }, onJoint: key }); }); });
    // (v4.14, P40; line 7 round 14) the lights on a joint's own line ("sig": km from where it starts): the S way meets those of its joint;
    // the N leg on the other way's own ramp (P21) meets that ramp's, counted back from where the piece ends; a return leg on the outward
    // ramp meets none of them (they face the other way)
    segs.forEach(function (s, k) { if (!k || !s.joint) return; var J = jointFor(R.path[k - 1], R.path[k], back); if (!J || !J.sig) return;
      J.sig.forEach(function (x) { if (J.rev) cor.signals.N.push(r2(s.off - x)); else if (!back) cor.signals.S.push(r2(segs[k - 1].end + x)); }); });
    // one light per junction: OpenStreetMap often has a node for each stop line — (v4.13, line 6 L6-96) the first one met each way: going S
    // the smallest d of a run of nodes ≤ 80 m apart, going N the largest (it kept the smallest both ways: on 27 of 109 junctions the light
    // going N was drawn, and its warning aimed, 10-70 m past the first stop line; at Udon's north ring junction its "light past a bend" was the turn after the stop line)
    ["S", "N"].forEach(function (k) { cor.signals[k] = cor.signals[k].sort(function (a, b) { return a - b; }).filter(function (x, q, a) { return k === "S" ? !q || x - a[q - 1] > 0.08 : q === a.length - 1 || a[q + 1] - x > 0.08; }); });
    cor.wps.sort(function (a, b) { return a.d - b.d; });
    // neighbouring sections of the same road are one
    var rd = [];
    cor.roads.sort(function (a, b) { return a.d0 - b.d0; }).forEach(function (r) { var l = rd[rd.length - 1]; if (l && l.ref === r.ref && r.d0 - l.d1 < 1) l.d1 = Math.max(l.d1, r.d1); else rd.push(r); });
    // the joints between edges belong to the road before them
    for (i = 1; i < rd.length; i++) if (rd[i].d0 > rd[i - 1].d1) rd[i - 1].d1 = rd[i].d0;
    cor.roads = rd;
    // (v4.58) the districts the same way: one run per district where two edges meet inside it, the joint to the one before it
    // (two runs of one district next to each other are one, however long the joint between them: Hwy 2 -> 362 at Saraburi; a joint up to
    // 5 km belongs to the district before it)
    var am = []; cor.amp.sort(function (a, b) { return a.d0 - b.d0; }).forEach(function (r) { var l = am[am.length - 1]; if (l && l.n === r.n && r.d0 - l.d1 < 5) l.d1 = Math.max(l.d1, r.d1); else am.push(r); });
    for (i = 1; i < am.length; i++) if (am[i].d0 > am[i - 1].d1 && am[i].d0 - am[i - 1].d1 < 5) am[i - 1].d1 = am[i].d0;
    if (am.length) { am[0].d0 = 0; am[am.length - 1].d1 = Math.max(am[am.length - 1].d1, r2(L)); } // (the route's ends: its first and last district)
    cor.amp = am;
    cor.km.sort(function (a, b) { return a.d0 - b.d0; });
    // one zone per town where two edges meet inside it (v4.5: Ban Phai, where E1 is cut at the Hwy 23 junction)
    var tw = [];
    // (v4.6: also across a joint inside the town — Korat, the ramps between 304 and Hwy 2; Ban Phai, the slip road onto Hwy 23)
    var inJoint = function (a, b) { return segs.some(function (s, k) { return k > 0 && s.joint && a >= segs[k - 1].end - 0.05 && b <= s.off + 0.05; }); };
    cor.towns.sort(function (a, b) { return a.d0 - b.d0; }).forEach(function (z) { var l = tw[tw.length - 1];
      if (l && l.name === z.name && (z.d0 - l.d1 < 0.05 || inJoint(l.d1, z.d0))) l.d1 = Math.max(l.d1, z.d1); else tw.push(Object.assign({}, z)); });
    cor.towns = tw;
    cor.br = branches(R, segs, pts, back);
    cor.tn = turns(R, segs, pts, back, cor); // (L6-147) where the route turns itself, this leg
    // (v4.24, user 24 Oct 2026 "ค ไม่รู้ ใช้ทางบนดินไว้ก่อน") where the truck keeps left onto the surface road beside a tunnel the map closes
    // to trucks (Khon Kaen's สี่แยกสามเหลี่ยม, tools/net_build.py "atgrade"): the same yellow-edged sign, "↰ ทางบนดิน ไม่ลงอุโมงค์" — on the
    // screen only (line 7 round 24 L7-63; the user's rule for junction signs)
    (function () { var lg = back ? "N" : "S";
      // (only where the route drives the stretch of the tunnel: a route that leaves on a ramp before it — Ban Phai to Chum Phae, the joint
      // onto Hwy 12 at the same place — keeps its own turn sign "↰ 12")
      segs.forEach(function (s) { (s.e.atg || []).forEach(function (x) { if ((x.leg === "F") !== ((lg === "S") === s.fwd) || !inR(s, x.d)) return;
        if (x.d0 != null && (s.lo > x.d0 + 0.01 || s.hi < x.d1 - 0.01)) return;
        var d = r2(map(s, x.d)), t = back ? L - d : d;
        cor.tn[lg] = (cor.tn[lg] || []).filter(function (b) { var tb = back ? L - b.d : b.d; return Math.abs(tb - t) >= 0.3; });
        cor.tn[lg].push({ d: d, e: r2(back ? L - (t + 0.1) : t + 0.1), side: "L", ref: "", lab: "ทางบนดิน", to: ["ไม่ลงอุโมงค์"], node: "", j: "", mv: "", ang: 0, from: "", own: 1, kind: "atg", n: x.n }); }); });
      cor.tn[lg].sort(function (a, b) { return back ? b.d - a.d : a.d - b.d; }); })();
    window.CORRIDOR = cor;

    // stations, news incidents and the Department's crash bends, with the side and direction for the way the route runs
    // hot: crash bends and crash stretches on the plain road per direction · dz: crash stretches on a steep descent, joined to the descent
    // warning (line 5, round 4) · cz: crashes under a steep climb warning (line 5, round 5)
    var sta = [], inc = [], hot = { years: NET.hotYears, S: [], N: [], dz: { S: [], N: [] }, cz: { S: [], N: [] }, tk: { S: [], N: [], cov: [] } };
    var flip = { L: "R", R: "L" };
    segs.forEach(function (s, k) {
      var head = s.fwd ? k === 0 : k === segs.length - 1, tail = s.fwd ? k === segs.length - 1 : k === 0;
      (s.e.sta || []).forEach(function (x) {
        // a pump placed beyond a section's first or last node counts only when no other section of the route runs there (that section has its own pumps)
        if ((x.d < 0 && !head) || (x.d > s.e.L && !tail) || !inR(s, x.d)) return;
        var o = Object.assign({}, x, { d: r2(map(s, x.d)) }); if (!s.fwd && x.side) o.side = flip[x.side] || x.side; sta.push(o);
      });
      (s.e.inc || []).forEach(function (x) { if (x.d !== null && x.d !== undefined && !inR(s, x.d)) return; var o = Object.assign({}, x); if (x.d !== null && x.d !== undefined) o.d = r2(map(s, x.d)); if (!s.fwd && x.dir) o.dir = x.dir === "S" ? "N" : "S"; inc.push(o); });
      // a warning on the part of the edge the route does not drive is left out; one across a cut is cut there
      var hm = function (h) { var sp = clip(s, h.d0, h.d1); if (!sp) return null; var a = map(s, sp[0]), b = map(s, sp[1]), o = Object.assign({}, h, { d0: r2(Math.min(a, b)), d1: r2(Math.max(a, b)) });
        if (h.pre) { var pp = clip(s, h.pre.d0, h.pre.d1); if (pp) { var q0 = map(s, pp[0]), q1 = map(s, pp[1]); o.pre = Object.assign({}, h.pre, { d0: r2(Math.min(q0, q1)), d1: r2(Math.max(q0, q1)) }); } else delete o.pre; }
        return o; };
      var push = function (list, h) { var o = hm(h); if (o) list.push(o); };
      if (s.e.hot) { (s.fwd ? s.e.hot.F : s.e.hot.B).forEach(function (h) { push(hot.S, h); }); (s.fwd ? s.e.hot.B : s.e.hot.F).forEach(function (h) { push(hot.N, h); }); }
      ["dz", "cz"].forEach(function (z) { var e = s.e[z]; if (!e) return; (s.fwd ? e.F : e.B).forEach(function (h) { push(hot[z].S, h); }); (s.fwd ? e.B : e.F).forEach(function (h) { push(hot[z].N, h); }); });
      // (v4.17 draft, line 5 round 9 L5-15) the trucks' crashes of the rule years, each way, in route km (core.js crawlDown); cov = where the
      // route runs on an edge that has the list (a crash right at the end two pieces share can be on both: at most 1 more)
      if (s.e.tk) { (s.fwd ? s.e.tk.F : s.e.tk.B).forEach(function (x) { if (inR(s, x)) hot.tk.S.push(r2(map(s, x))); });
        (s.fwd ? s.e.tk.B : s.e.tk.F).forEach(function (x) { if (inR(s, x)) hot.tk.N.push(r2(map(s, x))); });
        hot.tk.cov.push([r2(Math.min(s.off, s.end)), r2(Math.max(s.off, s.end))]); }
    });
    // (v4.19) a crash warning that a cut of a section split in two (Hwy 2 km 197 at Talat Khae: the same km, kind and count on both
    // pieces) is one again on a route straight through, where it was before the cut
    ["S", "N"].forEach(function (k) { var out = [];
      hot[k].forEach(function (h) { var p = h.km0 === undefined ? null : out.find(function (q) { return q.km0 === h.km0 && q.km1 === h.km1 && q.kind === h.kind && q.n === h.n && (Math.abs(h.d0 - q.d1) < 0.02 || Math.abs(q.d0 - h.d1) < 0.02); });
        if (p) { p.d0 = Math.min(p.d0, h.d0); p.d1 = Math.max(p.d1, h.d1); if (!p.pre && h.pre) p.pre = h.pre; } else out.push(h); });
      hot[k] = out; });
    window.STATIONS = sta.sort(function (a, b) { return a.d - b.d; });
    // (v4.33 draft, line 6 round 29) the Department's weigh stations on the route (tools/net_build.py weigh_for): route km, and the way each
    // serves in the route's terms ("S" / "N"; "" where it is not known) — a row of "ข้างหน้า" only (ui.js), no banner and no voice
    var wg = [];
    segs.forEach(function (s) { (s.e.wst || []).forEach(function (x) { if (!inR(s, x.d)) return;
      wg.push(Object.assign({}, x, { d: r2(map(s, x.d)), leg: x.leg ? ((x.leg === "F") === s.fwd ? "S" : "N") : "" })); }); });
    window.WEIGH = wg.sort(function (a, b) { return a.d - b.d; });
    window.INC_DATA = inc;
    ["S", "N"].forEach(function (k) { hot.tk[k] = hot.tk[k].sort(function (a, b) { return a - b; }); });
    window.HOT_DOH = hot;
    // (P21) legs: the two ways drive different ramps somewhere on this route (turning round builds the other leg)
    var legs = R.path.some(function (x, k) { return k > 0 && !!(NET.joints && NET.joints[rkey(R.path[k - 1], x)]); });
    window.NET_ROUTE = { leg: back ? "N" : "S", legs: legs, id: R.id, n: R.n, roads: R.roads, path: R.path, plan: R.plan || null, at: R.plan && R.at > 0 ? R.at : 0, start: R.start || "", segs: segs.map(function (s) { return { id: s.e.id, fwd: s.fwd, off: r2(s.off), end: r2(s.end), gap: r2(s.gap), lo: r2(s.lo), hi: r2(s.hi), joint: s.joint, u: s.u }; }) };
    return window.NET_ROUTE;
  }

  // ---------- (v4.21 draft, line 6 round 16) the roads of the network that leave the route at a junction it goes straight through ----------
  // User, 22 Oct 2026 21:59: "เชื่อมทุกเส้นทีมีข้อมูลแล้วหากัน แบบว่าเวลาขับผ่านจะเห็นว่า มีทางให้เลี้ยวไปได้" — on the screen only, no voice
  // and no banner (user rule 1: sound and the top panel are for dangerous road and fuel). For each way (S: the route's way, N: back) a list
  // { d: route km where the branch leaves the route's line, side "L" / "R" / "U" (a U-turn), ref: its road, to: 1-2 names along it, node,
  // (L6-234) go: the name a tap goes to (the walk's last; "to" may have the big town ahead after it),
  // j: the joint (NET.joints key) or "" (no joint: a straight piece, as plan() goes), path: [[edge, dir], ...] the branch and the roads it
  // leads on to (one tap, ui.js), g: [[x, y], ...] its first 700 m, metres from ROUTE_HI.o (the road picture) }.
  // Generic: every joint out of the section the truck is on at that node, and every other section that meets the node with no joint (the
  // network's plan() goes that way already), so a joint or a section added to the data shows with no change here. Not at a junction where
  // the route turns itself (it uses a joint, or its road number changes there): the route's own way is the one to follow
  var RC66 = /^(y\d{4}x\d\d[ab]|v\d{1,4}[ab]|v\d{4}x\d\d[ab])/; // (v4.77: and its cuts, v<road>x<NN>a/b) // (v4.67: and a numbered road's cut, v<road>a/b) // (v4.66) a node where a rural road cuts a road: the walks below go on through it uncounted
  var BR_CAP = 220; // km: the farthest name on a branch (Khon Kaen -> Hwy 12: ชุมแพ · หล่มสัก 198 km)
  var refAt = function (e, x) { var rs = e.roads || []; for (var q = 0; q < rs.length; q++) if (x >= rs[q].d0 - 1e-6 && x <= rs[q].d1 + 1e-6) return rs[q].ref; return rs.length ? rs[0].ref : ""; };
  var townOf = function (id) { var n = NET.nodes[id]; return !n || n.dest === false || /^แยก/.test(n.n) ? null : n.n; };
  var jk2 = function (a, b) { return a[0] + "." + (a[1] > 0 ? "t" : "f") + ">" + b[0] + "." + (b[1] > 0 ? "f" : "t"); };
  // along a branch: the one road on at a node, or the same road number through a junction; stop at a junction once there is a town on the
  // way (Buriram -> 218: นางรอง · โชคชัย, not on to Sikhio), a dead end, or past BR_CAP km. Names: the last town within BR_CAP, and before it
  // a province's town (Hwy 23: มหาสารคาม · ร้อยเอ็ด), else the first town node 3 km or more on, else the first town on the way 5 km or more on
  function brWalk(id, dir) {
    var path = [], names = [], km = 0, cur = [id, dir], seen = {}, endNode = null, capped = false, past = {};
    if (NET.edges[id]) past[canon(dir > 0 ? NET.edges[id].from : NET.edges[id].to)] = 1; // (line 6 round 31: the nodes passed, for "tw")
    for (var step = 0, g66 = 0; step < 10 && cur && g66 < 80; step += RC66.test(nd || "") ? 0 : 1, g66++) {
      var e = NET.edges[cur[0]], fw = cur[1] > 0; if (!e || seen[cur[0]]) break; seen[cur[0]] = 1; path.push(cur);
      // (v4.23, L7-44, user ~11:50 answer 2 ก) a town the signs pass over ("ns": ท่าช้าง is a tambon; the 224 sign at Korat reads "จักราช · บุรีรัมย์")
      (e.wps || []).filter(function (w) { return w.dest && !w.ns; }).map(function (w) { return { n: w.n, k: km + (fw ? w.d : e.L - w.d) }; })
        .sort(function (a, b) { return a.k - b.k; }).forEach(function (w) { if (w.k <= BR_CAP && w.k > 0.3) names.push(w); });
      names.forEach(function (w) { if (w.at === undefined) { w.at = path.length - 1; var x = (e.wps || []).filter(function (v) { return v.n === w.n; })[0]; w.tg = { id: cur[0], d: x ? x.d : 0 }; } });
      km += e.L; var nd = fw ? e.to : e.from, tn = townOf(nd);
      // (v4.36, line 1C: the user's rule, the next town and the big town ahead) a place node that ends one road but is only a cut of the road the
      // walk is on (NET.nodes[nd].nst: pt207 "ประทาย (แยก ทล.202–207)", the end of Hwy 207, cuts Hwy 202 as W2a W2c): not a town for the walk
      // along that road — on through the cut, as before it (the 202 sign at Chaiyaphum "บัวใหญ่ · …" again, not "ประทาย (แยก ทล.202–207)" 83 km on)
      if (tn && NET.nodes[nd] && (NET.nodes[nd].nst || []).indexOf(cur[0]) >= 0) tn = null;
      if (km > BR_CAP && names.length) { capped = true; break; }
      if (tn) { names.push({ n: tn, k: km, node: true, at: path.length - 1, tg: { node: nd } }); endNode = nd; }
      var nb = (graph()[canon(nd)] || []).filter(function (x) { return x.id !== cur[0]; });
      // (line 6 round 31) a junction in a town whose node is a few hundred metres on (NET.nodes[nd].tw, src/build2.py: Hwy 348 meets Hwy 24
      // in Nang Rong, 475 m from its node; 224 meets Hwy 24 525 m from Chok Chai's): that town ends the walk there, as a town node would —
      // the 348 sign at Aranyaprathet "ตาพระยา · นางรอง" (it read "ตาพระยา · ปะคำ": the walk stopped at the junction), 224 at Khok Suk Samran
      // "เสิงสาง · โชคชัย", and Korat's 224 sign "224 โชคชัย" again (the user's answer at the end of round 37; v4.36's Y2 took the walk on
      // along 224 past Chok Chai: "ครบุรี · เสิงสาง"). Not where the road on goes into that town itself (Hwy 24 east through yc224 reaches
      // Chok Chai's node: "โชคชัย · นางรอง" as before) nor where the walk came from it
      var twId = !tn && NET.nodes[nd] && NET.nodes[nd].tw;
      if (twId && !past[canon(twId)] && townOf(twId)) { var rr0 = refAt(e, fw ? e.L : 0),
          on0 = nb.length === 1 ? nb[0] : nb.filter(function (x) { var f = NET.edges[x.id]; return refAt(f, x.dir > 0 ? 0 : f.L) === rr0; })[0],
          f0 = on0 && NET.edges[on0.id];
        if (!(f0 && canon(on0.dir > 0 ? f0.to : f0.from) === canon(twId))) {
          var link = nb.filter(function (x) { var f = NET.edges[x.id]; return canon(x.dir > 0 ? f.to : f.from) === canon(twId); })[0];
          tn = townOf(twId); names.push({ n: tn, k: km + (link ? NET.edges[link.id].L : 0), node: true, at: path.length - 1, tg: { node: twId } }); endNode = twId; } }
      past[canon(nd)] = 1;
      // (v4.29) a cut the signs walk on through (NET.splitThru: Hwy 12 cut at the 201 junctions in and west of Chum Phae): on along the
      // uncut edge's next piece, as before the cut ("ชุมแพ · หล่มสัก" at Khon Kaen, not "บ้านฝาง · หนองเรือ" stopped at the junction)
      var thru = null; if (!tn) (NET.splitThru || []).some(function (k) { var pr = k.split(">"); if (pr.length === 2) { var q2 = fw && pr[0] === cur[0] ? pr[1] : !fw && pr[1] === cur[0] ? pr[0] : null;
          /* (v4.30) a cut's own pair ("E1r>E1s": the Sida crossroads on Hwy 2) */ if (!q2) return false; thru = nb.filter(function (x) { return x.id === q2 && (x.dir > 0) === fw; })[0] || null; return !!thru; }
        var P = (NET.split || {})[k] || [], i = P.indexOf(cur[0]); if (i < 0) return false;
        var q = P[fw ? i + 1 : i - 1]; thru = q ? nb.filter(function (x) { return x.id === q && (x.dir > 0) === fw; })[0] || null : null; return true; });
      if (thru) { cur = [thru.id, thru.dir]; continue; }
      if (((tn || names.length) && nb.length !== 1) || !nb.length) break;
      var rr = refAt(e, fw ? e.L : 0), nx = nb.length === 1 ? nb[0] : nb.filter(function (x) { var f = NET.edges[x.id]; return refAt(f, x.dir > 0 ? 0 : f.L) === rr; })[0];
      // (v4.22) past a town only along the same road: Hwy 226 ends at แยกคำน้ำแซบ (a town, "อุบลฯ"), where the one road on is the ring road
      // 231 — the Surin sign read "ศรีสะเกษ · เดชอุดม" (on by 231 and back along Hwy 24 to Det Udom) instead of "ศรีสะเกษ · อุบลฯ"
      if (tn && nx) { var f2 = NET.edges[nx.id]; if (refAt(f2, nx.dir > 0 ? 0 : f2.L) !== rr) nx = null; }
      cur = nx ? [nx.id, nx.dir] : null;
    }
    var u = []; names.forEach(function (w) { if (!u.length || u[u.length - 1].n !== w.n) u.push(w); });
    // (line 6 round 22, L6-192) cut short by BR_CAP past a province's town, the last name was a small town on the far side of it: Udon's
    // ring road at แยกสันตพล read "22 สกลนคร · กุสุมาลย์" (a district 33 km past Sakon Nakhon; Nakhon Phanom, 240 km, is past the cap).
    // The names end at that province's town ("22 หนองหาน · สกลนคร"); a road that ends within the cap is named as before
    if (capped) { var pl = -1; u.forEach(function (w, i) { if ((NET.pv || {})[w.n] === w.n) pl = i; }); if (pl >= 0 && pl < u.length - 1) u = u.slice(0, pl + 1); }
    var last = u[u.length - 1], pv = NET.pv || {}, first = u.filter(function (w) { return pv[w.n] === w.n && w !== last; })[0] || u.filter(function (w) { return w.node && w.k >= 3 && w !== last; })[0] || u.filter(function (w) { return w.k >= 5 && w !== last; })[0];
    var to = last ? (first && first.n !== last.n ? [first.n, last.n] : [last.n]) : [];
    // (line 6 round 27, L6-234 · user 26 Oct 2026 "3 ก": the next town and the big town ahead) one name that is not a province's town, or
    // none: the province's town the road goes on to after it (bigAhead) — Sida, Hwy 2 north "พล" -> "พล · ขอนแก่น"; Amnat Charoen, 202 west
    // "ป่าติ้ว" -> "ป่าติ้ว · ยโสธร"; Sida, 202 west "บัวใหญ่" -> "บัวใหญ่ · ชัยภูมิ"; Buriram, 218 (no name) -> "นางรอง". Two names, or the
    // one name a province's town (Sida, Hwy 2 south "นครราชสีมา"), or no province's town ahead (Pak Thong Chai, 24 west "สีคิ้ว"; the
    // Friendship Bridge 3 checkpoint): as before. A tap still goes to the name the walk reached (go: ui.js brGo)
    var go = last ? last.n : "";
    if (to.length < 2 && !(last && bigTown(last.n)) && path.length) { var bg = bigAhead(path[path.length - 1], km, seen, !last);
      var n0 = last ? last.n : bg && bg.next; // (no name of its own: the nearest town past where the road ends, Nakhon Phanom's 240 "นครพนม" once)
      if (bg && bg.big) to = n0 && n0 !== bg.big ? [n0, bg.big] : [bg.big]; else if (n0) to = [n0]; }
    // (the way for a tap goes as far as the last name: a town on a section or at its end)
    return { path: last ? path.slice(0, last.at + 1) : path, to: to, go: go, end: endNode, tg: last ? last.tg : null };
  }
  // (line 6 round 27, L6-234) a province's town: its own name ("ขอนแก่น"), or Ubon's "อุบลฯ (…)" (อุบลราชธานี)
  var bigTown = function (n) { var pv = NET.pv || {}, s = String(n || ""), b = s.replace(/\s*\(.*$/, ""), p = String(pv[s] || "");
    if (!p || /^(สี่)?แยก/.test(b)) return false; return p === s || p === b || (/ฯ$/.test(b) && p.indexOf(b.slice(0, -1)) === 0); };
  // (line 6 round 27, L6-234) from the end of the last section a branch's names walked (cur: [edge, dir], km from the junction), on along the
  // same road number (one section on with that number at each node, or the next piece of a cut) to the first province's town within
  // BIG_CAP km; where the number goes no further (a junction where it ends, or a dead end), a province's town within BIG_END km of that node
  // by the network, not back along the section it came on (202 ends where it meets the Yasothon bypass 292: ยโสธร 6.4 km; at Rong Tom on
  // 201: ชัยภูมิ 5.2 km; Pak Thong Chai's 24 ends at Sikhio, นครราชสีมา 40 km: none). want: also the first town there (a branch with no name:
  // Buriram's 218 ends 4 km past Nang Rong on Hwy 24, "นางรอง"). { big, next }
  var BIG_CAP = 300, BIG_END = 10;
  function bigAhead(cur, km, seen, want) {
    var sn = {}; Object.keys(seen || {}).forEach(function (k) { sn[k] = 1; });
    for (var step = 0, g66 = 0; step < 12 && cur && g66 < 80; step += RC66.test(nd || "") ? 0 : 1, g66++) {
      var e = NET.edges[cur[0]], fw = cur[1] > 0, nd = fw ? e.to : e.from, rr = refAt(e, fw ? e.L : 0), tn = townOf(nd);
      if (tn && bigTown(tn)) return { big: tn };
      if (km > BIG_CAP) return null;
      var nb = (graph()[canon(nd)] || []).filter(function (x) { return x.id !== cur[0] && !sn[x.id]; }), nx = null;
      (NET.splitThru || []).some(function (k) { var pr = k.split(">"); if (pr.length === 2) { var q2 = fw && pr[0] === cur[0] ? pr[1] : !fw && pr[1] === cur[0] ? pr[0] : null;
          if (!q2) return false; nx = nb.filter(function (x) { return x.id === q2 && (x.dir > 0) === fw; })[0] || null; return !!nx; }
        var P = (NET.split || {})[k] || [], i = P.indexOf(cur[0]); if (i < 0) return false;
        var q = P[fw ? i + 1 : i - 1]; nx = q ? nb.filter(function (x) { return x.id === q && (x.dir > 0) === fw; })[0] || null : null; return !!nx; });
      if (!nx) { var sm = nb.filter(function (x) { var f = NET.edges[x.id]; return refAt(f, x.dir > 0 ? 0 : f.L) === rr; }); if (sm.length === 1) nx = sm[0]; }
      if (!nx) return nearTowns(nd, cur[0], want);
      cur = [nx.id, nx.dir]; sn[nx.id] = 1;
      var e2 = NET.edges[nx.id], f2 = nx.dir > 0, ws = (e2.wps || []).filter(function (w) { return w.dest && !w.ns; }).map(function (w) { return { n: w.n, k: km + (f2 ? w.d : e2.L - w.d) }; }).sort(function (a, b) { return a.k - b.k; });
      for (var q3 = 0; q3 < ws.length; q3++) { if (ws[q3].k > BIG_CAP) return null; if (bigTown(ws[q3].n)) return { big: ws[q3].n }; }
      km += e2.L;
    }
    return null;
  }
  // the towns within BIG_END km of node nd by the network (not along edge "not"): the nearest province's town, and the nearest town
  function nearTowns(nd, not, want) {
    var best = null, next = null, Q = [[canon(nd), 0]], dist = {}; dist[canon(nd)] = 0;
    var see = function (n, k) { if (k > BIG_END) return; if (bigTown(n) && (!best || k < best.k)) best = { n: n, k: k }; if (!next || k < next.k) next = { n: n, k: k }; };
    while (Q.length) { Q.sort(function (a, b) { return a[1] - b[1]; }); var c = Q.shift(); if (c[1] > dist[c[0]] + 1e-9) continue;
      if (c[0] !== canon(nd)) { var tn = townOf(c[0]); if (tn) { see(tn, c[1]); continue; } } // (a town ends the way there)
      (graph()[c[0]] || []).forEach(function (x) { if (x.id === not && c[0] === canon(nd)) return; var e = NET.edges[x.id];
        (e.wps || []).forEach(function (w) { if (w.dest && !w.ns) see(w.n, c[1] + (x.dir > 0 ? w.d : e.L - w.d)); });
        var k2 = c[1] + e.L; if (k2 <= BIG_END && (dist[x.to] === undefined || k2 < dist[x.to])) { dist[x.to] = k2; Q.push([x.to, k2]); } }); }
    return best || (want && next) ? { big: best ? best.n : null, next: want && next ? next.n : null } : null;
  }
  // (line 6 round 17, L6-148) the way on along a road for "ตามถนน" (drive.js quietSwitch, the place not kept): through a junction that is
  // not a town — the one road on, or the same road number — to the first town (Talat Khae -> 206: on through the Wang Hin junction on
  // 2226 to Chum Phuang; it stopped at "แยกวังหิน"). A town ends it as before (Hwy 24 to Chok Chai, Hwy 23 to Roi Et)
  function onTo(id, dir) {
    var path = [[id, dir]], seen = {}; seen[id] = 1;
    for (var step = 0, g66 = 0, nd = ""; step < 10 && g66 < 80; step += RC66.test(nd || "") ? 0 : 1, g66++) {
      var cur = path[path.length - 1], e = NET.edges[cur[0]], fw = cur[1] > 0, nd = fw ? e.to : e.from; if (townOf(nd)) break;
      var nb = (graph()[canon(nd)] || []).filter(function (x) { return !seen[x.id]; }), rr = refAt(e, fw ? e.L : 0),
        nx = nb.length === 1 ? nb[0] : nb.filter(function (x) { var f = NET.edges[x.id]; return refAt(f, x.dir > 0 ? 0 : f.L) === rr; })[0];
      // (v4.31, line 1) at a cut the signs walk through (NET.splitThru) on along the uncut edge's next piece, as before the cut: Hwy 23 at
      // Maha Sarakham (G2 cut where X1 goes on into the town) — the same number "23" is X1's first 600 m (ถนนแจ้งสนิท), G2b's the 291 bypass:
      // "ตามถนน" went into the town and on by 213 to Yang Talat instead of round the bypass to Roi Et
      (NET.splitThru || []).some(function (k) { var pr = k.split(">"), q2;
        if (pr.length === 2) q2 = fw && pr[0] === cur[0] ? pr[1] : !fw && pr[1] === cur[0] ? pr[0] : null;
        else { var P = (NET.split || {})[k] || [], i = P.indexOf(cur[0]); q2 = i < 0 ? null : P[fw ? i + 1 : i - 1]; }
        var t2 = q2 ? nb.filter(function (x) { return x.id === q2 && (x.dir > 0) === fw; })[0] : null; if (t2) nx = t2; return !!t2; });
      if (!nx) break; seen[nx.id] = 1; path.push([nx.id, nx.dir]);
    }
    return path;
  }
  function branches(R, segs, pts, back) {
    var out = { S: [], N: [] }; if (!NET.joints || segs.length < 2) return out;
    var p0 = pts[0], L = segs[segs.length - 1].end;
    // the nearest point of the route's line between route km lo and hi: { d, dist, s (+1 left of the line going up in km) }
    var proj = function (x, y, lo, hi) { var best = null, q0 = 1, q1 = pts.length - 1, m;
      while (q0 < q1) { m = (q0 + q1) >> 1; if (pts[m][0] * BIN < lo) q0 = m + 1; else q1 = m; } // (the line's points go up in km: from lo on)
      for (var q = q0; q < pts.length; q++) { var a = pts[q - 1], b = pts[q]; if (a[0] * BIN > hi) break;
        var dx = b[1] - a[1], dy = b[2] - a[2], l2 = dx * dx + dy * dy || 1, f = Math.max(0, Math.min(1, ((x - a[1]) * dx + (y - a[2]) * dy) / l2)), qx = a[1] + f * dx, qy = a[2] + f * dy, dd = Math.hypot(x - qx, y - qy);
        if (!best || dd < best.dist) best = { d: (a[0] + f * (b[0] - a[0])) * BIN, dist: dd, s: dx * (y - a[2]) - dy * (x - a[1]) > 0 ? 1 : -1 }; }
      return best; };
    var lineFrom = function (id, dir, x0, len) { var P = dec(id), out2 = [];
      if (dir > 0) P.forEach(function (q) { if (q[0] >= x0 - 1e-9 && q[0] <= x0 + len) out2.push([q[1], q[2]]); });
      else P.slice().reverse().forEach(function (q) { if (q[0] <= x0 + 1e-9 && q[0] >= x0 - len) out2.push([q[1], q[2]]); });
      return out2.length ? out2 : [[P[dir > 0 ? 0 : P.length - 1][1], P[dir > 0 ? 0 : P.length - 1][2]]]; };
    var cut = function (G, m) { var o = [G[0]], acc = 0; for (var q = 1; q < G.length && acc < m; q++) { acc += Math.hypot(G[q][0] - G[q - 1][0], G[q][1] - G[q - 1][1]); o.push(G[q]); } return o; };
    [["S", 1], ["N", -1]].forEach(function (W) {
      for (var k = 1; k < segs.length; k++) {
        var pa = R.path[k - 1], pb = R.path[k], I, Y, sIn, dExp;
        if (W[1] > 0) { I = pa; Y = pb; sIn = segs[k - 1]; dExp = sIn.end; } else { I = [pb[0], -pb[1]]; Y = [pa[0], -pa[1]]; sIn = segs[k]; dExp = sIn.off; }
        var eI = NET.edges[I[0]], eY = NET.edges[Y[0]], nd = canon(I[1] > 0 ? eI.to : eI.from);
        // the route turns here: a joint for this movement (either way), or the road number changes
        if (NET.joints[jk2(pa, pb)] || NET.joints[jk2([pb[0], -pb[1]], [pa[0], -pa[1]])] || refAt(eI, I[1] > 0 ? eI.L : 0) !== refAt(eY, Y[1] > 0 ? 0 : eY.L)) continue;
        (graph()[nd] || []).forEach(function (x) {
          if (x.id === I[0] || (x.id === Y[0] && x.dir === Y[1]) || R.path.some(function (p) { return p[0] === x.id; })) return;
          var Z = [x.id, x.dir], key = jk2(I, Z), J = NET.joints[key] || null, eZ = NET.edges[x.id], G, dJ = dExp;
          // (line 6 round 32, L6-267) a turn the map has no way to make (NET.tban, v4.41: the 290 ring's junctions where OSM has no ramp —
          // แยก ทล.2–290 ตะวันออก e290, all 8 ways a U-turn 4.5-7.7 km on — "ไปไหน" never takes it): no green sign for it ("↰ 290" / "↱ 290"
          // on Hwy 2 there pointed at a turn that is not there)
          if (!J && NET.tban && NET.tban.indexOf(key) >= 0) return;
          if (J) { // the joint's line, then the section it joins, from where it joins
            var sp = sIn.fwd ? [sIn.lo, sIn.hi] : [sIn.lo, sIn.hi]; if (J.o < sp[0] - 0.05 || J.o > sp[1] + 0.05) return; // it leaves before the part this route drives
            dJ = sIn.fwd ? sIn.off + (J.o - sIn.lo) : sIn.off + (sIn.hi - J.o);
            G = decXY(J.p).concat(lineFrom(x.id, x.dir, J.i, 0.8));
          } else G = lineFrom(x.id, x.dir, x.dir > 0 ? 0 : eZ.L, 0.8);
          G = cut(G, 1400); if (G.length < 2) return;
          // where it leaves the route's line: its first point 12 m or more off it, near the junction
          var lo = W[1] > 0 ? dJ - 0.4 : dJ - 2.6, hi = W[1] > 0 ? dJ + 2.6 : dJ + 0.4, iv = -1, pv = null, q;
          for (q = 0; q < G.length; q++) { var pr = proj(G[q][0], G[q][1], lo, hi); if (pr && pr.dist >= 12) { iv = q; pv = pr; break; } }
          var dDec = iv > 0 ? proj(G[iv - 1][0], G[iv - 1][1], lo, hi).d : dJ;
          if (iv < 0) { iv = Math.min(1, G.length - 1); pv = proj(G[iv][0], G[iv][1], lo, hi); }
          if (!pv || dDec < 0.2 || dDec > L - 0.2) return;
          // the side it leaves on (where it is 12 m off: the lane to be in — an interchange's ramps leave on the left, whichever way they
          // go on), or "U": within 700 m it comes back along the route (Hwy 2 -> 224 at Korat, the U-turn 1.1 km past the fork). (J.u alone
          // is not a U-turn: Korat's Hwy 2 -> 304 runs 700 m beside the road on the left first)
          var gs = G.slice(Math.max(0, iv - 1)), far = cut(gs, 700), acc2 = 0, back2 = false;
          far.forEach(function (p, q2) { if (q2) acc2 += Math.hypot(p[0] - far[q2 - 1][0], p[1] - far[q2 - 1][1]); var pq = acc2 >= 120 ? proj(p[0], p[1], lo, hi) : null; if (pq && pq.dist < 80 && (pq.d - dDec) * W[1] < -0.05) back2 = true; });
          // (v4.27) a U-turn joint whose line is off the route's line from the node (Khon Kaen, Hwy 2 south -> 230 east: 1 km down the
          // southbound carriageway to the U-turn, E2b.f>S1.f, L6-207 — 12 m off at once, the turn back past the 700 m): "U" where it turns
          // back, as Korat's 2 -> 224. The turn back: the joint's first bend of 150° or more at R 15 or less (J.c; a loop ramp is R 20 up),
          // near the route's line, the joint 150 m on back along it
          if (!back2 && J && J.u && J.c) {
            var ub = J.c.split(";").map(function (s) { return s.split(","); }).filter(function (c) { return +c[5] >= 150 && +c[4] <= 15; })[0];
            var Gj = ub ? decXY(J.p) : [], ptAt = function (m) { var a3 = 0; for (var q3 = 1; q3 < Gj.length; q3++) { var sl = Math.hypot(Gj[q3][0] - Gj[q3 - 1][0], Gj[q3][1] - Gj[q3 - 1][1]);
              if (a3 + sl >= m) { var fu = (m - a3) / (sl || 1); return [Gj[q3 - 1][0] + fu * (Gj[q3][0] - Gj[q3 - 1][0]), Gj[q3 - 1][1] + fu * (Gj[q3][1] - Gj[q3 - 1][1])]; } a3 += sl; } return null; };
            var pu = ub ? ptAt(+ub[2] * 1000) : null, pw = ub ? ptAt(+ub[2] * 1000 + 150) : null, pr2 = pu ? proj(pu[0], pu[1], lo, hi) : null, pr3 = pw ? proj(pw[0], pw[1], lo, hi) : null;
            if (pr2 && pr3 && pr2.dist < 80 && pr3.dist < 80 && (pr3.d - pr2.d) * W[1] < -0.05 && pr2.d > 0.2 && pr2.d < L - 0.2) { back2 = true; dDec = pr2.d; }
          }
          // (line 6 round 32, L6-270) a U-turn needs a way of its own (OSRM's joint: Korat's 2 -> 224, Sikhio, Khon Kaen's 2 -> 230): with no joint the
          // "U" is only the section's line from the node running back beside the route — Khao Hin Son's ks331 (v4.40), 331 north -> 304 west
          // (S9 runs 26-62 m beside 331 for 300 m from the node; OSRM goes on 6.8 km to a U-turn, L7-200, no joint): the green "↶ 304 พนมสารคาม"
          // 325 m before the route's own "↱ 304" took its place there (ui.js: a junction before the route's turn shows first). No sign for it
          if (back2 && !J) return;
          // (line 6 round 24, L6-213) the point 12 m off is the other carriageway of a dual road, not the way the branch goes: at the Friendship
          // Bridge 3 turn-off going south (T1.f>R4b.f) OSRM's line is on the southbound carriageway 19 m east of the route's line (drawn on the
          // northbound one), then crosses back over it onto the bridge road to the west — the green sign read "↰" for a turn to the right (OSRM
          // "turn right"). That point under 35 m off and the line on the other side 25 m or more off within 120 m on: that side
          // (line 3 round 31, P118) within 150 m: Phayakkhaphum Phisai going north (cr219, J2.f>W2b.f "turn right" onto 202 east) — the joint
          // starts on the northbound carriageway 19 m west of the route's line and its next point, 123 m on, is on 202 97 m east: "↰" read
          var pvx = pv; if (pv.dist < 35) { for (var q5 = iv + 1, ac5 = 0; q5 < G.length; q5++) { ac5 += Math.hypot(G[q5][0] - G[q5 - 1][0], G[q5][1] - G[q5 - 1][1]); if (ac5 > 150) break;
            var p5 = proj(G[q5][0], G[q5][1], lo, hi); if (p5 && p5.s !== pv.s && p5.dist >= 25) { pvx = p5; break; } } }
          // (line 6 round 32, L6-271) a joint that turns back by a ramp's curve (rampBack, L6-265: a bend of 135° or more at R 20 m or more, none of
          // 150° or more at R 25 or less) is an interchange's loop, not a U-turn: v4.42's cloverleaf loops at kw12 (R6.t>E6a.t, 230 north onto
          // Hwy 12 for Khon Kaen, L 39 m 135°) and kn2 (E3a.t>R8.f, Hwy 2 onto 230, L 43 / 41 m 136-137°) read "↶ 12 ขอนแก่น" / "↶ 230 ขอนแก่น"
          // (their "u" is net_joints' "comes back near itself", so not slipL): the side the ramp leaves on
          var side = back2 && slipL(J) ? "L" : back2 && !rampBack(J) ? "U" : pvx.s * W[1] > 0 ? "L" : "R"; // (line 3 round 30, P112: slipL)
          var wk = brWalk(x.id, x.dir);
          out[W[0]].push({ d: r2(dDec), side: side, ref: refAt(eZ, x.dir > 0 ? (J ? J.i : 0) : (J ? J.i : eZ.L)), to: wk.to, go: wk.go, end: wk.end, tg: wk.tg, node: nd, j: J ? key : "", k: k, path: [I].concat(wk.path),
            g: pv.dist > 60 && iv === 0 ? [] : far.map(function (p) { return [Math.round(p[0] - p0[1]), Math.round(p[1] - p0[2])]; }) }); // (none where it starts far off the line: a straight piece)
        });
      }
    });
    out.S.sort(function (a, b) { return a.d - b.d; }); out.N.sort(function (a, b) { return b.d - a.d; });
    return out;
  }
  // ---------- (line 6 round 17, L6-147 · user 23 Oct 2026 01:05 "1 ก") where the route turns itself ----------
  // The sign with the yellow edge (ui.js renderBranch): which way the route goes where it leaves the road it is on — at a node (Ban Phai
  // Hwy 2 -> 23, Talat Khae 2 -> 206, Surin ถ.หลักเมือง -> 226, Sikhio 2 -> 201: a joint, or the road number changes) or along a section
  // where its road number changes at a turn (Khao Hin Son 304 -> 331, Sisaket's streets). CORRIDOR.tn[leg], the leg built only (the line
  // is that leg's: a joint going N is the other ramp). { d: route km where the route is 12 m off the way ahead, side "L" / "R" / "U" (as
  // the branch sign: the side it leaves on — an interchange's ramp on the left whichever way it goes on, user 23 Oct "3 ก"), ref: the road
  // it turns onto, to: 1-2 names (a node: along that road as the branch sign has them, brWalk; along a section: the route's own towns
  // ahead), node, ang: degrees it turns (+ right) }. The way ahead: the road it leaves, on past where it leaves, or the same road number on
  // at the node; with neither (along a section, or a road that ends), the line before carried straight on. Not where only the name
  // changes going on: never 12 m off the way ahead within 800 m (300 m on a line carried on), or a line carried on and under 30°
  var TN = { off: 12, far: 0.8, near: 0.3, ang: 30, fork: 60, turn: 55, sharp: 35, other: 30, bypass: 15, straight: 12, corner: 60, cturn: 70, ahead: 20, turnA: 40, side: 45 }; // (turn sharp other: L6-155 · bypass: L6-167 · straight corner cturn: L6-230 L6-232 · ahead turnA: P116 · side: P117)
  // (line 3 round 30, P112) a joint OSRM drives with no U-turn (no "u") whose own bend turns back 135° or more to the left is a slip road
  // on the left that loops round onto a road running back beside the one the truck left — not a U-turn (traffic keeps left: a U-turn is
  // to the right, the "กลับรถ" arrow). ม่วงค่อม (mk21), Hwy 21 south onto 205 east to Lam Narai: the link w127014531 leaves 21 on the left
  // 50 m before the crossroads' light and bends round (OSRM "turn sharp left", M2.f>Z2a.t L R 27 179°) onto 205, which runs 40-70 m beside
  // 21 the other way — the branch sign (saraburi-lomsak21 going south) and the route's own sign (korat-lomsak205 going north) read "กลับรถ
  // 205" (the 700 m test: it comes back along the route). "L" for both. The "u" joints (Korat's 2 -> 224, Khon Kaen's 2 -> 230, Sikhio,
  // Kalasin's 214) stay "U"
  function slipL(J) { return !!(J && !J.u && String(J.c || "").split(";").some(function (s) { var f = s.split(","); return f[3] === "L" && +f[5] >= 135; })); }
  // (line 6 round 32, L6-265) a joint that comes back beside the road it left by a ramp's curve — a bend of 135° or more at R 20 m or more, and
  // none of 150° or more at R 25 or less (a U-turn's: Korat's 2 -> 224 R 7, Khon Kaen's 2 -> 230 R 8, Sikhio R 8, the 290 ring R 7-14, its
  // turnaround at the 304 bridge R 22) — is
  // an interchange's loop ramp, not a U-turn: Khon Kaen's แยกเมืองเก่า, 230 east onto Hwy 2 for Korat (R6.f>E2a.t, OSM w83590570, OSRM
  // "off ramp slight left" ... "merge"): the ramp leaves 230 on the left, turns back 170° at R 35 over 230 and runs back beside it onto
  // Hwy 2 — "U" (กลับรถ) read; its "u" is net_joints' "comes back near itself" (L6-102), not OSRM's U-turn. The side it leaves on
  function rampBack(J) { var f = String((J && J.c) || "").split(";").map(function (s) { return s.split(","); });
    // (line 6 round 32, L6-272) a U-turn turns right (traffic keeps left): a left bend of 150°+ at R 25 or less is a loop that does not cross the
    // other way — Ubon's 231 x 217 (v4.45), M45b.f>U45b.f: 217 west onto 231 north by a link that turns back 180° left at R 24 (OSM primary_link)
    return !!J && !f.some(function (x) { return x[3] === "R" && +x[5] >= 150 && +x[4] <= 25; }) && f.some(function (x) { return +x[5] >= 135 && +x[4] >= 20; }); }
  // ---------- (v4.64 · user 13 Nov 2026 19:10 "ของเรามีแบบนี้ไหม เช่นทางมี 4 เลน จะแสดงเลนที่ต้องอยู่ ช่วงที่ผ่านแยกแบบนี้", 22:48
  // "ทำในรุ่นถัดไปได้เลย") the lanes to be in where the route turns ----------
  // NET.tlanes (tools/lanes_net.py): where OSM's lane arrows end before a junction (turn:lanes) on the app's roads — [x, y, heading,
  // "lanes"], the lanes left to right, "|" between lanes, ";" between a lane's arrows. A turn of the route (turns() below) takes the lane
  // end on its line nearest before where it leaves (within 20 m of the line; from 120 m before — 350 m where it leaves at under 45°, a
  // ramp — to 50 m past where it is 12 m off the way ahead), the way in within 35° of the lanes' way: ln = { a: the lanes' arrows, ok: 1 for
  // a lane that goes the route's way, w: those arrows }. The way: "U" reverse; "S" through (or no arrow); left / right by the sign's side,
  // the arrows of its angle first (120° or more sharp_, 45° or more as it is, else slight_), then the others of that side — under 45° only
  // where the lane end is within the 120 m (a lane end farther back may be a junction before the one the route leaves at: a left-turn lane
  // there is not the way onto a ramp that leaves 300 m on). None where no lane goes that way (the data at that junction says something
  // else: nothing shown) or every lane does (nothing to choose)
  var LNC = { cell: 400, near: 20, ang: 35, back: 0.12, backR: 0.35, on: 0.05 }, LNG = null;
  function lnGrid() { if (LNG) return LNG; LNG = {}; (NET.tlanes || []).forEach(function (r, i) { var k = Math.floor(r[0] / LNC.cell) + "," + Math.floor(r[1] / LNC.cell); (LNG[k] = LNG[k] || []).push(i); }); return LNG; }
  function laneWant(side, ang, near) { var a = Math.abs(ang), X = side === "L" ? "left" : "right";
    if (side === "U") return [["reverse"]];
    if (side === "S") return [["through", "none"]];
    return a >= 120 ? [["sharp_" + X], [X, "slight_" + X]] : a >= 45 ? [[X], ["sharp_" + X, "slight_" + X]] : near ? [["slight_" + X], [X, "sharp_" + X]] : [["slight_" + X]]; }
  function laneOk(s, side, ang, near) { var L = s.split("|").map(function (x) { return x.split(";"); }), G = laneWant(side, ang, near);
    for (var k = 0; k < G.length; k++) { var ok = L.map(function (l) { return l.some(function (x) { return G[k].indexOf(x) >= 0; }) ? 1 : 0; }), n = ok.reduce(function (p, q) { return p + q; }, 0);
      if (!n) continue; if (n === L.length) return null;
      return { a: L.map(function (l) { return l.join(";"); }), ok: ok, w: G[k] }; }
    return null; }
  function turns(R, segs, pts, back, cor) {
    var out = { S: [], N: [] }; if (pts.length < 2) return out;
    var L = segs[segs.length - 1].end, gr = graph();
    // the line the way the truck drives this leg: [t km from the leg's start, x, y]
    var P = pts.map(function (q) { return [q[0] * BIN, q[1], q[2]]; }); if (back) P = P.reverse().map(function (q) { return [L - q[0], q[1], q[2]]; });
    var idx = function (t) { var a = 0, b = P.length - 1, m; while (a < b) { m = (a + b) >> 1; if (P[m][0] < t) a = m + 1; else b = m; } return a; };
    var pos = function (t) { var k = Math.max(1, idx(t)), a = P[k - 1], b = P[k], f = Math.max(0, Math.min(1, (t - a[0]) / ((b[0] - a[0]) || 1))); return [a[1] + f * (b[1] - a[1]), a[2] + f * (b[2] - a[2])]; };
    var brg = function (a, b) { return Math.atan2(b[0] - a[0], b[1] - a[1]) * 180 / Math.PI; };
    var dA = function (a, b) { var x = b - a; while (x > 180) x -= 360; while (x < -180) x += 360; return x; };
    var near = function (Q, x, y) { var best = null; for (var q = 1; q < Q.length; q++) { var a = Q[q - 1], b = Q[q], dx = b[0] - a[0], dy = b[1] - a[1], l2 = dx * dx + dy * dy || 1,
      f = Math.max(0, Math.min(1, ((x - a[0]) * dx + (y - a[1]) * dy) / l2)), dd = Math.hypot(x - a[0] - f * dx, y - a[1] - f * dy);
      if (!best || dd < best.dist) best = { dist: dd, s: dx * (y - a[1]) - dy * (x - a[0]) > 0 ? 1 : -1 }; } return best; };
    var lineOn = function (id, dir, x0, len) { var Q = dec(id), o = [];
      if (dir > 0) Q.forEach(function (q) { if (q[0] >= x0 - 1e-9 && q[0] <= x0 + len) o.push([q[1], q[2]]); });
      else Q.slice().reverse().forEach(function (q) { if (q[0] <= x0 + 1e-9 && q[0] >= x0 - len) o.push([q[1], q[2]]); });
      return o; };
    // (v4.64) the lanes before where the route leaves at tD (LNC above)
    var lanesAt = function (tD, side, ang) { if (!NET.tlanes || !NET.tlanes.length) return null;
      var G = lnGrid(), c = pos(tD), cx = Math.floor(c[0] / LNC.cell), cy = Math.floor(c[1] / LNC.cell), lo = tD - (Math.abs(ang) < 45 && side !== "U" ? LNC.backR : LNC.back), hi = tD + LNC.on,
        k0 = Math.max(1, idx(lo) - 1), k1 = Math.min(P.length - 1, idx(hi) + 1), best = null;
      for (var i = cx - 1; i <= cx + 1; i++) for (var j = cy - 1; j <= cy + 1; j++) (G[i + "," + j] || []).forEach(function (n) { var r = NET.tlanes[n], bt = null;
        for (var q = k0; q <= k1; q++) { var a = P[q - 1], b = P[q], dx = b[1] - a[1], dy = b[2] - a[2], l2 = dx * dx + dy * dy || 1,
          f = Math.max(0, Math.min(1, ((r[0] - a[1]) * dx + (r[1] - a[2]) * dy) / l2)), dd = Math.hypot(r[0] - a[1] - f * dx, r[1] - a[2] - f * dy);
          if (dd <= LNC.near && (!bt || dd < bt.dd)) bt = { dd: dd, t: a[0] + f * (b[0] - a[0]) }; }
        if (!bt || bt.t < lo || bt.t > hi) return;
        if (Math.abs(dA(brg(pos(bt.t - 0.06), pos(bt.t - 0.005)), r[2])) > LNC.ang) return;
        if (!best || bt.t > best.t) best = { t: bt.t, r: r }; });
      return best ? laneOk(best.r[3], side, ang, tD - best.t <= LNC.back) : null; };
    var C = [];
    segs.forEach(function (s, k) { if (!k) return;
      var pa = R.path[k - 1], pb = R.path[k], sa = segs[k - 1], I = back ? [pb[0], -pb[1]] : pa, Y = back ? [pa[0], -pa[1]] : pb;
      // where the route leaves I and joins Y (km along each edge, forward)
      var xI = back ? (pb[1] > 0 ? s.lo : s.hi) : (pa[1] > 0 ? sa.hi : sa.lo), xY = back ? (pa[1] > 0 ? sa.hi : sa.lo) : (pb[1] > 0 ? s.lo : s.hi);
      var eI = NET.edges[I[0]], eY = NET.edges[Y[0]], rI = refAt(eI, Math.max(0, Math.min(eI.L, xI - 0.01 * I[1]))), rY = refAt(eY, Math.max(0, Math.min(eY.L, xY + 0.01 * Y[1])));
      if (!s.joint && rI === rY) return; // straight through on the same road
      C.push({ t: back ? L - s.off : sa.end, g: s.off - sa.end, I: I, Y: Y, xI: xI, nd: canon(I[1] > 0 ? eI.to : eI.from), rI: rI, rY: rY, j: s.joint ? (back && NET.joints[rkey(pa, pb)] ? rkey(pa, pb) : jkey(pa, pb)) : "", mv: jk2(I, Y) });
    });
    segs.forEach(function (s) { var rs = s.e.roads || [], go = s.fwd !== back;
      for (var q = 1; q < rs.length; q++) { var x = rs[q].d0; if (x <= s.lo + 0.05 || x >= s.hi - 0.05 || rs[q].ref === rs[q - 1].ref) continue;
        var d = s.fwd ? s.off + (x - s.lo) : s.off + (s.hi - x);
        C.push({ t: back ? L - d : d, nd: null, rI: go ? rs[q - 1].ref : rs[q].ref, rY: go ? rs[q].ref : rs[q - 1].ref, j: "" }); } });
    // (line 6 round 24, L6-212) a number that changes along a section just past a corner, this way: Nong Khai, the link from the bypass 247
    // meets Hwy 212 at a corner of 87° and the number changes where the link leaves 212 going west (OSRM's "turn slight left") — going east
    // it changes past the corner, the line carried on from there went straight on along 212 and the right turn onto it had no sign. Where
    // the line turns 55° or more in the 450 m before the change: where that corner starts (15° off the way in), tried when the change
    // itself finds no turn (below: the signs that were found stay as they were)
    C.forEach(function (c) { if (c.nd || c.t < 0.7) return; var hb = brg(pos(c.t - 0.6), pos(c.t - 0.45));
      if (Math.abs(dA(hb, brg(pos(c.t + 0.02), pos(c.t + 0.15)))) < TN.turn) return;
      var t0 = c.t - 0.45; while (t0 < c.t - 0.02 && Math.abs(dA(hb, brg(pos(t0), pos(t0 + 0.05)))) < 15) t0 += 0.01; c.tc = t0; });
    // (line 3 round 30, P114) the same just after the change, this way: Saraburi going back (M1 d 0.945, Hwy 1 -> 2). The number changes
    // where the ramp the way out takes joins Hwy 1 (OSRM "turn straight"), 0.38 km before the corner where the way back leaves Hwy 1 south
    // on the left for the Hwy 2 frontage road (OSRM "turn slight left", then 82° left: missed, the truck is on Hwy 1 to Bangkok) — the line
    // carried on from the change ran 300 m down the ramp and found no turn: no sign. Where the line turns 55° or more between just before the
    // change and 450-600 m after it (and no corner before it, L6-212): from where that corner starts (15° off the way in), tried last
    C.forEach(function (c) { if (c.nd || c.tc != null || c.t < 0.2 || c.t > L - 0.7) return; var hb = brg(pos(c.t - 0.15), pos(c.t - 0.02));
      if (Math.abs(dA(hb, brg(pos(c.t + 0.45), pos(c.t + 0.6)))) < TN.turn) return;
      var t0 = c.t + 0.02; while (t0 < c.t + 0.45 && Math.abs(dA(hb, brg(pos(t0), pos(t0 + 0.05)))) < 15) t0 += 0.01; c.ta = t0; });
    // (line 6 round 28, L6-238) the same at a node, where the number changes there and the line runs on past it the way it went (no sign):
    // Kalasin's interchange ks214 going south-west (Somdet -> Kalasin, X2 back onto S2b) — 214 turns 121° right 0.55 km before the node into
    // the slip road beside Hwy 12 and runs on beside it onto Hwy 12, while 214 itself goes on over the bypass (to Roi Et): no sign where the
    // truck leaves 214 (going north-east the ramp has "↰ 214" from where it leaves Hwy 12 to that corner). Where the line turns 55° or more
    // (up to 150°) within the 750 m before the node: from that corner, as a line carried on (tried only when the node finds no turn)
    C.forEach(function (c) { if (!c.nd || c.t < 1) return; var best = null;
      for (var t1 = c.t - 0.75; t1 <= c.t - 0.1 + 1e-9; t1 += 0.025) { var tu = Math.abs(dA(brg(pos(t1 - 0.25), pos(t1 - 0.1)), brg(pos(t1 + 0.1), pos(t1 + 0.25)))); if (!best || tu > best.tu) best = { t: t1, tu: tu }; }
      if (!best || best.tu < TN.turn || best.tu > 150) return;
      var hb = brg(pos(best.t - 0.25), pos(best.t - 0.1)), t0 = best.t - 0.2; while (t0 < best.t + 0.1 && Math.abs(dA(hb, brg(pos(t0), pos(t0 + 0.05)))) < 15) t0 += 0.01; c.tn0 = t0; });
    // (line 6 round 18, L6-155) where the route turns at a junction and its road number stays (Det Udom: Hwy 24 left onto ถนนสถลมาร์ค at the
    // light, N1 d 251.4; Buriram's Hwy 226 at two lights; Phimai's Hwy 206; Borabue's Hwy 23): the road turns 55° or more (from 400-200 m
    // before its sharpest point to 100-300 m after), sharply at the junction (35° or more in 70 m: not a highway's long bend), and another
    // road there goes on another way (a side road of the road picture, cor.jx, 30° or more off both the way out and the way back), with a
    // light there or that road a main one (OSM trunk / primary / secondary / tertiary: c 0-1). Not at a roundabout, not within 150 m of a
    // joint piece (the end of a ramp: its own sign, Pak Thong Chai's 24 -> 304, Khon Kaen's road beside Hwy 2 onto Hwy 12), nor near a
    // turn found above. Where: the corner (the road 15° off the way in); the arrow the way it turns; no 12 m test (the line bends into it)
    var lg = back ? "N" : "S", sigs = (cor.signals || {})[lg] || [],
      rbAt = function (d) { return segs.some(function (s) { return (s.e.rb || []).some(function (x) { return Math.abs((s.fwd ? s.off + (x - s.lo) : s.off + (s.hi - x)) - d) < 0.2; }); }); },
      jtAt = function (d) { return segs.some(function (s, k) { return k > 0 && s.joint && d >= segs[k - 1].end - 0.15 && d <= s.off + 0.15; }); };
    var JB = [];
    (cor.jx || []).forEach(function (J) { var tj = back ? L - J[0] : J[0]; if (tj < 0.45 || tj > L - 0.45) return;
      var at = tj, sh = 0; for (var c2 = tj - 0.1; c2 <= tj + 0.1 + 1e-9; c2 += 0.01) { var qq = Math.abs(dA(brg(pos(c2 - 0.06), pos(c2 - 0.01)), brg(pos(c2 + 0.01), pos(c2 + 0.06)))); if (qq > sh) { sh = qq; at = c2; } }
      if (sh < TN.sharp) return;
      var hin = brg(pos(at - 0.4), pos(at - 0.2)), hout = brg(pos(at + 0.1), pos(at + 0.3)), turn = dA(hin, hout);
      // (line 6 round 26, L6-232) a corner at the end of a bend: Loei, Hwy 201 at the light in town (U4 d 1.03, OSRM "continue right" 90°): the road
      // bends into it, and from 400-200 m before the turn read 52° (going north) / -22° (going south) — no sign. A corner of 60° or more within
      // 50 m: the corner itself (150-50 m before to 50-150 m after), 70° or more
      if (Math.abs(turn) < TN.turn && sh >= TN.corner) { var h2 = brg(pos(at - 0.15), pos(at - 0.05)), o2 = brg(pos(at + 0.05), pos(at + 0.15)), t2 = dA(h2, o2);
        if (Math.abs(t2) >= TN.cturn && Math.abs(t2) <= 150) { hin = h2; hout = o2; turn = t2; } }
      var hS = back ? brg(pos(tj + 0.025), pos(tj - 0.025)) : brg(pos(tj - 0.025), pos(tj + 0.025)), B = hS + J[1];
      // (line 3 round 31, P116) a main road (c 0-1) straight on ahead (within 20° of the way in) where the route bends off 40° or more: the truck
      // that keeps straight is on that road — Phayakkhaphum Phisai, 219 going south bends 48° left into the town at the 2444 junction (J1 d
      // 69.08, OSRM "turn left"; 2444 runs on south-east): no sign under 55°. From 40° there
      var ahead = J[2] <= 1 && Math.abs(dA(hin, B)) <= TN.ahead;
      if (Math.abs(turn) < (ahead ? TN.turnA : TN.turn) || Math.abs(turn) > 150) return;
      if (Math.abs(dA(hout, B)) < TN.other || Math.abs(dA(hin + 180, B)) < TN.other) return; // the road the route takes, or the one it came on
      var dAt = back ? L - at : at;
      if (!(J[2] <= 1 || sigs.some(function (x) { return Math.abs(x - dAt) <= 0.15; })) || rbAt(dAt) || jtAt(dAt)) return;
      // the corner: back from its sharpest point while the road is 15° or more off the way in
      var t0 = at; while (t0 > at - 0.2 && Math.abs(dA(hin, brg(pos(t0 - 0.03), pos(t0 + 0.02)))) >= 15) t0 -= 0.005;
      JB.push({ t: t0, at: at, turn: turn, hin: hin });
    });
    JB.sort(function (a, b) { return a.t - b.t; }).forEach(function (b) {
      if (C.some(function (c) { return Math.abs(c.t - b.at) < 0.4; })) return; // a turn found above (a joint, the number changes) or one already here
      var rf = (cor.roads.filter(function (r) { var d = back ? L - b.at : b.at; return d >= r.d0 - 1e-6 && d <= r.d1 + 1e-6; })[0] || {}).ref || "";
      C.push({ t: b.t, nd: null, rI: rf, rY: rf, j: "", kind: "jx", turn: b.turn, hin: b.hin }); });
    // (line 6 round 31, line 7 L7-181 L7-172) junction signs set by hand (NET.jxs, src/build2.py: the section, its km, the leg the truck drives
    // it "F"/"B" or both, "st" a roundabout the route goes straight through and its length): where the road turns at a junction the road
    // picture does not know as a main one and no light is mapped — Hwy 224 at สี่แยกกุดโบสถ์ (km 99+107, a flashing light; 224 turns 80-90°)
    // and at km ~117 (224 turns 90°; 2446 to Pakham goes straight on): no sign as L6-155 has them. The turn as L6-155 measures it (55-150°);
    // a roundabout: "↑" (Ta Phraya on 348 going south: which way out). Screen only, no sound (the user's rule for junction signs)
    (NET.jxs || []).forEach(function (x) {
      segs.forEach(function (s) { var id = R.path[s.k] && R.path[s.k][0]; if (id !== x.e || x.d < s.lo - 0.02 || x.d > s.hi + 0.02) return;
        if (x.leg && (x.leg === "F") !== ((lg === "S") === s.fwd)) return;
        var d = s.fwd ? s.off + (x.d - s.lo) : s.off + (s.hi - x.d), tj = back ? L - d : d; if (tj < 0.6 || tj > L - 0.8) return;
        if (C.some(function (c) { return Math.abs(c.t - tj) < 0.4; })) return; // (a turn found already)
        var rf = (cor.roads.filter(function (r) { return d >= r.d0 - 1e-6 && d <= r.d1 + 1e-6; })[0] || {}).ref || "";
        if (x.st) { var sp = x.st, ov2 = dA(brg(pos(tj - 0.4), pos(tj - 0.2)), brg(pos(tj + sp + 0.1), pos(tj + sp + 0.3)));
          if (Math.abs(ov2) < TN.ang) C.push({ t: tj, nd: null, rI: rf, rY: rf, j: "", kind: "jxs", ov: ov2, span: sp }); return; }
        var at = tj, sh = 0; for (var c3 = tj - 0.15; c3 <= tj + 0.15 + 1e-9; c3 += 0.01) { var q3 = Math.abs(dA(brg(pos(c3 - 0.06), pos(c3 - 0.01)), brg(pos(c3 + 0.01), pos(c3 + 0.06)))); if (q3 > sh) { sh = q3; at = c3; } }
        var hin = brg(pos(at - 0.4), pos(at - 0.2)), turn = dA(hin, brg(pos(at + 0.1), pos(at + 0.3)));
        if (Math.abs(turn) < TN.turn && sh >= TN.corner) { var h2 = brg(pos(at - 0.15), pos(at - 0.05)), t2 = dA(h2, brg(pos(at + 0.05), pos(at + 0.15))); if (Math.abs(t2) >= TN.cturn) { hin = h2; turn = t2; } }
        if (Math.abs(turn) < TN.turn || Math.abs(turn) > 150) return;
        var t0 = at; while (t0 > at - 0.2 && Math.abs(dA(hin, brg(pos(t0 - 0.03), pos(t0 + 0.02)))) >= 15) t0 -= 0.005;
        C.push({ t: t0, nd: null, rI: rf, rY: rf, j: "", kind: "jx", turn: turn, hin: hin }); }); });
    C.sort(function (a, b) { return a.t - b.t; });
    // (line 6 round 32, L6-264) a joint with a U-turn of its own (OSRM "continue uturn": a bend of 150° or more at R 25 m or less in J.c, 100 m
    // or more along it), driven its own way: Korat's 2 -> 224, Sikhio's 2 -> 201 / 24, Khon Kaen's 2 -> 230 east, the 290 ring (on past w290 /
    // kr290 to a U-turn on 290 / 226 and back), Korat's 2 -> 304 -> 204. A sign "↶" of its own where it turns back (kind "u"), the road it
    // goes to and its names: there was none — the 290 ring's U-turns had no sign at all, Sikhio going west read "↰ 201" at the junction where
    // the truck keeps straight on 1.1 km to the U-turn. The joint's own sign where it leaves the road stays where it leaves it there (a ramp:
    // 2 -> 304 for 204, 290 -> 226, 12 -> 2), not where it keeps straight on to the U-turn (no bend of 45° or more in the joint before it, the
    // way 25° or less from the way in): "↶" only (Khon Kaen's 2 -> 230 east read "↰ 230" at แยกเมืองเก่า, where v4.42's ramp to 230 west is)
    var uBs = function (J) { return String((J && J.c) || "").split(";").map(function (x) { return x.split(","); }); };
    C.slice().forEach(function (c) { if (!c.nd || !c.j || c.j !== c.mv || c.t < 0.2) return; var J = NET.joints[c.j], B = J && J.u ? uBs(J) : [],
        ub = B.filter(function (x) { return x[3] === "R" && +x[5] >= 150 && +x[4] <= 25 && +x[0] >= 0.1; })[0], tU = ub ? c.t + +ub[0] : null; // (L6-272: to the right only)
      if (tU === null || tU > L - 0.2) return;
      C.push({ t: tU, nd: null, rI: c.rI, rY: c.rY, j: c.j, mv: c.mv, kind: "u", node0: c.nd });
      if (!B.some(function (x) { return +x[0] >= 0 && +x[0] < +ub[0] && +x[5] >= 45; }) && Math.abs(dA(brg(pos(c.t - 0.15), pos(c.t - 0.02)), brg(pos(tU - 0.15), pos(tU - 0.05)))) <= 25) c.t = -1; });
    C.sort(function (a, b) { return a.t - b.t; });
    // (towns as brWalk has them: a node with no "dest" is one too, Buriram; a junction's own name is not, "แยก ทล.2–224")
    var wps = cor.wps.filter(function (w) { return (w.dest || (w.id && townOf(w.id))) && !/^แยก/.test(w.n) && !w.ns; }).map(function (w) { return { n: w.n, t: back ? L - w.d : w.d, node: !!(w.id && NET.nodes[w.id] && !NET.nodes[w.id].mj) }; }).sort(function (a, b) { return a.t - b.t; }); // (v4.61: not a town at a new road's junction, "mj": the signs name what they named)
    // a leg that ends at a junction (Korat – Ubon going back ends at "แยก ทล.2–224", no R.names): its end as the route's name has it
    var ew = cor.wps.slice().sort(function (a, b) { return back ? b.d - a.d : a.d - b.d; }).pop(), parts = String(R.n || "").split(" – ");
    // (line 6 round 19, L6-168) a trip from "ไปไหน" to a place to deliver to, whose last section ends at a junction: the place's name went
    // to that far end, and a town past the place came before it — Kham Nam Saep to Lotus's Khueang Nai read "↰ 231 ยโสธร · Lotus's
    // เขื่องใน" (Yasothon is 60 km past Lotus's). The place where its way in is, no town past it
    var pd = !back && R.plan && /^p:/.test(R.plan.to || "") && cor.dests.filter(function (x) { return x.id === R.plan.to.slice(2) && x.S; })[0];
    if (ew && /^แยก/.test(ew.n) && parts.length > 1) {
      if (pd) { wps = wps.filter(function (w) { return w.t <= pd.S.d + 0.3; }); wps.push({ n: parts[parts.length - 1], t: pd.S.d, node: true, poi: true }); }
      else wps.push({ n: back ? parts[0] : parts[parts.length - 1], t: back ? L - ew.d : ew.d, node: true });
    }
    // (line 6 round 19, L6-167) the roads of this leg in order, one piece per number: a turn onto a bypass — a road that comes back onto the
    // number it left within 15 km (Yasothon's 292, Roi Et's ring road 232, Maha Sarakham's 291) — does not name the town it goes round
    // (Hwy 23 going north read "↱ 292 ยโสธร · ร้อยเอ็ด": straight on is the way into Yasothon), unless it is where the trip ends
    var MR = []; cor.roads.map(function (r) { return back ? { t0: L - r.d1, t1: L - r.d0, ref: r.ref } : { t0: r.d0, t1: r.d1, ref: r.ref }; }).sort(function (a, b) { return a.t0 - b.t0; })
      .forEach(function (r) { var l = MR[MR.length - 1]; if (l && l.ref === r.ref && r.t0 - l.t1 < 0.05) l.t1 = Math.max(l.t1, r.t1); else MR.push({ t0: r.t0, t1: r.t1, ref: r.ref }); });
    var bypassEnd = function (t, rI, rY) { if (!rI || !rY || rI === rY) return null;
      for (var i = 0; i < MR.length; i++) { var r = MR[i], nx = MR[i + 1]; if (r.ref !== rY || t < r.t0 - 0.3 || t > r.t1) continue;
        return nx && nx.ref === rI && nx.t0 - r.t1 < 0.5 && r.t1 - t <= TN.bypass ? r.t1 : null; }
      return null; };
    var pv = NET.pv || {};
    // (line 6 round 32, L6-263) a node that is a roundabout: an edge there has OSRM's roundabout (its "rb") within 100 m of its end at it
    var rbNode = function (nd) { return (gr[nd] || []).some(function (x) { var e = NET.edges[x.id]; return (e.rb || []).some(function (r) { return x.dir > 0 ? r <= 0.1 : r >= e.L - 0.1; }); }); };
    C.forEach(function one(c) {
      if (c.t < 0.2 || c.t > L - 0.2) return;
      // the way ahead, after the line the route came on (400 m)
      // (the line's points are 25 m bins of route km: up to the point where it leaves, not an interpolation past it into the turn)
      var Q = [], line = false, came = [pos(c.t - 0.4)];
      // (v4.76, user 5 Dec 2026 18:47) a joint that starts on a frontage road (net_joints PAR: its "ln" piece from 0 flagged [7]) and is longer
      // than TN.far: its way ahead as long as it (a U-turn joint or a ramp on a named road as before: no sign where it goes straight on)
      var JJ = c.j && NET.joints[c.j], par0 = !!JJ && (JJ.ln || []).some(function (z) { return z[7] && z[0] < 0.05; });
      var farQ = par0 && c.nd && c.g > TN.far ? Math.min(c.g + 0.1, 3) : TN.far; c.t0 = c.t;
      for (var q1 = idx(c.t - 0.4); q1 < P.length && P[q1][0] <= c.t + BIN / 2 + 1e-9; q1++) came.push([P[q1][1], P[q1][2]]);
      if (c.nd) {
        var eI = NET.edges[c.I[0]], rest = c.I[1] > 0 ? eI.L - c.xI : c.xI;
        if (rest > 0.02) Q = lineOn(c.I[0], c.I[1], c.xI, farQ);
        // (line 6 round 32, L6-275) not a road of that number whose line from the node is the line the route came in on (its first 300 m within
        // 10 m of it): Kalasin's ks214 (v4.44) — the node is on Hwy 12 500 m west of the 214 crossing, and A44 (214 south) starts there back east
        // on the very ramp line X2 came in on: as the way ahead it put the route 12 m off at the node, "↰ 12" (15°) there — left from 214
        // southbound is the ramp to Hwy 12 EAST — instead of "↱ 12" where the route's line leaves 214 (L6-238, as before v4.44)
        var cameBack = rest < 0.02 ? lineOn(c.I[0], -c.I[1], c.I[1] > 0 ? eI.L : 0, 0.3) : [];
        if (rest < farQ) { var on = (gr[c.nd] || []).filter(function (x) { if (x.id === c.I[0] || x.id === c.Y[0]) return false; var f = NET.edges[x.id]; if (refAt(f, x.dir > 0 ? 0 : f.L) !== c.rI) return false;
            var Lx = lineOn(x.id, x.dir, x.dir > 0 ? 0 : f.L, 0.3), bk = cameBack.length > 1 && Lx.length > 2 && Lx.every(function (p) { return near(cameBack, p[0], p[1]).dist < 10; }); if (bk) c.onBack = 1; return !bk; })[0];
          // (line 6 round 24, L6-211) a node of two places (Nong Khai's แยกเข้าเมืองหนองคาย: Hwy 2 from Udon ends 1.1 km from where the bypass
          // 247 meets the Hwy 2 bypass E5): the road on under the same number starts away from where the route is — it goes off by a ramp
          // somewhere else (E5 going east: Hwy 2 south is the loop ramp off on the left before the node). Its line from there is no way
          // ahead: the route on 247 read "↰ 247 โพนพิสัย · บึงกาฬ" where it keeps straight on and the ramp on the left goes to Udon. With
          // no joint of its own and the route straight on across the node (under 30°): only the number changes, no sign
          if (on && !c.j) { var qa = dec(c.I[0]), qb = dec(on.id), pa2 = c.I[1] > 0 ? qa[qa.length - 1] : qa[0], pb2 = on.dir > 0 ? qb[0] : qb[qb.length - 1];
            if (Math.hypot(pa2[1] - pb2[1], pa2[2] - pb2[2]) > 60) { if (Math.abs(dA(brg(pos(c.t - 0.15), pos(c.t - 0.02)), brg(pos(c.t + 0.02), pos(c.t + 0.15)))) < TN.ang) return; on = null; } }
          if (on) Q = Q.concat(lineOn(on.id, on.dir, on.dir > 0 ? 0 : NET.edges[on.id].L, farQ - rest)); }
      }
      if (Q.length < 2) { var a = pos(c.t - 0.15), b = pos(c.t - 0.02), l = Math.hypot(b[0] - a[0], b[1] - a[1]) || 1, ux = (b[0] - a[0]) / l, uy = (b[1] - a[1]) / l;
        came = [pos(c.t - 0.4)]; for (var q4 = idx(c.t - 0.4); q4 < P.length && P[q4][0] < c.t - 0.02; q4++) came.push([P[q4][1], P[q4][2]]);
        Q = [b, [b[0] + ux * 1000 * TN.far, b[1] + uy * 1000 * TN.far]]; line = true; }
      Q = came.concat(Q);
      // (line 6 round 26, L6-230) straight across a junction of three roads or more where only the number changes, with no turning movement
      // of its own (the network goes straight on there): Hwy 202 across Hwy 23 onto the Yasothon bypass 292 at its west end (a crossroads
      // with lights; OSRM "new name straight" both ways) read "↱ 292" / "↰ 202", or nothing, as the 25 m points fell — the line jogs 52°
      // through the junction, 3° from 400-200 m before to 100-300 m after. Under 12° that way: "↑" (ui.js) there, the number and where
      // it goes as before, until 100 m past
      // (v4.30, line 1 merging L6-230 with line 3 round 27 P101: ys202w's 202 <-> 292 is a joint of its own now, on OSRM's straight line — a joint
      // OSRM goes "new name straight" on (NET.joints[..].st, tools/net_joints.py JSTRAIGHT) is straight across as at a node)
      var ov = c.nd && (!c.j || (NET.joints[c.j] || {}).st) && !c.kind && (gr[c.nd] || []).length >= 3 ? dA(brg(pos(c.t - 0.4), pos(c.t - 0.2)), brg(pos(c.t + 0.1), pos(c.t + 0.3))) : null;
      // (line 6 round 28, L6-239) the same along a section, at a crossroads with lights where a main road crosses (OSM trunk / primary /
      // secondary / tertiary, cor.jx c 0-1, within 60 m; a light within 100 m) and only the number changes: Somdet, 299 -> 213 going to Sakon
      // Nakhon (X2 d 45.72: a main road off on both sides, 0° through) had no sign — the sign before it reads "↱ 299 สมเด็จ · สกลนคร"
      if (ov === null && !c.nd && !c.kind && c.tc == null && !c.rt && c.rI !== c.rY) { var dX = back ? L - c.t : c.t;
        // (line 3 round 31, P117) or with no light, where that main road leaves 45° or more off the way: Buriram, 219 going south becomes the
        // ring road 288 at the fork where 219 itself turns off west into the town (J2 d 65.53; OSM w285634394, the side roads 59-150° right) —
        // the route runs straight on (OSRM 202° -> 207°), and its 15° bend 200 m on read "↱ 288 บุรีรัมย์" (the fork test, 60 m off a line
        // carried straight), the side the town road leaves on
        if ((cor.jx || []).some(function (J) { return Math.abs(J[0] - dX) <= 0.06 && J[2] <= 1 && (Math.abs(J[1]) >= TN.side || sigs.some(function (x) { return Math.abs(x - dX) <= 0.1; })); }))
          ov = dA(brg(pos(c.t - 0.4), pos(c.t - 0.2)), brg(pos(c.t + 0.1), pos(c.t + 0.3))); }
      if (c.kind === "jxs") ov = c.ov; // (line 6 round 31) a roundabout the route goes straight through (NET.jxs "st")
      // (line 6 round 32, L6-274) straight across a node where the road of the number the route leaves turns off itself (45° or more off the way in)
      // and the route's own line runs through the node within 12° (150-20 m before to 20-150 m after): ตาฮะ ta215 (v4.48), 214 north from Surin
      // goes on as 215 to Roi Et (C44t.f>B48.t at the node) while 214 turns off left 90° for Chumphon Buri — the line's soft bend 400-200 m
      // before read 15° (L6-230 wants under 12°): "↱ 215 สุวรรณภูมิ · ร้อยเอ็ด", 0° where it leaves. "↑ 215" as the other way's "↑ 214"
      if (ov !== null && Math.abs(ov) >= TN.straight && Math.abs(ov) < TN.ang && c.nd && !c.j && c.I && c.rI !== c.rY) {
        var hIn = brg(pos(c.t - 0.15), pos(c.t - 0.02)), ovn = dA(hIn, brg(pos(c.t + 0.02), pos(c.t + 0.15)));
        if (Math.abs(ovn) < TN.straight && (gr[c.nd] || []).some(function (x) { var f = NET.edges[x.id]; if (x.id === c.I[0] || x.id === c.Y[0] || refAt(f, x.dir > 0 ? 0 : f.L) !== c.rI) return false;
            var Lx = lineOn(x.id, x.dir, x.dir > 0 ? 0 : f.L, 0.2); return Lx.length > 1 && Math.abs(dA(hIn, brg(Lx[0], Lx[Lx.length - 1]))) >= TN.side; })) ov = ovn; }
      var st = (ov !== null && Math.abs(ov) < TN.straight) || c.kind === "jxs";
      // where the route is 12 m off it
      // (line 6 round 32, L6-262) up to the 25 m point at 300 / 800 m on, whatever the float sum: Khao Hin Son going north (331 -> 304,
      // sriracha-aranyaprathet) — after the cut at kh359 (v4.38) the change is 113.035 - 5.185 = 107.85 (was 151.36 - 43.51 =
      // 107.85000000000002), 107.85 + 0.3 fell 1e-14 short of the point at 108.15, the first one 12 m off: the sign "↱ 304" was gone
      var k0 = idx(c.t - 0.05), hit = null, prevT = c.t, lim = c.t + (line ? TN.near : farQ) + 1e-6;
      if (!st) for (var q = k0; q < P.length && P[q][0] <= lim; q++) { var n = near(Q, P[q][1], P[q][2]); if (n.dist >= TN.off) { hit = { q: q, n: n }; break; } prevT = P[q][0]; }
      var late = !!hit && P[hit.q][0] > c.t + TN.far; // (v4.76) the sign where the joint leaves the road it is on
      if (!hit && !c.kind && !st) { if (c.tc != null) { c.t = c.tc; c.tc = null; c.rt = 1; one(c); } // (L6-212: from the corner)
        else if (c.tn0 != null) { c.t = c.tn0; c.tn0 = null; c.node0 = c.nd; c.nd = null; c.j = ""; c.rt = 1; one(c); } // (L6-238: from the corner before the node)
        else if (c.ta != null) { c.t = c.ta; c.ta = null; c.rt = 1; one(c); } // (P114: from the corner just after the change)
        return; }
      var tD = Math.max(c.t - 0.05, prevT), hin = brg(pos(tD - 0.15), pos(tD - 0.02)), ang = dA(hin, brg(pos(tD + 0.03), pos(tD + 0.15)));
      if (st) { tD = c.t; hin = brg(pos(tD - 0.4), pos(tD - 0.2)); ang = ov; }
      if (c.kind === "jx") { tD = c.t; hin = c.hin; ang = c.turn; } // (L6-155) at the corner, the way it turns
      if (c.kind === "u") { tD = c.t; hin = brg(pos(tD - 0.15), pos(tD - 0.02)); ang = 180; if (!hit) hit = { q: 0, n: { dist: 0, s: 1 } }; } // (L6-264) where it turns back
      // a line carried on (no road ahead in the data) or the same road number on: a turn of 30° or more, or (another road) 60 m off it
      // 300 m on — a fork (Maha Sarakham's 291 going west); not a bend where only the name changes (Surin, Sisaket's edge: 15-43 m)
      var off3 = near(Q, pos(tD + 0.3)[0], pos(tD + 0.3)[1]).dist;
      if (!st && (line || c.rI === c.rY) && Math.abs(ang) < TN.ang && !(c.rI !== c.rY && off3 >= TN.fork)) {
        // (L6-275) and where that road was left out, only the number changing on with the line turned 55-150° within the 750 m before the node
        // (the other three ks214 legs, to Kalasin: "↱ 12" there, 0.55 km before, not at the node): from that corner (L6-238)
        if (c.nd && c.onBack && c.tn0 != null && !c.kind) { c.t = c.tn0; c.tn0 = null; c.node0 = c.nd; c.nd = null; c.j = ""; c.rt = 1; one(c); }
        return; }
      // a U-turn: within 700 m it comes back along the road it came on
      // (line 6 round 23, L6-201) the other way along it (135° or more off it there), not across it: a loop ramp of an interchange goes
      // over the road it left (Khon Kaen's แยกเมืองเก่า, Hwy 2 north onto 230 east; 230 north onto Hwy 12 east) and read "กลับรถ" (the
      // U-turn arrow). A loop is a ramp: on the left, as an interchange's ramps are (user 23 Oct "3 ก"; the way back from Hwy 12 onto 230,
      // the loop's line driven backwards, read "↱": the real ramp leaves on the left)
      var back2 = false, loop = false, before = []; for (var q2 = idx(tD - 2.6); q2 < P.length && P[q2][0] <= tD - 0.05; q2++) before.push([P[q2][1], P[q2][2]]);
      var crossAt = function (x, y, h) { var best = null; for (var q = 1; q < before.length; q++) { var a = before[q - 1], b = before[q], dx = b[0] - a[0], dy = b[1] - a[1], l2 = dx * dx + dy * dy || 1,
        f = Math.max(0, Math.min(1, ((x - a[0]) * dx + (y - a[1]) * dy) / l2)), dd = Math.hypot(x - a[0] - f * dx, y - a[1] - f * dy);
        if (!best || dd < best.dist) best = { dist: dd, off: Math.abs(dA(brg(a, b), h)) }; } return best; };
      if (before.length > 1 && !st) for (var q3 = Math.max(1, idx(tD + 0.12)); q3 < P.length - 1 && P[q3][0] <= tD + 0.7; q3++) { var m = crossAt(P[q3][1], P[q3][2], brg([P[q3 - 1][1], P[q3 - 1][2]], [P[q3 + 1][1], P[q3 + 1][2]]));
        if (m && m.dist < 80) { if (m.off >= 135) { back2 = true; break; } loop = true; } }
      var side = st ? "S" : back2 ? (slipL(NET.joints[c.j]) ? "L" : rampBack(NET.joints[c.j]) ? (hit.n.s > 0 ? "L" : "R") : "U") : loop ? "L" : c.kind === "jx" ? (ang < 0 ? "L" : "R") : hit.n.s > 0 ? "L" : "R"; // (P112: slipL)
      // (line 6 round 18, L6-156) a turn at a flat junction where the line swings the other way first (into the junction's middle) is the
      // way it turns: 30° or more the other way where it leaves (Nang Rong, Hwy 218 south right onto Hwy 24 for Nang Rong read "↰" — left
      // is Hwy 24 to Ubon; Udon's ring road onto Hwy 2 north; Khon Kaen, Hwy 12 onto Hwy 2 south). A ramp leaves at a small angle: as before
      if (!st && side !== "U" && !loop && Math.abs(ang) >= TN.ang && (side === "L") !== (ang < 0)) side = ang < 0 ? "L" : "R";
      // (line 6 round 32, L6-263) through a roundabout at the node: the way in bears left into the circle (traffic keeps left), so the first point
      // 12 m off is on the left whichever exit it takes — วงเวียนสนามไชย (sc311), 311 east round to 366 south (C43.f>B43.t, a right turn: OSRM
      // "rotary slight left" ... "exit rotary") read "↰" (5°). The side it goes out: the line 200-50 m before it leaves the road it is on to
      // 50-200 m after it is on the next, 30° to 150° off (a way round past 150°, a U-turn, as before)
      if (!st && c.nd && !c.kind && side !== "U" && rbNode(c.nd)) { var gq = c.g || 0, ovr = dA(brg(pos(c.t - 0.2), pos(c.t - 0.05)), brg(pos(c.t + gq + 0.05), pos(c.t + gq + 0.2)));
        if (Math.abs(ovr) >= TN.ang && Math.abs(ovr) <= 150 && (ovr < 0) !== (side === "L")) { side = ovr < 0 ? "L" : "R"; ang = ovr; } }
      // until the corner: a ramp or a parallel road that turns later (Khon Kaen's to Hwy 12: 0.5 km on) keeps the sign until 100 m past its
      // first 45° within 1.5 km, else 100 m past where it leaves
      var tE = tD + 0.1 + (c.span || 0); if (!st) for (var tc = tD; tc <= Math.min(tD + 1.5, L - 0.06); tc += 0.025) if (Math.abs(dA(hin, brg(pos(tc), pos(tc + 0.05)))) >= 45) { tE = Math.max(tE, tc + 0.1); break; }
      // the names: where the route goes — its end, and before it a province's town on the way, else a town of the network, else its
      // first town, 8 km or more on (Ban Phai -> 23: มหาสารคาม · ร้อยเอ็ด · Ban Phai going back: นครราชสีมา · สระบุรี · not the town the
      // truck is in: Maha Sarakham's 291 going west บรบือ · นครราชสีมา, Sisaket's streets กันทรารมย์ · อุบลฯ)
      var bE = bypassEnd(tD + 0.05, c.rI, c.rY), u0 = wps.filter(function (w) { return w.t > tD + 0.3; }), lw = u0[u0.length - 1],
        u = u0.filter(function (w) { return bE === null || w.t > bE + 0.5 || w === lw; }),
        last = u[u.length - 1], u8 = u.filter(function (w) { return w.t - tD >= 8 && last && w.n !== last.n; }),
        first = last && (u8.filter(function (w) { return pv[w.n] === w.n; })[0] || u8.filter(function (w) { return w.node; })[0] || u8[0]),
        to = last ? (first && !(last.poi && last.n.indexOf(first.n) >= 0) ? [first.n, last.n] : [last.n]) : []; // (L6-168) not "เขื่องใน · Lotus's เขื่องใน"
      if (c.kind === "u") side = "U"; // (L6-264)
      var tnO = { d: r2(back ? L - (late ? c.t0 : tD) : (late ? c.t0 : tD)), e: r2(back ? L - tE : tE), side: side, ref: c.rY, to: to, node: c.nd || c.node0 || "", j: c.j, mv: c.mv || "", ang: Math.round(ang), from: c.rI, own: 1, kind: c.kind || "" };
      if (c.kind !== "atg") { var ln = lanesAt(tD, side, ang); if (ln) tnO.ln = ln; } // (v4.64) its lanes
      out[back ? "N" : "S"].push(tnO);
    });
    // one per turn: two found within 300 m (a joint where the number changes too) are one, the first
    // (line 6 round 23, L6-202) a ramp that leaves at a junction's corner (L6-155 "jx", the number the same) and joins the other road where
    // the number changes within 600 m, the same way, is one turn: Khon Kaen's 230 onto Hwy 12 east had two signs 450 m apart, "↶ 230
    // มุกดาหาร" where the ramp leaves (230: the road it leaves) and "↶ 12 มุกดาหาร" where it joins Hwy 12. One, where it leaves, with the
    // road it goes to
    var o2 = []; out[back ? "N" : "S"].forEach(function (b) { var l = o2[o2.length - 1]; if (l && Math.abs((back ? l.d - b.d : b.d - l.d)) < 0.3) return;
      if (l && l.kind === "jx" && l.ref === l.from && b.ref !== b.from && b.side === l.side && (back ? l.d - b.d : b.d - l.d) < 0.6) {
        l.ref = b.ref; l.to = b.to; l.e = back ? Math.min(l.e, b.e) : Math.max(l.e, b.e); l.node = b.node || l.node; l.j = b.j || l.j; l.mv = b.mv || l.mv; l.kind = b.kind; return; }
      o2.push(b); });
    out[back ? "N" : "S"] = o2;
    return out;
  }

  // ---------- the network as a graph: where the truck is, and the way to a place (v4.4) ----------
  // every edge both ways; a node joins the edges that end there. Nodes in different places with the same town (korat on 304 and korat2 on
  // Hwy 2) were not joined up to v4.5: the way between them is through the city, which the app had no data for (line 6 L6-64: a shop in
  // Korat from the Pak Thong Chai depot came out 89-103 km, round by Sikhio). v4.6: NET.alias makes them one junction, now that NET.joints
  // has the real road between them through the Hwy 2 x 204 interchange, all four ways (src/build2.py sets it only then)
  var canon = function (n) { return (NET.alias && NET.alias[n]) || n; };
  var same = function (a, b) { return canon(a) === canon(b); };
  // what the joints add to a path's whole sections (km): the way to a place counts whole sections (tools/net_joints.py "dl"); v4.8 (line 6
  // L6-72): a joint still bridged by a straight piece adds that piece, as build does (from the Pak Thong Chai depot every row going north
  // was 0.32-0.34 km short: D to A2 is a straight piece of 307 m)
  var endXY = function (id, atEnd) { var P = dec(id), q = atEnd ? P[P.length - 1] : P[0]; return [q[1], q[2]]; };
  var jointsLen = function (path) { var t = 0; for (var k = 1; k < path.length; k++) { var a = path[k - 1], b = path[k], J = NET.joints && NET.joints[a[0] + "." + (a[1] > 0 ? "t" : "f") + ">" + b[0] + "." + (b[1] > 0 ? "f" : "t")];
    if (J) { if (J.dl) t += J.dl; continue; }
    var p = endXY(a[0], a[1] > 0), q = endXY(b[0], b[1] < 0), g = Math.hypot(q[0] - p[0], q[1] - p[1]) / 1000; if (g > 0.005) t += g; } return t; };
  // where a joint joins the next section (km along it), or null: a place on the part before it is not on the way
  // v4.10 (line 6 round 6, L6-67): places to deliver to whose way in is on the part of a section a joint goes past (Makro and Lotus's at
  // Korat: the ramp leaves Hwy 2 before the turn-in) — within 60 m of the joint's own line they are reached from it: s km along the joint
  var JD = {};
  var jointDests = function (key) {
    if (JD[key]) return JD[key];
    var J = NET.joints && NET.joints[key], out = []; if (!J) return (JD[key] = out);
    var ab = key.split(">"), x = ab[0].split("."), y = ab[1].split("."), Q = decXY(J.p), cum = [0], k;
    for (k = 1; k < Q.length; k++) cum.push(cum[k - 1] + Math.hypot(Q[k][0] - Q[k - 1][0], Q[k][1] - Q[k - 1][1]));
    var near = function (px, py) { var best = null; for (var q = 1; q < Q.length; q++) { var a = Q[q - 1], b = Q[q], dx = b[0] - a[0], dy = b[1] - a[1], l2 = dx * dx + dy * dy || 1,
      f = Math.max(0, Math.min(1, ((px - a[0]) * dx + (py - a[1]) * dy) / l2)), qx = a[0] + f * dx, qy = a[1] + f * dy, dd = Math.hypot(px - qx, py - qy);
      if (!best || dd < best.dd) best = { dd: dd, s: cum[q - 1] + f * Math.sqrt(l2), side: (dx * (py - a[1]) - dy * (px - a[0])) > 0 ? "L" : "R" }; } return best; };
    [[y[0], y[1] === "f" ? 1 : -1, "Y"], [x[0], x[1] === "t" ? 1 : -1, "X"]].forEach(function (pt) {
      var id = pt[0], dd = pt[1], e = NET.edges[id], lo, hi; if (!e) return;
      if (pt[2] === "Y") { lo = dd > 0 ? 0 : J.i; hi = dd > 0 ? J.i : e.L; } else { lo = dd > 0 ? J.o : 0; hi = dd > 0 ? e.L : J.o; }
      if (hi - lo < 0.02) return;
      (e.dests || []).concat(pumpsOf(id)).forEach(function (p) {
        var w = dd > 0 ? p.F : p.B; if (!w || w.d < lo - 1e-6 || w.d > hi + 1e-6) return;
        var P = dec(id), kk = 1; while (kk < P.length - 1 && P[kk][0] < w.d) kk++; var a = P[kk - 1], b = P[kk], f = Math.max(0, Math.min(1, (w.d - a[0]) / ((b[0] - a[0]) || 1)));
        var n1 = near(a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f); if (!n1 || n1.dd > 60) return;
        var n2 = near(p.lon * NET.kx - O[0], p.lat * KY0 - O[1]);
        out.push({ id: p.id, p: p, s: n1.s / 1000, side: n2.side, off: Math.round(n2.dd), u: w.u || 0, part: pt[2] });
      });
    });
    return (JD[key] = out);
  };
  var joinAt = function (a, b) { var J = NET.joints && NET.joints[a[0] + "." + (a[1] > 0 ? "t" : "f") + ">" + b[0] + "." + (b[1] > 0 ? "f" : "t")]; return J ? J.i : null; };
  var KY = 110574;
  var adj = null;
  function graph() {
    if (adj) return adj;
    adj = {};
    Object.keys(NET.edges).forEach(function (id) { var e = NET.edges[id], f = canon(e.from), t = canon(e.to);
      (adj[f] = adj[f] || []).push({ id: id, dir: 1, to: t, L: e.L });
      (adj[t] = adj[t] || []).push({ id: id, dir: -1, to: f, L: e.L }); });
    return adj;
  }
  // where a point is on the network: the nearest edge within lim metres → { id, d (km along the edge, forward), dist, brg (forward) }
  // (v4.63, user 13 Nov 17:12 "เช็คถนนหมายเลข 2 ช่วงจากสีคิ้ว-ปากช่อง ... ขึ้นว่าไม่มีข้อมูล") a divided road's other carriageway: an edge's line is
  // one carriageway; hi.pad "i,n,p;..." (tools/pad_net.py, OSM) says pieces i..i+n-1 of the line have the other one p metres across (+ left of
  // the way the edge runs). A point's distance across the line there is the nearer of the line and the line moved p across — the westbound
  // carriageway of Hwy 2 at Lam Takhong is 60 m off C1c's line, beyond the 25 m here and the 45 m of the "which road" tag
  var padOf = function (e) { var a = []; ((e.hi && e.hi.pad) || "").split(";").forEach(function (r) { if (!r) return; var q = r.split(","), i = +q[0], n = +q[1], p = +q[2]; for (var k = 0; k < n; k++) a[i + k] = p; }); return a; };
  function padDd(ax, ay, dx, dy, p, px, py) {
    var l = Math.hypot(dx, dy) || 1, t = ((px - ax) * dx + (py - ay) * dy) / l, o = t < 0 ? -t : t > l ? t - l : 0, c = (dx * (py - ay) - dy * (px - ax)) / l;
    return Math.hypot(o, Math.min(Math.abs(c), Math.abs(c - p)));
  }
  var SEGS = null;
  function where(lat, lon, lim) {
    if (!SEGS) { SEGS = []; Object.keys(NET.edges).forEach(function (id) { var P = dec(id), pd = padOf(NET.edges[id]); for (var k = 1; k < P.length; k++) { var a = P[k - 1], b = P[k];
      SEGS.push({ id: id, ax: a[1], ay: a[2], dx: b[1] - a[1], dy: b[2] - a[2], d0: a[0], d1: b[0], p: pd[k - 1] || 0 }); } }); }
    var px = lon * NET.kx - O[0], py = lat * KY - O[1], best = null;
    SEGS.forEach(function (s) { var l2 = s.dx * s.dx + s.dy * s.dy || 1, f = Math.max(0, Math.min(1, ((px - s.ax) * s.dx + (py - s.ay) * s.dy) / l2)), dd = s.p ? padDd(s.ax, s.ay, s.dx, s.dy, s.p, px, py) : Math.hypot(px - s.ax - f * s.dx, py - s.ay - f * s.dy);
      if (dd <= (lim || 1e9) && (!best || dd < best.dist)) best = { id: s.id, d: s.d0 + f * (s.d1 - s.d0), dist: dd, brg: (Math.atan2(s.dx, s.dy) * 180 / Math.PI + 360) % 360 }; });
    return best;
  }
  // the ramps (NET.joints) from the sections ids within lim metres of a point, nearest first (v4.8, line 6 L6-66): { key, X, Y, dX, dY (the
  // way each section is driven), dist (m), s (km along the ramp), brg (the way the ramp runs there) }
  var JSEGS = null;
  function whereJoints(lat, lon, lim, ids) {
    if (!NET.joints) return [];
    if (!JSEGS) { JSEGS = []; Object.keys(NET.joints).forEach(function (key) { var P = decXY(NET.joints[key].p), ab = key.split(">"), x = ab[0].split("."), y = ab[1].split("."), s0 = 0;
      for (var k = 1; k < P.length; k++) { var dx = P[k][0] - P[k - 1][0], dy = P[k][1] - P[k - 1][1], l = Math.hypot(dx, dy);
        JSEGS.push({ key: key, X: x[0], Y: y[0], dX: x[1] === "t" ? 1 : -1, dY: y[1] === "f" ? 1 : -1, ax: P[k - 1][0], ay: P[k - 1][1], dx: dx, dy: dy, s0: s0, l: l }); s0 += l; } }); }
    var px = lon * NET.kx - O[0], py = lat * KY - O[1], best = {};
    JSEGS.forEach(function (q) { if (ids && ids.indexOf(q.X) < 0) return;
      var l2 = q.dx * q.dx + q.dy * q.dy || 1, f = Math.max(0, Math.min(1, ((px - q.ax) * q.dx + (py - q.ay) * q.dy) / l2)), dd = Math.hypot(px - q.ax - f * q.dx, py - q.ay - f * q.dy);
      if (dd <= (lim || 1e9) && (!best[q.key] || dd < best[q.key].dist)) best[q.key] = { key: q.key, X: q.X, Y: q.Y, dX: q.dX, dY: q.dY, dist: dd, s: (q.s0 + f * q.l) / 1000, brg: (Math.atan2(q.dx, q.dy) * 180 / Math.PI + 360) % 360 }; });
    return Object.keys(best).map(function (k) { return best[k]; }).sort(function (a, b) { return a.dist - b.dist; });
  }
  // the shortest way from a point on an edge (going dir 1 forward / -1 backward along it) to a node: [[edge, dir], ...] or null
  // (v4.37) avoid: { edge id: 1 } kept off where there is another way (+500 km: NET.ban10, Saraburi's ban for 10 wheels or more)
  // (v4.64) a start's search kept (the last 6: its edge, way and the sections to avoid) and gone on with only as far as the node asked for —
  // "ไปไหน" asks for every place from one start, and with v4.64's roads the list took 1.4 times as long. The same steps as one search that
  // never stopped: where it stopped at a node, that node's roads are looked at first when it goes on (hold); a node's way is final when it
  // is taken off the queue, so each way is the one the search that stopped there found
  var RW66 = null, rw66 = function (id) { if (!RW66) { RW66 = {}; Object.keys(NET.edges).forEach(function (k) { var rs = NET.edges[k].roads || [];
      if (rs.length && rs.every(function (r) { return /^[ก-ฮ]{2}\.\d{4}$/.test(String(r.ref || "")); })) RW66[k] = 1.5;
      else if (rs.length && rs.every(function (r) { return /^\d{4}$/.test(String(r.ref || "")); })) RW66[k] = 1.2; }); } return RW66[id] || 1; }; // (v4.66) a rural road's km x 1.5 in the plans; (v4.67) a 4-digit road's x 1.2
  // (v4.70) the searches' queue: a heap of [way, order put on, node / state] — the least way first, the one put on first of two the same
  var hless = function (a, b) { return a[0] < b[0] || (a[0] === b[0] && a[1] < b[1]); };
  function hpush(h, a) { var i = h.length; h.push(a); while (i > 0) { var p = (i - 1) >> 1; if (!hless(a, h[p])) break; h[i] = h[p]; i = p; } h[i] = a; }
  function hpop(h) { var top = h[0], last = h.pop(), n = h.length; if (n) { var i = 0;
      for (;;) { var l = 2 * i + 1, r = l + 1, m = l; if (l >= n) break; if (r < n && hless(h[r], h[l])) m = r; if (!hless(h[m], last)) break; h[i] = h[m]; i = m; }
      h[i] = last; } return top; }
  var P0C = [];
  function plan0(fromEdge, fromDir, toNode, avoid) {
    var G = graph(), e0 = NET.edges[fromEdge], start = canon(fromDir > 0 ? e0.to : e0.from); toNode = canon(toNode);
    var ak = avoid ? Object.keys(avoid).filter(function (k) { return avoid[k]; }).sort().join(",") : "", key = fromEdge + "|" + fromDir + "|" + ak, T = null;
    for (var c = 0; c < P0C.length; c++) if (P0C[c].key === key && P0C[c].G === G) { T = P0C.splice(c, 1)[0]; break; }
    if (!T) { T = { key: key, G: G, dist: {}, prev: {}, done: {}, q: [[0, 0, start]], n: 1, hold: null }; T.dist[start] = 0; }
    P0C.unshift(T); if (P0C.length > 6) P0C.pop();
    var dist = T.dist, prev = T.prev, done = T.done, q = T.q;
    var relax = function (u) { (G[u] || []).forEach(function (x) { if (x.id === fromEdge) return; var nd = dist[u] + x.L * rw66(x.id) + (avoid && avoid[x.id] ? 500 : 0); if (dist[x.to] === undefined || nd < dist[x.to]) { dist[x.to] = nd; prev[x.to] = { from: u, id: x.id, dir: x.dir }; hpush(q, [nd, T.n++, x.to]); } }); };
    if (!done[toNode]) {
      if (T.hold !== null) { relax(T.hold); T.hold = null; }
      while (q.length) {
        var u = hpop(q)[2]; if (done[u]) continue; done[u] = true;
        if (u === toNode) { T.hold = u; break; }
        relax(u);
      }
    }
    if (dist[toNode] === undefined && toNode !== start) return null;
    var path = [], at = toNode;
    while (at !== start) { var p = prev[at]; if (!p) return null; path.unshift([p.id, p.dir]); at = p.from; }
    return [[fromEdge, fromDir]].concat(path);
  }

  // (v4.41, line 1I) a turn of a new junction with no joint along the real road (NET.tban) is not taken; one with a joint counts what the joint
  // adds (NET.tcost, km). The plain shortest way first (the trips as before); only when it takes such a turn, the way by sections and the
  // turns between them (planT: a turn's ban or cost is on a pair of sections, which the node-by-node search cannot see)
  var TB = null, TC = null;
  var tkey = function (a, b) { return a[0] + (a[1] > 0 ? ".t" : ".f") + ">" + b[0] + (b[1] > 0 ? ".f" : ".t"); };
  function tsets() { if (!TB) { TB = {}; (NET.tban || []).forEach(function (k) { TB[k] = 1; }); TC = NET.tcost || {}; } }
  function banned(a, b) { tsets(); return !!(a && b && TB[tkey(a, b)]); }
  function plan(fromEdge, fromDir, toNode, avoid) {
    var p = plan0(fromEdge, fromDir, toNode, avoid); tsets();
    if (!p || (!NET.tban && !NET.tcost)) return p;
    for (var i = 1; i < p.length; i++) { var k = tkey(p[i - 1], p[i]); if (TB[k] || TC[k]) return planT(fromEdge, fromDir, toNode, avoid); }
    return p;
  }
  // (v4.64, 19 Nov) planT's search kept too (the last 6), as plan0's: FIRST[node] = the first state taken off the queue that ends there (the
  // stopping search's answer); hold = the state it stopped at, looked on from first when it goes on
  var PTC = [];
  function planT(fromEdge, fromDir, toNode, avoid) {
    var G = graph(); toNode = canon(toNode);
    var endOf = function (id, dir) { var e = NET.edges[id]; return canon(dir > 0 ? e.to : e.from); };
    var st = function (s) { return [s.slice(0, -1), s.slice(-1) === "+" ? 1 : -1]; };
    var s0 = fromEdge + (fromDir > 0 ? "+" : "-"); if (endOf(fromEdge, fromDir) === toNode) return [[fromEdge, fromDir]];
    var ak = avoid ? Object.keys(avoid).filter(function (k) { return avoid[k]; }).sort().join(",") : "", key = s0 + "|" + ak, T = null;
    for (var c = 0; c < PTC.length; c++) if (PTC[c].key === key && PTC[c].G === G) { T = PTC.splice(c, 1)[0]; break; }
    if (!T) { T = { key: key, G: G, dist: {}, prev: {}, done: {}, first: {}, q: [[0, 0, s0]], n: 1, hold: null, end: false }; T.dist[s0] = 0; }
    PTC.unshift(T); if (PTC.length > 6) PTC.pop();
    var dist = T.dist, prev = T.prev, done = T.done, first = T.first, q = T.q;
    var relax = function (s) { var a = st(s), u = endOf(a[0], a[1]);
      (G[u] || []).forEach(function (x) { if (x.id === fromEdge) return; var k = tkey(a, [x.id, x.dir]); if (TB[k]) return;
        var ns = x.id + (x.dir > 0 ? "+" : "-"), nd = dist[s] + x.L * rw66(x.id) + (avoid && avoid[x.id] ? 500 : 0) + (TC[k] || 0); if (dist[ns] === undefined || nd < dist[ns]) { dist[ns] = nd; prev[ns] = s; hpush(q, [nd, T.n++, ns]); } }); };
    if (first[toNode] === undefined) {
      if (T.hold !== null) { relax(T.hold); T.hold = null; }
      while (q.length) {
        var s = hpop(q)[2]; if (done[s]) continue; done[s] = true;
        var u = endOf(st(s)[0], st(s)[1]);
        if (s !== s0 && first[u] === undefined) first[u] = s;
        if (s !== s0 && u === toNode) { T.hold = s; break; }
        relax(s);
      }
    }
    if (first[toNode] === undefined) return null;
    var path = [], at = first[toNode]; while (at !== s0) { path.unshift(st(at)); at = prev[at]; } return [[fromEdge, fromDir]].concat(path);
  }
  // the route kept from last time: a planned path, else one of the list, else the default
  var R = null;
  // v4.5: an edge that has since been cut (E1 at the Hwy 23 junction) is read as its pieces, in the order the path runs
  var unsplit = function (path) { var out = []; path.forEach(function (x) { var sp = NET.split && NET.split[x[0]];
    if (!sp) out.push(x); else (x[1] > 0 ? sp : sp.slice().reverse()).forEach(function (id) { out.push([id, x[1]]); }); }); return mend(out); };
  // v4.19: E1q was cut again (at Talat Khae, Hwy 206): a path kept from v4.9-4.18 goes E1q -> E1b / G2 with no E1r between; where two
  // sections in a row do not meet, the one section that joins them goes in (nothing found: the path as it was)
  var mend = function (path) { var out = []; path.forEach(function (b, k) { var a = out[out.length - 1];
      if (a) { var ea = NET.edges[a[0]], eb = NET.edges[b[0]];
        if (ea && eb) { var ex = a[1] > 0 ? ea.to : ea.from, en = b[1] > 0 ? eb.from : eb.to;
          if (!same(ex, en)) { var fix = null; Object.keys(NET.edges).forEach(function (id) { var c = NET.edges[id];
              if (same(c.from, ex) && same(c.to, en)) fix = [id, 1]; else if (same(c.to, ex) && same(c.from, en)) fix = [id, -1]; });
            if (fix) out.push(fix); } } }
      out.push(b); }); return out; };
  // (line 6 round 30) a cut that keeps its first piece's id (NET.splitK: D -> D D2 at Kabin Buri): a way kept before it ("sk", the pieces
  // when it was kept: none = the uncut edge) names a piece for itself and the pieces cut off it since, in the order the way runs
  var unkeep = function (pj) { var K = NET.splitK || {}, sk = pj.sk || {}, out = [];
    pj.path.forEach(function (x) { var hit = null;
      Object.keys(K).forEach(function (k) { var now = K[k], was = sk[k] || [k], i = was.indexOf(x[0]); if (hit || i < 0) return;
        var a = now.indexOf(was[i]), b = i + 1 < was.length ? now.indexOf(was[i + 1]) : now.length; if (a >= 0 && b > a) hit = now.slice(a, b); });
      if (!hit) out.push(x); else (x[1] > 0 ? hit : hit.slice().reverse()).forEach(function (id) { out.push([id, x[1]]); }); });
    return out; };
  try { var pj = JSON.parse(get("path", "null")); if (pj && pj.path && pj.path.length) pj.path = unsplit(unkeep(pj));
    if (pj && pj.path && pj.path.length && pj.path.every(function (x) { return NET.edges[x[0]]; })) R = pj; } catch (e) { R = null; }
  if (!R) { var want = get("route", NET.def); NET.routes.forEach(function (r) { if (r.id === want) R = r; }); }
  if (!R) NET.routes.forEach(function (r) { if (r.id === NET.def) R = r; });
  // (P21) a place on the route as a place on its section, and back on the line built now (null: on a ramp, or not on this line)
  var toEdge = function (d) { var S = (window.NET_ROUTE || {}).segs || []; for (var k = 0; k < S.length; k++) { var s = S[k]; if (d >= s.off - 1e-6 && d <= s.end + 1e-6) return { id: s.id, x: s.fwd ? s.lo + (d - s.off) : s.hi - (d - s.off) }; } return null; };
  var fromEdge = function (q) { var S = (window.NET_ROUTE || {}).segs || []; for (var k = 0; k < S.length; k++) { var s = S[k]; if (q && s.id === q.id && q.x >= s.lo - 0.05 && q.x <= s.hi + 0.05) { var x = Math.max(s.lo, Math.min(s.hi, q.x)); return s.fwd ? s.off + (x - s.lo) : s.off + (s.hi - x); } } return null; };
  // (v4.28, the map) a point of a road picked on the map: a place to deliver to of its own on its section (id "mp", kind X), both ways in at
  // the point, on the road ("C"); one at a time (null: none)
  function setMapPt(mp) {
    Object.keys(NET.edges).forEach(function (id) { var e = NET.edges[id]; if (e.dests && e.dests.some(function (x) { return x.id === "mp"; })) e.dests = e.dests.filter(function (x) { return x.id !== "mp"; }); });
    Object.keys(JD).forEach(function (k) { delete JD[k]; });
    if (!mp || !NET.edges[mp.e] || !isFinite(+mp.d)) return null;
    // (line 6 round 30) a point kept before a cut that keeps the piece's id (D at Kabin Buri): past the piece's end it is on the next one
    Object.keys(NET.splitK || {}).forEach(function (k) { var P = NET.splitK[k], i = P.indexOf(mp.e);
      while (i >= 0 && i < P.length - 1 && +mp.d > NET.edges[P[i]].L + 1e-6) { mp = Object.assign({}, mp, { e: P[i + 1], d: +mp.d - NET.edges[P[i]].L }); i++; } });
    var e = NET.edges[mp.e], d = Math.max(0, Math.min(e.L, +mp.d)), ll = llAt(mp.e, d), n = String(mp.n || "จุดบนแผนที่");
    var o = { id: "mp", n: n, s: n, sy: String(mp.sy || n), k: "X", al: "จุดที่เลือก แผนที่", town: String(mp.town || ""), prov: String(mp.prov || ""), br: 0, ds: 0, lat: ll[0], lon: ll[1],
      F: { d: d, side: "C", off: 0, u: 0 }, B: { d: d, side: "C", off: 0, u: 0 } };
    (e.dests = e.dests || []).push(o); return o;
  }
  window.RT_NET = { setMapPt: setMapPt, current: function () { return CUR; }, toEdge: toEdge, fromEdge: fromEdge, build: build, where: where, padOf: padOf, padDd: padDd, whereJoints: whereJoints, plan: plan, banned: banned, graph: graph, decode: dec, pumps: pumpsOf, unsplit: unsplit, same: same, jointsLen: jointsLen, joinAt: joinAt, jointDests: jointDests, onTo: onTo };
  try { var mp0 = JSON.parse(get("mapPt", "null")); if (mp0) setMapPt(mp0); } catch (e) { /* none */ } // (v4.28) the point picked on the map, before the route is built
  build(R, get("dir", "S") === "N" ? "N" : "S"); // (P21) the leg the app opens on
})();
(function () {
  "use strict";
  // =====================================================================
  // core: route geometry, vehicle, grades, alerts, fuel, accidents
  // =====================================================================
  const APP_VERSION = "4.78.0";
  const PREVIEW = !!window.RT_PREVIEW; // web preview inside claude.ai: no GPS, no install
  const $ = id => document.getElementById(id);

  // ---------- storage ----------
  const store = {
    get(k, def) { try { const v = localStorage.getItem("rt304_" + k); return v === null ? def : v; } catch (e) { return def; } },
    set(k, v) { try { localStorage.setItem("rt304_" + k, v); } catch (e) { /* storage unavailable */ } }
  };
  const readJSON = (k, def) => { try { const v = JSON.parse(store.get(k, "null")); return v && typeof v === "object" ? v : def; } catch (e) { return def; } };

  // ---------- route geometry ----------
  let EV, NE; // elevation every 100 m, southbound (v4.4: initRoute sets every value that comes from the route)
  // the corridor (v3.0): 304 Pak Thong Chai → Kabin Buri (d 0–107.2) and, when the build includes it, route D after it (304 to the
  // Khao Hin Son interchange, then 331 to near Laem Chabang). Waypoints a trip can end at, the road and the km posts of each section,
  // and town zones come from data.js CORRIDOR (build2.py, tools/route_ext.py)
  let COR;
  let L;
  const KX = ROUTE_HI.kx || 111320 * Math.cos(14.35 * Math.PI / 180), KY = 110574; // metres per degree (v4: from the network data)
  const elevAtD = d => { const x = Math.max(0, Math.min(NE - 1, d * 10)), i = Math.floor(x), f = x - i; return i >= NE - 1 ? EV[NE - 1] : EV[i] * (1 - f) + EV[i + 1] * f; };
  // detailed centreline (southbound carriageway, OSM): [d km, x m, y m] relative to HI.o
  let HI;
  // every 20 m, lightly smoothed, with elevation
  const STEP = 0.02; let NC;
  let CX, CY, CZ;
  const ptD = d => { const u = Math.max(0, Math.min(NC - 1, d / STEP)), i = Math.min(NC - 2, Math.floor(u)), f = u - i; return [CX[i] + (CX[i + 1] - CX[i]) * f, CY[i] + (CY[i + 1] - CY[i]) * f, CZ[i] + (CZ[i + 1] - CZ[i]) * f]; };
  // GPS matching segments
  let SEG = [], UZ = [];
  const nearSeg = (s, px, py) => { const f = Math.max(0, Math.min(1, ((px - s.ax) * s.dx + (py - s.ay) * s.dy) / s.l2));
    return { dist: Math.hypot(px - (s.ax + f * s.dx), py - (s.ay + f * s.dy)), d: s.d0 + f * (s.d1 - s.d0), brg: s.brg }; };
  const adiff = (a, b) => { const x = ((a - b) % 360 + 360) % 360; return x > 180 ? 360 - x : x; };
  // hint (v4.9, GPS fixes): { d: the route km where the truck was a moment ago, moved: metres since then, hdg: its heading (null when not
  // known), dir, acc }. Where the route comes back along itself (UZ: the U-turn onto 224 at Korat, the way out and the way back 15-25 m
  // apart on Hwy 2's two carriageways), the fix goes to the part of the route the truck is on: one with a stretch going its way near the
  // fix (within 60°, as the direction vote); else (no heading, or two such parts) not more than 100 m behind where it was (GPS ±20 m
  // moves the matched place back and forth along the road), and nearest where it would be now (it was there and moved on along the
  // route). With GPS ±10-20 m the nearest line is often the other leg, 1-2 km further or back along the route. The parts: the stretch
  // before each loop, its way out, its way back, the stretch after; a part is in the running within 30 m of the nearest line, the one the
  // truck was on up to the GPS error (60 m, 2.5 × the accuracy) — where the loop ends 65 m from where it starts (onto 224 by the bend) a
  // fix ±20 m off is often nearer the other end
  // v4.11 (line 6 round 7, L6-81, with L6-82 in drive.js onFix): a jump to another part of the loop (more than 0.15 km away along the
  // route) only when that part wins 3 fixes in a row, or 2 when the truck's own part is far from the fix (max(60, 2.5 × accuracy) m) —
  // the way out and the way back are 13-25 m apart but 0.3-2.2 km apart along the route; one stray fix used to move the position there,
  // and the confirmation then kept it there (wrong leg up to 92 s in 8 of 900 runs; with both: none over 15 s)
  let UJ = null;
  function project(lat, lon, hint) {
    if (!hint) return projectU(lat, lon, hint);
    const r = projectU(lat, lon, hint);
    if (!r || r.part === undefined || !UZ.length || typeof hint.d !== "number" || !hint.recent || !hint.on) { UJ = null; return r; }
    const px = lon * KX - HI.o[0], py = lat * KY - HI.o[1], hd = hint.d, cuts = [0]; UZ.forEach(z => cuts.push(z.iA, z.iM, z.iB)); cuts.push(SEG.length);
    let o = null;
    for (let k = 0; k + 1 < cuts.length; k++) {
      if (cuts[k + 1] <= cuts[k] || !(hd >= SEG[cuts[k]].d0 - 1e-6 && hd <= SEG[cuts[k + 1] - 1].d1 + 1e-6)) continue;
      for (let i = cuts[k]; i < cuts[k + 1]; i++) { const q = nearSeg(SEG[i], px, py); if (!o || q.dist < o.dist) o = Object.assign(q, { part: k }); }
      break;
    }
    if (!o || r.part === o.part || Math.abs(r.d - o.d) <= 0.15) { UJ = null; return r; }
    UJ = UJ && UJ.part === r.part ? { part: r.part, n: UJ.n + 1 } : { part: r.part, n: 1 };
    if (UJ.n >= 3 || (UJ.n >= 2 && o.dist > Math.max(60, 2.5 * (hint.acc || 0)))) return r;
    return o;
  }
  function projectU(lat, lon, hint) {
    const px = lon * KX - HI.o[0], py = lat * KY - HI.o[1]; let best = null;
    // (v4.16, line 6 round 11, L6-109) the direction's pick only within 1 km of a loop: elsewhere the nearest point of the line, as before
    // v4.14 (since L6-102 the N legs of the Nong Khai routes have a loop, and a phone with no heading lagged 51-66 m for 4-5 s after the
    // 82° turn at the Udon north ring light, 3 of 3 runs)
    const hdz = hint && typeof hint.d === "number" && isFinite(hint.d) ? hint.d : null, nearU = hdz === null || UZ.some(z => hdz >= z.a - 1.0 && hdz <= z.b + 1.0);
    if (!hint || !UZ.length || !nearU) { for (const s of SEG) { const q = nearSeg(s, px, py); if (!best || q.dist < best.dist) best = q; } return best; }
    const hd = typeof hint.d === "number" && isFinite(hint.d) ? hint.d : null, hg = typeof hint.hdg === "number" && isFinite(hint.hdg) ? hint.hdg : null;
    const sg = hint.dir === "N" ? -1 : 1, fits = s => adiff(hg, sg < 0 ? (s.brg + 180) % 360 : s.brg) < 60;
    const cuts = [0]; UZ.forEach(z => cuts.push(z.iA, z.iM, z.iB)); cuts.push(SEG.length);
    const near = []; let own = -1;
    for (let k = 0; k + 1 < cuts.length; k++) {
      if (cuts[k + 1] <= cuts[k]) continue;
      let b = null, bh = null;
      for (let i = cuts[k]; i < cuts[k + 1]; i++) {
        const q = nearSeg(SEG[i], px, py); if (!b || q.dist < b.dist) b = q;
        if (hg !== null && fits(SEG[i]) && (!bh || q.dist < bh.dist)) bh = q;
      }
      if (!best || b.dist < best.dist) best = b;
      near.push({ k, any: Object.assign(b, { part: k }), way: bh && Object.assign(bh, { part: k }) });
      if (hd !== null && own < 0 && hd >= SEG[cuts[k]].d0 - 1e-6 && hd <= SEG[cuts[k + 1] - 1].d1 + 1e-6) own = k;
    }
    if (!best) return best;
    const lim = Math.max(60, 2.5 * (hint.acc || 0)), keep = c => !!c && (c.dist <= best.dist + 30 || (c.part === own && c.dist <= lim));
    // the parts with a stretch going the truck's way near the fix; with no heading (or none going its way), each part's nearest point
    let cand = hg === null ? [] : near.map(n => n.way).filter(keep);
    if (cand.length === 1) return cand[0];
    if (!cand.length) cand = near.map(n => n.any).filter(keep);
    if (cand.length < 2) return cand[0] || best;
    if (hd !== null) {
      // (without a heading, past the turn the way out and the way back are as near where the truck was: the one it is on goes on)
      const ahead = cand.filter(c => sg * (c.d - hd) >= -0.1), pred = hd + sg * (hint.moved || 0) / 1000;
      return (ahead.length ? ahead : cand).reduce((a, c) => Math.abs(c.d - pred) < Math.abs(a.d - pred) ? c : a);
    }
    return cand.reduce((a, c) => c.dist < a.dist ? c : a);
  }
  function posAt(d) { // [lat, lon, bearing of the road southbound]
    const p = ptD(d), q = ptD(Math.min(L, d + 0.03)), r = ptD(Math.max(0, d - 0.03));
    return [(p[1] + HI.o[1]) / KY, (p[0] + HI.o[0]) / KX, (Math.atan2(q[0] - r[0], q[1] - r[1]) * 180 / Math.PI + 360) % 360];
  }

  // ---------- places the team checked by hand (v4: data/net/d_places.json, placed on the route by net.js) ----------
  // udom: the long Udom Sap grade; putorn: the Pu Thon descent going to Kabin Buri, hot = where the truck crashes are (km ~211.5–207.4,
  // official km; the Department's records 2019–2026 agree); ramps: the escape ramps at km 211 and ~210, left side going down; the tunnel.
  // A route without the 304 line has none of them
  let ZONES, TUNNEL, RAMPS;

  // ---------- state ----------
  const SUP = { tiers: { steepFull: [5, 10], steepEmpty: [10, 20], midFull: [10, 20], midEmpty: [20, 30] } };
  const CFG = Object.assign({ tank: {}, bars: null, rate: {}, vMax: null, tiers: null }, readJSON("cfg2", {}));
  CFG.tiers = Object.assign({}, SUP.tiers, CFG.tiers || {}); CFG.tank = CFG.tank || {}; CFG.rate = CFG.rate || {};
  const saveCfg = () => store.set("cfg2", JSON.stringify(CFG));
  const S = {
    dir: store.get("dir", "S") === "N" ? "N" : "S", pos: 0, tab: "drive",
    view: "2d", load: store.get("load", "full"), cargo: store.get("cargo", "liquid"), trailer: store.get("trailer", "0"),
    vt: ["truck", "car", "moto"].includes(store.get("vt", "truck")) ? store.get("vt", "truck") : "truck", // (v4.74) a truck, a car or a motorcycle
    vid: store.get("vid", ""), cls: store.get("cls", "10w"), fuel: store.get("fuelType", ""), brand: store.get("brand", ""), // brand kept when the model is not known (v3.1, L6-30)
    incFilter: "all", incAll: false, stFilter: "all",
    vh: store.get("vh", ""), // (v4.24) the truck's height set by the driver (m, as text; "" = the app's for the class and load)
    vhJob: store.get("vhJob", "") // (line 6 round 20, L6-176; line 2 round 5 L2-35) what a dry load is in: "" a box or a stake body, "box" a container, "hc" a high cube
  };

  // ---------- travel coordinates (t = km travelled from the start in the chosen direction) ----------
  const sd = t => S.dir === "S" ? t : L - t;
  const td = d => S.dir === "S" ? d : L - d;
  // (v4.13, P32) a level crossing's place this way: on a divided road the other carriageway crosses up to 56 m from the first
  const railD = x => S.dir === "N" && x.dN != null ? x.dN : x.d;
  const clampD = d => Math.max(0, Math.min(L, d));
  const gradeWin = t => { const a = Math.max(0, t - 0.25), b = Math.min(L, t + 0.25); return (elevAtD(sd(b)) - elevAtD(sd(a))) / ((b - a) * 1000) * 100; };
  const roadAt = d => (COR.roads.find(r => d >= r.d0 - 1e-6 && d <= r.d1 + 1e-6) || COR.roads[COR.roads.length - 1]).ref;
  // (v4.58, user 12 Nov 2026 08:46 "มุมซ้ายบนที่บอกชื่อถนน และกม. อยากเพิ่มชื่ออำเภอเข้าไป") the district at d (OpenStreetMap's outlines), "" where none
  const ampAt = d => { const a = (COR.amp || []).find(r => d >= r.d0 - 1e-6 && d <= r.d1 + 1e-6); return a ? a.n : ""; };
  // (v4.11) a town road has a name, not a number (K5: ถนนหลักเมือง through Surin): "ถ.หลักเมือง"; a highway "ทล.304"
  const isHwy = ref => /^\d+$/.test(String(ref || ""));
  // (v4.66) a rural road (ทางหลวงชนบท) by the number on its signs, "นม.3036": not a town street ("ถ.นม.3036"); said "ทางหลวงชนบท 3036"
  const isRural = ref => /^[ก-ฮ]{2}\.\d{4}$/.test(String(ref || ""));
  const isNum = ref => isHwy(ref) || isRural(ref);
  const rdName = (ref, sp) => isHwy(ref) ? "ทล." + (sp ? " " : "") + ref : isRural(ref) ? ref : "ถ." + ref;
  const rdLong = ref => isHwy(ref) ? "ทางหลวง " + ref : isRural(ref) ? "ทางหลวงชนบท " + ref : "ถนน" + ref;
  const kmOfD = d => { const k = COR.km.find(x => d >= x.d0 - 1e-6 && d <= x.d1 + 1e-6); return k && typeof k.k0 === "number" ? k.k0 + (k.k1 - k.k0) * (d - k.d0) / ((k.d1 - k.d0) || 1) : null; };
  const kmApproxAt = d => { const k = COR.km.find(x => d >= x.d0 - 1e-6 && d <= x.d1 + 1e-6); return !!(k && k.approx); };
  const kmAt = t => kmOfD(sd(t));
  // the km post for a warning's title: where a stretch padded to 0.4 km reaches into a joint between roads (no km posts there, v4.6), the
  // nearest km post within 100 m
  const kmNear = d => { const k = kmOfD(d); if (k !== null) return k; let best = null;
    COR.km.forEach(x => [x.d0, x.d1].forEach(e => { if (Math.abs(e - d) <= 0.1 && (!best || Math.abs(e - d) < Math.abs(best - d))) best = e; }));
    return best === null ? null : kmOfD(best); };
  // (line 6 round 19, L6-166) a value that rounds to nothing is "0", not "-0" (ที่ไปส่ง: Lotus's Yasothon at the start of the 292 bypass
  // read "กม. -0": its km post a few metres before 292's 0)
  const fmt = (v, n = 1) => (Math.abs(v) < 0.5 / 10 ** n ? 0 : v).toLocaleString("th-TH", { minimumFractionDigits: n, maximumFractionDigits: n });
  const fmt0 = v => { const r = Math.round(v); return (r === 0 ? 0 : r).toLocaleString("th-TH"); };
  const r10 = v => Math.max(0, Math.round(v / 10) * 10);
  const distText = km => km < 0.95 ? fmt0(Math.max(1, Math.round(km * 10)) * 100) + " ม." : fmt(km, km < 10 ? 1 : 0) + " กม.";
  const kmLabel = t => { const k = kmAt(t); return k === null ? rdName(roadAt(sd(t)), true) : "กม. " + (kmApproxAt(sd(t)) ? "~" : "") + fmt(k, 0); };
  // where this trip ends: a waypoint ahead that the driver picks on the trip card (kept per direction); default: Kabin Buri going south
  // (as before v3.0), Pak Thong Chai going north
  let DESTS;
  const destOptions = () => S.dir === "S" ? DESTS.filter(w => w.d > 0.5) : DESTS.filter(w => w.d < L - 0.5);
  // places to deliver to (v4.1, user 17 Oct 2026 20:29; line 6 L6-45–48): a store, factory, estate or depot by the route, kept per
  // direction; it ends the trip at its way in (where the real road to it leaves the highway). Passed by: the towns take over again
  let POIS;
  const poiKey = () => S.dir === "S" ? "destPS" : "destPN";
  // (v4.12, line 6 round 8, L6-90) a place at the very end of the line (the PTG Surin depot: rounding puts it 5 m past the end) is ahead
  const poiAhead = (p, slack = 0.5) => !!(p && p[S.dir] && td(p[S.dir].d) >= S.pos - slack && td(p[S.dir].d) <= L + 0.02);
  const destPoi = () => { const id = store.get(poiKey(), ""); if (!id) return null; const p = POIS.find(x => x.id === id); return poiAhead(p) ? p : null; };
  const setDestPoi = id => store.set(poiKey(), id || "");
  const destD = () => { // a destination already passed gives way to the next one ahead
    const pp = destPoi(); if (pp) return pp[S.dir].d;
    const opts = destOptions(), ahead = opts.filter(w => td(w.d) >= S.pos - 0.5), pool = ahead.length ? ahead : opts.slice(S.dir === "S" ? -1 : 0, S.dir === "S" ? undefined : 1);
    const v = parseFloat(store.get(S.dir === "S" ? "destS" : "destN", "")), hit = pool.find(w => Math.abs(w.d - v) < 0.01);
    // a new route (v4) goes to its far end unless the driver picks a nearer place; the 304 line keeps Kabin Buri going south
    const far = COR.route && COR.route.dest === "end" ? (S.dir === "S" ? pool[pool.length - 1] : pool[0]) : pool[0];
    return hit ? hit.d : far.d;
  };
  const setDest = d => { store.set(S.dir === "S" ? "destS" : "destN", String(d)); setDestPoi(""); };
  const endT = () => Math.max(0, Math.min(L, td(destD())));
  const endName = () => { const pp = destPoi(); if (pp) return pp.s; const d = destD(), w = COR.wps.find(x => Math.abs(x.d - d) < 0.01); return w ? w.n : "ปลายทาง"; };
  const endSay = () => { const pp = destPoi(); return pp ? pp.sy : endName(); };
  const goText = () => { const n = endName(); return "ไป" + (/^[A-Za-z0-9]/.test(n) ? " " : "") + n; }; // "ไป Lotus's ปากช่อง", "ไปกบินทร์บุรี"
  const startName = () => S.dir === "S" ? COR.wps[0].n : DESTS[DESTS.length - 1].n;

  // ---------- vehicles ----------
  const CLS = {
    "6w": { name: "6 ล้อ", L2: 25, mass: [6000, 15000], tank: 100, gas: 80, kmpl: { diesel: [6.5, 5.0], ngv: [4.3, 3.3], lpg: [3.9, 3.0] } },
    "10w": { name: "10 ล้อ", L2: 36, mass: [10000, 25000], tank: 200, gas: 120, kmpl: { diesel: [4.5, 3.3], ngv: [3.0, 2.2], lpg: [2.7, 2.0] } },
    tractor: { name: "หัวลาก", L2: 123, mass: [15000, 50500], tank: 400, gas: 200, kmpl: { diesel: [4.3, 3.1], ngv: [2.9, 2.1], lpg: [2.6, 1.9] } }
  };
  const DB = (typeof VEH_DB !== "undefined" ? VEH_DB : []).filter(v => v && v.brand && v.model);
  DB.forEach((v, i) => {
    v.id = v.id !== undefined ? String(v.id) : String(i);
    v.family = v.family || v.model;
    v.cls = v.cls || (/tractor|หัวลาก/i.test((v.config || "") + v.family) ? "tractor" : /4x2 truck|6 ล้อ/.test((v.config || "") + v.family) ? "6w" : "10w");
  });
  // v2.8: sub-models with the same tank are one choice (user, 17 Oct). A truck saved under one of them moves to the family, and a tank
  // size the driver typed for it moves along
  const mergedTo = DB.find(v => (v.old || []).includes(S.vid));
  if (mergedTo) {
    Object.keys(CFG.tank).forEach(k => { const i = k.lastIndexOf(":"), f = k.slice(i + 1); if (k.slice(0, i) === S.vid && CFG.tank[mergedTo.id + ":" + f] === undefined) CFG.tank[mergedTo.id + ":" + f] = CFG.tank[k]; });
    S.vid = mergedTo.id; store.set("vid", S.vid); saveCfg();
  }
  if (!DB.find(v => v.id === S.vid) && S.vid !== "custom") S.vid = (DB.find(v => /isuzu/i.test(v.brand) && v.tank_l) || DB[0] || { id: "custom" }).id;
  const curVeh = () => DB.find(v => v.id === S.vid) || null;
  const vCls = () => { const v = curVeh(); return v ? v.cls : (CLS[S.cls] ? S.cls : "10w"); };
  if (!["diesel", "ngv", "lpg"].includes(S.fuel)) S.fuel = (curVeh() && curVeh().fuel) || "diesel";
  // (v4.17, line 8 round 2, L8-13 · user 22 Oct 2026 09:49 "9.ข") "ครึ่งคัน" is for the fuel only: the speed plan, the bends, the brakes
  // and the gear plate take half a load as loaded. Kept as load "full" + half "1": an older version opened again reads a loaded truck
  // (it took anything but "full" as empty — the empty speeds down a hill)
  // (v4.74, user 29 Nov 2026 13:44 "รถบรรทุก ให้เลือกได้ รถเปล่าและรถหนัก") two loads: half a load is a loaded truck, as its plan was
  S.load = S.load === "empty" ? "empty" : "full";
  const full = () => S.load !== "empty";
  const half = () => S.load === "half";
  const liquid = () => S.cargo === "liquid";
  // (v4.74, user 29 Nov 2026 13:44 "เปลี่ยนเป็นเลือกรถบรรทุก รถยนต์ และจักรยานยนต์พอ") a car or a motorcycle: the law's top speed (กฎกระทรวงกำหนด
  // อัตราความเร็ว พ.ศ. 2564: a car 90, 80 in a town zone; a motorcycle 80 — answer "ตามกฎหมาย"), its bends at its own speed, and none of the
  // truck's own warnings (grade crawls and the gear plate, truck bans and time zones, weigh stations, heights); the truck is as it was
  const vtTruck = () => S.vt === "truck";
  const VT_NAME = { truck: "รถบรรทุก", car: "รถยนต์", moto: "จักรยานยนต์" };
  const drawbar = () => vCls() === "10w" && S.trailer === "1";
  // (v4.24, user 24 Oct 2026 07:20 "เช็คเรื่องระดับความสูงทางรอดใต้สะพานให้ด้วย บางที่ผ่านได้แค่รถเล็ก") the truck's height from the road
  // with its load (m): what the driver set, else the app's for the class and the load (line 2 round 5, L2-34: the high end of each range,
  // rounded up — the safe side; a tank 6 ล้อ 3.2 · 10 ล้อ 3.5 · a tractor's cab roof 3.66-3.79 m so 4.0 whatever it pulls; a box or a load
  // piled up 3.8 · 4.0; not lower when empty, L2-37: the springs lift an empty truck). A container or a high cube (4.1-4.6) is the driver's
  // figure to set. VH_MARGIN: the room it must have under the limit (L2-36: resurfacing, springs, the dip under a bridge, rounding)
  const VH_DEF = { "6w": { liquid: 3.2, dry: 3.8 }, "10w": { liquid: 3.5, dry: 4.0 }, tractor: { liquid: 4.0, dry: 4.0 } }, VH_MARGIN = 0.15;
  // (line 6 round 20, L6-176; line 2 round 5 L2-34/L2-35) a container on a 10 ล้อ (or its drawbar trailer) or a tractor's trailer: one tap
  // for the driver who knows the box is a high cube but not its height in metres (a container on a 6 ล้อ: not offered, L2-34)
  const VH_JOB = { "10w": { box: 4.1, hc: 4.4 }, tractor: { box: 4.3, hc: 4.6 } };
  const vhJob = () => S.cargo === "dry" && VH_JOB[vCls()] && VH_JOB[vCls()][S.vhJob] ? S.vhJob : "";
  const vehHSet = () => { const v = parseFloat(S.vh); return v >= 1.5 && v <= 6 ? Math.round(v * 100) / 100 : null; };
  const vehHDef = () => vhJob() ? VH_JOB[vCls()][vhJob()] : (VH_DEF[vCls()] || VH_DEF["10w"])[S.cargo === "dry" ? "dry" : "liquid"];
  const vehH = () => vehHSet() || vehHDef();
  // (v4.24, user 24 Oct 2026 07:20 "บางที่ผ่านได้แค่รถเล็ก") a place across a divided road: a U-turn under the road (the Department's U-turn
  // and tunnel layers, OpenStreetMap; tools/net_build.py clear_for "ut") from 300 m before its way in to 4 km past it, lower than the truck
  // or of no known height (line 2 round 5 L2-38: under 2.85 m no truck goes) — the U-turn a car would take there is not the truck's
  // (line 6 round 20: from ui.js, for the trip note, tripNotes)
  function utPast(i) { const t0 = td(i.d), vh = vehH();
    return ((((COR.clear || {})[S.dir]) || []).filter(x => x.k === "ut" && (x.h == null || x.h < vh + VH_MARGIN)).map(x => ({ x, t: Math.min(td(x.d0), td(x.d1)) }))
      .filter(o => o.t >= t0 - 0.3 && o.t <= t0 + 4).sort((a, b) => a.t - b.t)[0]) || null; }
  // (line 6 round 20, L6-173) a height as people say it: "4.5 ม." not "4.50 ม."; "4.35" keeps its second figure
  const fmtH = v => fmt(v, Math.round(v * 100) % 10 ? 2 : 1);
  const vehType = () => vCls() === "tractor" ? "semi" : drawbar() ? "drawbar" : "rigid";
  const TYPES = { rigid: 36, drawbar: 79, semi: 123 }; // sum of squared wheelbases (m²) for low-speed off-tracking
  // legal ceiling (กฎกระทรวงกำหนดอัตราความเร็ว พ.ศ. 2564, ราชกิจจาฯ 23 พ.ย. 2564 · line 4 + independent check, round 1): a truck over 2,200 kg
  // 60 in municipal or declared community zones (ข้อ 4), 80 elsewhere (ข้อ 5), 90 outside those zones on roads with 2+ lanes each way and a median
  // (ข้อ 6(1)); a vehicle towing another 45 / 55 / 65 (ข้อ 4, 5, 6(2)). legalMax is the ข้อ 6 ceiling; the town zones (TOWN_ZONES, ข้อ 4) and
  // the roads that are not 2+ lanes each way with a median (RCAPS from the DOH lane rows, ข้อ 5 · L4-09, v4.17; the ramps, v4.18 L4-25) lower
  // it in zoneAt; no lane data (D 304/331) keeps ข้อ 6. The police-declared community zones are not in the app yet (line 4, round 2). Counting a tractor with a semi-trailer as "towing" (s.4(26)) is a reading of the
  // law, the lower and safer one. 80 for a rigid truck and 60 for liquids are the app's own advice, not law; a speed set in the settings cannot go
  // above the legal ceiling.
  const legalMax = () => S.vt === "car" ? 90 : S.vt === "moto" ? 80 : vehType() === "rigid" ? 90 : 65;
  const vMax = () => vtTruck() ? Math.min(legalMax(), CFG.vMax || (liquid() ? 60 : 80)) : legalMax();
  // (v4.58, user 12 Nov 2026 08:46 "จำความเร็วสูงสุดที่ 60 และเตือนเมื่อ -+เกิน 3 กิโลเมตร ต่อชม. เริ่มเตือนเมื่อความเร็วขึ้นไปเเตะ 60 แล้ว")
  // the top speed the driver set (ตั้งค่าเพิ่มเติม): reaching it, one beep and the speed box yellow; over it by more than 3, red and "ช้าลง";
  // the beep again only after dropping 3 under it. None when it is not set (the legal default)
  const CAP_TOL = 3;
  const capV = () => !vtTruck() ? vMax() : CFG.vMax ? vMax() : null; // (v4.74) a car's 90 and a motorcycle's 80 as the truck's own top speed
  // town municipalities: 60 for a truck, 45 towing (ข้อ 4). Pak Thong Chai is เทศบาลเมืองเมืองปัก (line 4 round 2: municipal list;
  // OSM relation 21436696); 304 leaves its OSM boundary at d 2.34, rounded up to 2.5. Other towns on this road are tambon
  // municipalities, which ข้อ 4 does not cover, and no declared community zone was found (line 4, round 2)
  let TOWN_ZONES; // v4: every zone is data (the Pak Thong Chai one moved to data/net/d_places.json)
  // (v4.17, line 4 round 12 L4-09; user 22 Oct 2026 10:37 answers 12 "ข" and 13 "ก") ข้อ 6's 90 / 65 is only for a road with two lanes or more
  // each way and a median (the Department's lane layer: 4 lanes or more both ways and a median); elsewhere outside a municipality ข้อ 5:
  // 80, towing 55 — a 4-lane road the layer gives no median counts as ข้อ 5 until checked (13 "ก"). Stretches of 300 m or more, short breaks
  // (under 300 m) joined; a road with no lane data keeps the old ceiling. The sign only: no "ช้าลง" for being over this ceiling alone (12 "ข")
  let RCAPS = [];
  // (v4.18, line 4 round 14 L4-25) a ramp — a joint's stretch where OSRM's road has no name (COR.lanesV, L6-119: one lane, one way) — is
  // not "two lanes each way with a median": ข้อ 5, towing 55, at any length; a joint along a named road takes that road's lanes (Chok Chai's
  // Hwy 24 straight through stays ข้อ 6). The 300 m rule is for the Department's rows only
  // (v4.20, line 4 round 15 L4-30) and only for a row of 4 lanes or more that the layer gives no median (a short gap in a median, data to
  // check: 13 "ก"): fewer than 4 lanes both ways is never "two lanes each way" — ข้อ 5 at any length, like a ramp (a one-lane-each-way
  // bridge on a divided road was dropped under 300 m and a tractor saw 65). (L4-29) A joint's frontage road (lanesV [.., 1] in the 8th
  // field, tools/net_joints.py PAR) is ข้อ 7 "ทางขนาน ไม่ว่าอยู่ในเขตใด": ข้อ 4's 60, towing 45 — the sign only, as the others (12 "ข")
  // (v4.23 draft, line 4 round 18 L4-37) a gap of 300 m or more in the Department's rows where OpenStreetMap draws the road one way for both
  // directions (COR.und, tools/net_build.py und_for: Hwy 226 km 303.5-309.6 and 312.2-313.0) is not known to have a median: ข้อ 5 like a
  // 4-lane row with no median (13 "ก") — the 300 m rule, joined with the rows of ข้อ 5 beside it; the rest of a gap keeps ข้อ 6 as before
  function buildRoadCaps() {
    const V = COR.lanesV || COR.lanes || [];
    const P = V.filter(x => x[6] || !(x[2] >= 4 && x[3])).map(x => [x[0], x[1], x[6] ? 1 : 0, x[6] || x[2] < 4 ? 1 : 0])
      .concat((COR.und || []).map(z => [z.d0, z.d1, 0, 0])).sort((a, b) => a[0] - b[0]), M = [];
    P.forEach(x => { const l = M[M.length - 1]; if (l && x[0] - l[1] < 0.3) { l[1] = Math.max(l[1], x[1]); l[2] = l[2] || x[2]; l[3] = l[3] || x[3]; } else M.push(x.slice()); });
    RCAPS = M.filter(x => x[1] - x[0] >= 0.3 || x[3]).map(x => ({ d0: x[0], d1: x[1], rigid: 80, tow: 55, cap: 1, ramp: !!x[2] }));
    V.filter(x => x[7]).forEach(x => RCAPS.push({ d0: x[0], d1: x[1], rigid: 60, tow: 45, cap: 1, par: true }));
  }

  // ---------- braking and slowing down (v4.3, line 3 round 4; user 17 Oct 23:49: "คำนวนเรื่องระยะเบรคกับระยะลดความเร็วหน่อยและเอามาใช้
  // ประกอบกับการเตือน บางสัญญาณเตือนไกลมาก 5-6 โล อยากลดลงกว่านี้") ----------
  // From the moment a warning shows to the moment the driver starts slowing: the next GPS fix 1 s + the chime 0.6–0.7 s + the sentence 4 s
  // + perception–reaction 2.5 s (Department of Highways sign manual 2018 p.1-11; AASHTO/MUTCD) = 8.1–8.2 s; air brakes take 0.5 s more
  // (CDL 5.4.4). Slowing gently on the exhaust brake, a gear lower and a light touch of the brakes: 0.5 m/s² loaded, 0.7 empty, 0.4/0.6 for
  // a combination (line 3's proposal from CDL 5.4.6 and the Department's table 1-1, medium confidence); a normal stop on the foot brake
  // 1.5 m/s², 1.2 for a combination (line 3's opinion). A distance is rounded up to 50 m, at least 200 m (Department of Rural Roads: a
  // hazard sign at least 200 m before). The yellow "อีก X" before a warning: at most 20 s ahead (it was 5 km)
  const BRK = { gps: 1, say: 4, prt: 2.5, lag: 0.5, chime: { warn: 0.57, danger: 0.69 }, soft: { rigid: [0.5, 0.7], combo: [0.4, 0.6] }, norm: { rigid: 1.5, combo: 1.2 },
    climb: 11.2, min: 0.2, pre: 20, descent: 2.5 };
  const isCombo = () => vehType() !== "rigid";
  const aSoft = () => BRK.soft[isCombo() ? "combo" : "rigid"][full() ? 0 : 1];
  const aNorm = () => BRK.norm[isCombo() ? "combo" : "rigid"];
  const tPre = lvl => BRK.gps + BRK.chime[lvl === "danger" ? "danger" : "warn"] + BRK.say + BRK.prt;
  const slowM = (v0, v1, a) => Math.max(0, ((v0 / 3.6) ** 2 - (Math.max(0, v1) / 3.6) ** 2) / (2 * a)); // metres from v0 to v1 km/h
  const up50 = m => Math.max(BRK.min, Math.ceil(m / 50 - 1e-9) * 50 / 1000); // km
  // v4.8 (line 3 round 6, P11): on a downgrade the same gentle slowing (exhaust brake, a gear lower, a light touch of the brakes) loses
  // 9.81 × grade (0.21 m/s² at 3 % instead of 0.5): a warning that asks the driver to slow down takes the mean grade over the slowing part
  // before the place (its length worked out on the flat, as line 3 did) and slows at max(0.1, a − 9.81 × downgrade). 5 crash warnings on
  // 2–3.6 % downgrades were 350–500 m, so a truck slowing gently came in 7–13 km/h slower, not 20 (Hwy 304 km 219.5, 229.6 and 239.6 Makrut
  // Wan towards Korat, Hwy 2 km 53.5 towards Korat, Hwy 304 km 191.9 towards Kabin Buri for a tractor): now about 450–1,000 m
  const meanGrade = (a, b) => { const i0 = Math.max(0, Math.round(a / 0.025)), i1 = Math.min(Math.floor(L / 0.025 + 1e-9), Math.round(b / 0.025));
    let s = 0, n = 0; for (let i = i0; i <= i1; i++) { s += gradeWin(i * 0.025); n++; } return n ? s / n : 0; };
  // (not for a place in a crawl or its step-down: the sign there is the crawl already, and the lead is the 200 m least — line 3 left them out)
  const inCrawl = t => { const p = planAt(t); return p.kind === "tier" || !!p.ramp; };
  const aDown = (a, t, m) => t === undefined || inCrawl(t) || inCrawl(t - 0.2) ? a : Math.max(0.1, a - 9.81 * Math.max(0, -meanGrade(t - m / 1000, t)) / 100);
  const LEAD = {
    hs: (v, t) => up50(v / 3.6 * tPre("danger") + slowM(v, v - 20, aDown(aSoft(), t, slowM(v, v - 20, aSoft())))), // crash bends and stretches: about 20 km/h slower
    sg: v => up50(v / 3.6 * (tPre("warn") + BRK.lag) + slowM(v, 0, aNorm())), // a red light past a bend: ready to stop
    lane: (v, vc, t) => up50(v / 3.6 * tPre("danger") + slowM(v, vc, aDown(aSoft(), t, slowM(v, vc, aSoft())))), // a hairpin: down to its speed
    pump: (v, t) => up50(v / 3.6 * tPre("warn") + slowM(v, 20, aDown(aSoft(), t, slowM(v, 20, aSoft()) + 100)) + 100), // a pump to fill at (or a stop): down to 20, 100 m to turn in
    climb: v => up50(v / 3.6 * (BRK.gps + BRK.chime.warn + BRK.say + BRK.climb)), // a climb: AASHTO decision sight distance, rural (C)
  };
  // the speed the truck comes in at (v4.5, line 3 round 5, P3): the highest the plan shows from 0.5 km before where the warning starts to
  // the place (at least 30 km/h), worked out until the lead stops growing. v4.3 took the plan at the warning's start only, so a warning
  // came short where the plan rises just before it (out of a town, over a hill top: 115 cases, 150-650 m short) or where the place's own
  // sign is already stepping down there (the hairpin on Hwy 201 km 119.7: 200 m at 40 where 450 m at 60 was needed). The pump leads,
  // worked out on every screen update, are kept until the warnings are built again
  const VIN = new Map();
  function vIn(target, f) {
    const key = f === LEAD.pump ? target.toFixed(3) : null;
    if (key !== null && VIN.has(key)) return VIN.get(key);
    let lead = 0, v = 30;
    for (let k = 0; k < 10; k++) {
      let w = 30;
      for (let x = Math.max(0, target - lead - 0.5); x <= target + 1e-9; x += 0.05) { const p = planAt(x, true); w = Math.max(w, p.kind === "tier" ? p.hi : p.v); }
      const nl = f(w, target);
      if (nl <= lead + 1e-9) break;
      lead = nl; v = w;
    }
    const r = { v, lead };
    if (key !== null) VIN.set(key, r);
    return r;
  }
  // where the speed sign starts stepping down before a town or a bend: reaction + a gentle slow-down (line 3: the sign dropped 150 m before a
  // bend, too late for a loaded truck in 196 of 262 bends, so "ช้าลง" could sound there)
  const easeKm = (v0, v1) => Math.ceil((v0 / 3.6 * BRK.prt + slowM(v0, v1, aSoft())) / 50 - 1e-9) * 0.05;
  // the next lower ten as soon as the straight line from v0 to v1 goes below the one shown (one step of 10 shows from the start of the stretch)
  const stepDown = (v0, v1, left, pre) => left >= pre ? v0 : Math.max(v1, Math.floor((v1 + (v0 - v1) * left / pre) / 10 - 1e-9) * 10);
  // town zones: the limit inside; before it the sign steps down by 10 from where slowing has to start (at least 300 m)
  const zoneAt = (t, v0) => {
    let v = Infinity, ease = false, to = null, rcap = false; // (v4.11, P22: to = where the step-down ends, [speed, km]) · (v4.17) rcap: the road-type ceiling sets it
    TOWN_ZONES.concat(ZLEAD ? [] : RCAPS).forEach(z => { // (v4.17, line 3 round 14 P55) the warnings' distances without the road-type ceiling
      const a = Math.min(td(z.d0), td(z.d1)), b = Math.max(td(z.d0), td(z.d1)), lim = !vtTruck() ? (z.cap ? Infinity : 80) : vehType() === "rigid" ? z.rigid : z.tow; // (v4.74) a car or a motorcycle: 80 in a town zone, no road-type ceiling under 90
      if (t > b) return;
      if (t >= a) { if (lim < v) { v = lim; to = null; rcap = !!z.cap && lim < v0; } return; }
      if (lim >= v0) return;
      const pre = Math.max(0.3, easeKm(v0, lim));
      if (t >= a - pre) { const vr = stepDown(v0, lim, a - t, pre); if (vr < v) { v = vr; ease = true; to = [lim, a]; rcap = !!z.cap; } }
    });
    return { v, ease, to, rcap };
  };
  const zoneMax = t => zoneAt(t, vMax()).v;
  const latA = () => S.vt === "car" ? 0.3 : S.vt === "moto" ? 0.25 : !full() ? 0.22 : liquid() ? 0.15 : 0.18; // (v4.74) a car's and a motorcycle's bends
  const floor5 = v => Math.max(5, Math.floor(v / 5) * 5);
  const curveSpeed = R => Math.min(vMax(), floor5(Math.sqrt(127 * R * latA())));
  // (v4.17, line 3 round 13 P54) a turn at a junction of 120° or more (Khon Kaen, the slip road off Hwy 2 onto Hwy 12, 124°/131°): 20 at most
  // for every truck — the turn is drawn as one corner in OSM, its radius is not measurable (19-58 m by method), and dry/tractor got 25
  const cSpeed = c => c.jn && c.defl >= 120 ? Math.min(20, curveSpeed(c.R)) : curveSpeed(c.R);
  // low gear for the steep stretches (5–10 km/h loaded), per model from the maker's ratios and rated rpm (data/gears.json);
  // a model without that data gets "low gear", not a number that may be wrong. The crawler gear (โลวพิเศษ/ทดพิเศษ) is not named:
  // it only reaches about 5.5–9 km/h, and on Isuzu it is not synchromesh, so it must not be tried while rolling into a descent
  const lowGear = () => { const v = curVeh(); return (v && v.low_gear) || "ต่ำ"; };
  const gearLabel = () => lowGear() === "ต่ำ" ? "เกียร์ต่ำ" : "เกียร์ " + lowGear();
  const lowGearSay = () => lowGear() === "ต่ำ" ? "ต่ำ" : lowGear().split("–").map(x => ({ 1: "หนึ่ง", 2: "สอง", 3: "สาม" })[x] || x).join(" หรือ ");
  // a gear plate only where the crawl speed needs gear 2 or lower: loaded trucks at 5–10 km/h.
  // empty trucks crawl at 10–20 km/h, which needs gear 3 or higher (gear 1 would be over 3,000 rpm), so they get the speed only
  const gearAdvice = tier => tier === "steep" && full() && vtTruck();
  const tierRange = tier => CFG.tiers[tier + (full() ? "Full" : "Empty")];
  // a descent on a multi-lane highway with no check-in stop (Hwy 2 towards Saraburi): the driver picks the speed in a wider range and
  // the lane to match (user, 17 Oct 2026: "อาจจะ 5-30 กม./ชม. ได้ แบบถ้าอยากลงช้าก็อยู่ซ้ายสุด ลงเร็วหน่อยก็ขยับออกมาอีกเลน"; line 3 round 3:
  // CDL speed by weight and grade, short descents keep the brakes cool). The long, gentler part gets the same top so it is never slower
  // than the steep part before it. No gear plate there: 30 km/h needs gear 3 or higher. The Pu Thon descent keeps 5–10
  const WIDE = { steepFull: [5, 30], steepEmpty: [10, 30], midFull: [10, 30], midEmpty: [20, 30] };
  // (v4.17 draft, line 5 round 9 L5-15) "open": a descent of a road with no lane to move out to where crashes are few and the drop is
  // short (crawlDown false): the same range as the wide way down, no gear plate, nothing said about lanes (user 22 Oct 2026 10:37, answer 10)
  const rangeOf = r => r && (r.wide || r.open) ? WIDE[r.tier + (full() ? "Full" : "Empty")] : tierRange(r.tier);
  const plateOf = r => !r.wide && !r.open && gearAdvice(r.tier);
  const rangeText = r => r[0] + "–" + r[1];

  // ---------- grade runs (|grade| >= 3 % over a 500 m window) ----------
  let RUNS = [], DESC = [];
  const PW = new Map(); // (v4.18) the raw sign every 25 m for P53/P60 (signHold)
  // (v4.16.1, line 7 round 16 L7-01, must-have) the wide way down ("ลงช้าอยู่ซ้ายสุด เร็วขึ้นใช้เลนถัดไป", 5–30) only where the road has
  // a lane to move out to: the Department's lane counts over the whole descent at least 4 both ways (v4.17: not a median alone). Hwy 12 over the
  // Phetchabun hills is 1 + 1 with no median for 81 km: "the next lane" there is the oncoming one — those descents take the normal
  // rule (keep left, 5–10 loaded with the gear plate: the user's rule for steep grades). A road with no lane data keeps the old rule.
  // (line 3 round 33, P121) nor where the Department has no row but OpenStreetMap draws the road one way for both directions (COR.und, the
  // gaps of 300 m or more: Hwy 225 km 160.6-152.2, V1 d 95.2-103.4, the descent km 159-155 going to Nakhon Sawan): "the next lane" there is
  // the oncoming one — the descent is open ("คุมไม่เกิน 30", 3 trucks' crashes) or the crawl as any road with no lane to move out to
  function laneRoom(d0, d1) {
    if (((COR && COR.und) || []).some(z => z.d1 > d0 + 1e-6 && z.d0 < d1 - 1e-6)) return false;
    const ls = ((COR && COR.lanes) || []).filter(x => x[1] > d0 + 1e-6 && x[0] < d1 - 1e-6);
    return !ls.length || ls.every(x => !x[6] && x[2] >= 4); // (v4.17, line 3 round 13 P48: a median with one lane each way is no room either)
  }
  // (v4.17 draft, line 5 round 9 L5-15 + L5-16; user 22 Oct 2026 10:37, answer 10: "ดูความชันและเรื่องอุบัติเหตุ ถ้าอุบัติเหตุเยอะให้แนะนำ
  // 5-10 น้อยใช้ 5-30") a descent of a road with no lane to move out to (laneRoom false). true = the crawl as v4.16.1 (loaded 5–10 with
  // the gear plate, empty 10–20); false = open (loaded 5–30, empty 10–30, no gear plate). Crawl when
  //  the trucks' crashes of the rule years (2565–2569, data/net hot "tk", this way) from 300 m before the top (where the crawl sign
  //  starts) to 500 m past the foot are 5 or more — the user's "5 เหตุขึ้นไป" (round 1), as for the crash bends. (v4.18, user 22 Oct 2026
  //  14:46 answer 1 "ข": a descent where crashes are few is open however long or steep — v4.17's drop of 200 m or more (L5-16: km 413.7
  //  towards Chumphae) and the brakes' heat carried over (P57/P62: km 380.5, 371.4, 388.9 towards Lom Sak) no longer crawl; answer 2 "ก":
  //  km 399.2 stays open; only Huai Tong, 19 trucks' crashes, crawls on Hwy 12)
  // No crash list over the whole window (an edge built without one, a joint piece): crawl, as v4.16.1. A descent with a crash stretch (dz,
  // "เกิดเหตุบ่อย" said before it) is never open (line 6 round 13 L6-128: "เกิดเหตุบ่อย … ให้เหลือ 5 ถึง 30" would go against the answer)
  const CRAWL = { tk: 5, pre: 0.3, post: 0.5 };
  let TK = null;
  function crawlDown(t0, t1) {
    const T = HOT_D && HOT_D.tk;
    if (!T) return true;
    if (((HOT_D.dz || {})[S.dir] || []).some(z => Math.max(td(z.d0), td(z.d1)) > t0 && Math.min(td(z.d0), td(z.d1)) < t1)) return true;
    const a = Math.max(0, t0 - CRAWL.pre), b = Math.min(L, t1 + CRAWL.post);
    const cov = T.cov || [], inCov = t => { const d = sd(t); return cov.some(c => d >= c[0] - 0.02 && d <= c[1] + 0.02); };
    if (![a, t0, (t0 + t1) / 2, t1, b].every(inCov)) return true;
    if (!TK) TK = (T[S.dir] || []).map(td).sort((x, y) => x - y);
    return TK.filter(t => t >= a - 1e-6 && t <= b + 1e-6).length >= CRAWL.tk;
  }
  const STEEP = { down: 5, up: 6 }; // (line 3 round 33, P126) p90 %, the steep tier's line: a descent 5 (user 29 Oct 2026 ~20:40), a climb 6
  function buildRuns() {
    TK = null; PW.clear(); RXW = null; // (v4.18 P53/P60: the raw sign follows the runs) · (P76) the level crossings' spans too
    // the runs are found once along the route's own way (route km d, the S direction) and turned round for N (v4.5, line 3 round 5, P6):
    // N used to sample its grades from its own start, which is not on the same 100 m grid when the route is not a whole 100 m long, and a
    // borderline stretch could pass one way and not the other (Hwy 2 km 28.9-28.2 towards Saraburi on Saraburi – Ban Phai: p90 6.04 %
    // going S, 5.89 % going N, so no "ลงเขาชัน" warning going down)
    const N = NE, g = [];
    for (let i = 0; i < N; i++) { const d = i / 10, a = Math.max(0, d - 0.25), b = Math.min(L, d + 0.25); g.push(b > a ? (elevAtD(b) - elevAtD(a)) / ((b - a) * 1000) * 100 : 0); }
    const runs = []; let cur = null;
    for (let i = 0; i < N; i++) {
      const s = g[i] >= 3 ? 1 : g[i] <= -3 ? -1 : 0;
      if (s && cur && cur.s === s && i - cur.b <= 3) cur.b = i;
      else if (s) { if (cur) runs.push(cur); cur = { s, a: i, b: i }; }
    }
    if (cur) runs.push(cur);
    RUNS = runs.map(r => {
      const seg = g.slice(r.a, r.b + 1).map(Math.abs).sort((x, y) => x - y);
      const p90 = seg[Math.floor(0.9 * (seg.length - 1))], len = (r.b - r.a) / 10;
      const d0 = r.a / 10, d1 = Math.min(L, r.b / 10);
      const t0 = Math.max(0, Math.min(td(d0), td(d1))), t1 = Math.max(td(d0), td(d1)), sign = S.dir === "S" ? r.s : -r.s;
      // (line 3 round 33, P126; user 29 Oct 2026 ~20:40 "ก ลงเขา 5% ก็เตือน") a descent is steep from p90 5 % (STEEP.down) over 300 m, a climb
      // from 6 % as before: the stretches are found once along the route (the same both ways, v4.5 P6), only the tier this way depends on the
      // sign. Steep: the banner and the voice, then the crawl / open / the wide way by the crashes and the lanes as any steep descent
      const tier = p90 >= (sign < 0 ? STEEP.down : STEEP.up) && len >= 0.3 ? "steep" : p90 >= 3 && len >= 1.0 ? "mid" : null;
      // (line 3 round 32, P124) a zone named on its descent's way only ("one": ช่องเขาขาด) is not the climb's the other way
      const zone = ZONES.find(z => (!z.one || z.down === S.dir) && Math.min(td(z.from), td(z.to)) <= t1 && Math.max(td(z.from), td(z.to)) >= t0);
      const own = sign < 0 && !(zone && zone.id === "putorn"), room = own && laneRoom(d0, d1);
      return { sign, t0, t1, len, p90, tier, zone, wide: room, open: own && !room && !!tier && !crawlDown(t0, t1) };
    }).filter(r => r.tier).sort((x, y) => x.t0 - y.t0);
    // (line 3 round 28, P110) a hand-checked steep descent (a named zone with "down", tools/net_build.py: Phu Phan's ผาเสวย going to Kalasin
    // and ปิ้งงู going to Sakon): one steep run over the zone this way, the descents found there go — the elevation put them on the 6 % line
    // and the route's 100 m grid decided (the same hill steep on one route, mid or nothing on another). The speed as any steep descent: the
    // trucks' crashes decide crawl (5-10, the gear plate) or open (5-30, crawlDown), a lane to move out to the wide way (laneRoom)
    ZONES.filter(z => z.down === S.dir).forEach(z => {
      const d0 = Math.min(z.from, z.to), d1 = Math.max(z.from, z.to), t0 = Math.max(0, Math.min(td(d0), td(d1))), t1 = Math.min(L, Math.max(td(d0), td(d1)));
      if (t1 - t0 < 0.3) return;
      const g2 = []; for (let t = t0; t <= t1 + 1e-9; t += 0.1) g2.push(Math.abs(gradeWin(t))); g2.sort((x, y) => x - y);
      // (line 3 round 32, P124; user 29 Oct 2026 ~16:30 "ช่องเขาขาด ก นับ ใช้ 5–10") "crawl": the user counted the crashes at its foot — the
      // crawl whatever the count (crawlDown) and the lanes (laneRoom: Hwy 21 there is four lanes divided, the wide way 5-30 in the draft)
      const hard = !!z.crawl, room = !hard && laneRoom(d0, d1);
      RUNS = RUNS.filter(r => !(r.sign < 0 && r.t1 > t0 && r.t0 < t1)).concat([{ sign: -1, t0, t1, len: t1 - t0, p90: g2[Math.floor(0.9 * (g2.length - 1))] || 0, tier: "steep", zone: z, wide: room, open: !hard && !room && !crawlDown(t0, t1), hand: true }])
        .sort((x, y) => x.t0 - y.t0);
    });
    // the Pu Thon descent, southbound: moderate speed (loaded 10–20) down to the check-in stop (จุดลงเวลา, km ~214), and the crawl
    // (5–10) from the stop on, because the very steep part starts after it (user, round 1; grades from line 7B)
    const zp = ZONES.find(z => z.id === "putorn"), rest = zp && STA.find(x => x.kind === "rest" && x.d >= zp.from - 0.5 && x.d <= zp.to);
    if (S.dir === "S" && rest) {
      const ct = td(rest.d), k = RUNS.findIndex(r => r.sign < 0 && r.tier === "steep" && r.zone === zp && r.t0 < ct - 0.05 && r.t1 > ct);
      if (k >= 0) {
        const r = RUNS[k], p90of = (a, b) => { const g2 = []; for (let t = a; t <= b + 1e-9; t += 0.1) g2.push(Math.abs(gradeWin(t))); g2.sort((x, y) => x - y); return g2[Math.floor(0.9 * (g2.length - 1))] || 0; };
        RUNS.splice(k, 1, Object.assign({}, r, { t1: ct, len: ct - r.t0, p90: p90of(r.t0, ct), tier: "mid", pre: true }),
          Object.assign({}, r, { t0: ct, len: r.t1 - ct, p90: p90of(ct, r.t1), split: true }));
      }
    }
    // (v4.17, line 3 round 13 P50) a descent's crawl goes on to the end of its crash stretch (dz) when that ends within 500 m past it — Huai
    // Tong: the sign went 10 -> 50 on the bridge right at the foot of the 11.6 % descent, with R 154 and R 98 bends after it — and two crawls
    // under 500 m apart are one (no 50-70 flash between them). The sign only goes down (17 of 267 route-ways change, none up)
    const DZr = ((HOT_D.dz || {})[S.dir] || []).map(z => [Math.min(td(z.d0), td(z.d1)), Math.max(td(z.d0), td(z.d1))]);
    RUNS.forEach(r => { r.t1x = r.t1; if (r.sign < 0) DZr.forEach(z => { if (z[0] <= r.t1 && z[1] > r.t1 && z[1] - r.t1 <= 0.5) r.t1x = Math.max(r.t1x, z[1]); }); });
    RUNS.forEach((r, i) => { const nx = RUNS[i + 1]; if (nx && tierStart(nx) > r.t1x && tierStart(nx) - r.t1x <= 0.5) r.t1x = tierStart(nx); });
    // (v4.17, line 3 round 14 P57; user 22 Oct 2026 10:37 answer 10 "ดูความชัน…") the brakes' heat along the route in driving order (FHWA
    // GSRS as line 3 round 3; a reference truck of 41.7 t on 5 axles = 25 t on 3 axles at the same load per axle, 73 hp engine / exhaust brake):
    // 30 km/h on the open (5–30) steep descents, 10 on the crawls, the plan elsewhere; the first descent past 260 °C closes (if it is a crawl
    // already, the nearest open one before it), again until none passes. Towards Lom Sak km 380.5 and 371.4 (before and after Huai Tong:
    // 263 and 340 °C with 30 on them) crawl. Loaded only (an empty truck weighs about a third; setLoad builds the runs again). (v4.18: not
    // used — the user's answer 1 "ข", 22 Oct 2026 14:46: crashes decide, not the grade; see below)
    // descents of 2 % or more (v4.6, line 3 round 5 P1, line 6 L6-55): 60 loaded / 70 empty on them, the sign stepping down by 10 before
    // like a bend. Up to v4.5 the sign dropped at once where the grade reached 2 % (80 to 60), and 82 % of the "ช้าลง" a driver following
    // the sign still heard came from there; a stretch shorter than 300 m gets no sign of its own (a third of them, line 3). Gaps under 100 m
    // are joined (the 500 m grade window can dip just under 2 % for a few metres)
    // (v4.8, line 3 round 6, P13: the points counted, not t += 0.025 added up — a stretch of exactly 300 m passed or not by the last digit)
    DESC = []; let g0 = null, g1 = null;
    for (let i = 0; i * 0.025 <= L + 1e-9; i++) {
      const t = i * 0.025;
      if (gradeWin(t) <= -2) { if (g0 === null || t - g1 > 0.1 + 1e-9) { if (g0 !== null && g1 - g0 >= 0.3 - 1e-9) DESC.push({ t0: g0, t1: g1 }); g0 = t; } g1 = t; }
    }
    if (g0 !== null && g1 - g0 >= 0.3 - 1e-9) DESC.push({ t0: g0, t1: g1 });
    // (P57/P62 gsrsGate not called since v4.18: user 14:46 answer 1 "ข" — the heat model stays for the tests and line 3's studies, __rt.GS)
    if (!vtTruck()) { RUNS = []; DESC = []; } // (v4.74) a car or a motorcycle: no grade crawls, no truck's 2 % descents
    PW.clear(); RXW = null; // (v4.18) the runs and the 2 % descents are new (P57 could close some; not called since v4.18)
  }
  // the crawl speed starts 300 m before a descent (slow down on the flat), but a little way into a climb (let the hill slow the truck)
  // (a descent split at a stop: the crawl starts at the stop itself, and the stretch before it eases down like a steep one)
  const tierStart = r => r.split ? r.t0 : r.sign < 0 ? r.t0 - 0.3 : r.t0 + (r.tier === "steep" ? 0.4 : 0.3);
  // (v4.18, line 3 round 15 P62) the gate at 250 °C (482 °F): the descent of km 388.9 towards Lom Sak came out at 256–260 °C and closed on two
  // of the three routes for a dry rigid truck only (the 0.1 km grid lands on the hills a little differently from each start) — 10 °C under
  // the line every route and truck gets the same answer (388.9 crawls for all, nothing else changes; +5–7 min to Lom Sak)
  const GSRS = { W: 41.7 * 2204.62, hp: 73, lim: 482, T0: 150, Tinf: 90, step: 0.1 }; // lb, hp, °F (250 °C), km
  // (v4.18, P63) the same steps and the same answer, quicker: the plan's speed off the descents is worked out once (planAt0 every 100 m was
  // most of the time: 3 or 4 passes on Korat – Lom Sak took 0.8–0.9 s on the test machine, and setLoad / onVehicleChange wait for it), and a
  // pass after a descent closes starts where that descent's step-down begins, from the temperature the last pass had there (nothing before
  // it changes: the closed descent's own speed and its step-down — rampLen — are all that move)
  // (line 3 round 16 P70) kept, not called: 2.8 KB, nothing runs at start-up or on a load change; test_l3r15 runs it in the page (__rt.GS) against
  // v4.17's loop, so it cannot drift from the runs (open, t1x, tierStart, rampLen, planAt0) unnoticed; to bring P57 back, call it at the end of
  // buildRuns (after DESC, P65) and keep setLoad's buildRuns
  function gsrsGate() {
    const D = RUNS.filter(r => r.sign < 0 && r.tier === "steep" && !r.wide && !(r.zone && r.zone.id === "putorn"));
    const ts = []; for (let t = GSRS.step; t <= L + 1e-9; t += GSRS.step) ts.push(t); // (the t of v4.17's loop, added up the same way)
    const kmhOff = new Float64Array(ts.length).fill(NaN), Tend = new Float64Array(ts.length);
    let from = 0;
    for (let pass = 0; pass <= D.length; pass++) {
      let T = from > 0 ? Tend[from - 1] : GSRS.T0, hit = null;
      for (let j = from; j < ts.length && !hit; j++) {
        const t = ts[j], tm = t - GSRS.step / 2, r = D.find(q => tm >= tierStart(q) && tm <= q.t1);
        let kmh; if (r) kmh = r.open ? 30 : 10; else { if (isNaN(kmhOff[j])) { const p = planAt0(tm); kmhOff[j] = Math.max(5, p.kind === "tier" ? (p.lo + p.hi) / 2 : p.v * 0.85); } kmh = kmhOff[j]; }
        const V = kmh / 1.609344, K1 = 1.23 + 0.0256 * V, K2 = 1 / (0.100 + 0.00208 * V), th = (elevAtD(sd(t - GSRS.step)) - elevAtD(sd(t))) / (GSRS.step * 1000);
        const HPB = Math.max(0, (GSRS.W * th - (450 + 17.25 * V)) * V / 375 - GSRS.hp), Teq = GSRS.Tinf + K2 * HPB;
        T = Teq + (T - Teq) * Math.exp(-K1 * (GSRS.step / 1.609344) / V); Tend[j] = T;
        if (r && T > GSRS.lim) hit = r;
      }
      if (!hit) return;
      const k = D.indexOf(hit), close = hit.open ? hit : D.slice(0, k).reverse().find(q => q.open);
      if (!close) return;
      close.open = false; close.gsrs = true;
      const a = tierStart(close) - rampLen(close) - 2 * GSRS.step; // its step-down's speeds are new; the next pass starts there
      for (let j = 0; j < ts.length; j++) if (ts[j] >= a && ts[j] <= (close.t1x || close.t1) + GSRS.step) kmhOff[j] = NaN;
      from = Math.max(0, ts.findIndex(t => t >= a));
    }
  }
  const rampLen = r => r.sign < 0 ? (r.tier === "steep" || r.pre ? 2.0 : 1.2) : (r.tier === "steep" ? 0.6 : 0.5);
  const runAt = t => RUNS.find(r => t >= tierStart(r) && t <= (r.t1x || r.t1));
  const tierAt = t => { for (const r of RUNS) if (t >= r.t0 && t <= r.t1) return r.tier; return null; };

  // ---------- curves ----------
  // a line with no bends has an empty list (v4.5, line 6 L6-50: "" gave one bend of NaN, so the speed sign and the trip time showed NaN
  // on Hwy 24/304/218 stretches that have no bend: A2 B1 B2 C2 F2 G1, alone after a quiet switch or in a planned way)
  const parseCurves = s => (s ? s.split(";").filter(Boolean) : []).map(x => { const a = x.split(","); return { d0: +a[0], d1: +a[1], da: +a[2], dir: a[3], R: +a[4], defl: +a[5], lanes: +a[6], ramp: a[7] === "1", rb: a[7] === "o" }; });
  let CV;
  let CURVES = [];
  function buildCurves() {
    CURVES = CV[S.dir].map(c => S.dir === "S" ? Object.assign({}, c, { t0: c.d0, t1: c.d1, ta: c.da }) : Object.assign({}, c, { t0: L - c.d1, t1: L - c.d0, ta: L - c.da })).sort((a, b) => a.t0 - b.t0);
    // v4.10 (line 3 round 7, P15 · line 6 L6-74): a turn at a junction inside a section — 60° or more within 100 m, and a change of road
    // within 100 m or a traffic light (either direction) within 50 m of its apex (Hwy 23 × 291 at the Maha Sarakham bypass, Hwy 201 km
    // 119.7): the sign steps down to it as for any bend, but "ช้าลง" is not said for it (driveSpeak), as at a red light (P5)
    // (v4.11, P20: both ends of a ramp count as a change of road — the corner where the ramp leaves the road, Pak Thong Chai 304 → 24 R 41,
    // is 466 m from where COR.roads changes, at the other end of the ramp; line 3 round 7, 3.4)
    const rcD = (COR.roads || []).slice(1).map(r => r.d0).concat(...((window.NET_ROUTE || {}).segs || []).map((s, k, a) => k > 0 && s.joint ? [a[k - 1].end, s.off] : [])),
      sgD = ((COR.signals || {}).S || []).concat((COR.signals || {}).N || []);
    CURVES.forEach(c => { const t100 = c.R * c.defl * Math.PI / 180 <= 100 ? c.defl : 100 / c.R * 180 / Math.PI, da = sd(c.ta);
      c.jn = t100 >= 60 && (rcD.some(d => Math.abs(d - da) <= 0.1) || sgD.some(d => Math.abs(d - da) <= 0.05)); });
  }
  const LANE = 3.5, VW = 2.5;
  function laneNeed(R, dir, lanes) { // how far the truck must move over so the inside rear wheels stay on the road
    const L2 = TYPES[vehType()], dR = R * R > L2 ? R - Math.sqrt(R * R - L2) : R, need = dR - (LANE - VW) / 2;
    if (need <= 0.45) return { lvl: 0, dR };
    const into = dir === "L" ? need - (LANE - VW) / 2 : need - (LANE - VW) / 2;
    if (dir === "L") { const sh = lanes >= 2 && into <= LANE ? (into < 0.3 ? "เผื่อเลนขวาเล็กน้อย" : "เผื่อเลนขวา ~" + fmt(into) + " ม.") : "ต้องใช้ทั้งสองเลน"; return { lvl: lanes >= 2 && into <= LANE ? 2 : 3, dR, short: sh, bshort: sh }; }
    // (line 3 round 27, L6-228) the banner's second line in one line at 360-412 px ("ลดเหลือ 30 ชิดซ้ายสุด ท้ายรถกินเลนขวา ~0.5 ม." took two:
    // the banner 150-163 px): "ท้าย" for "ท้ายรถ", the metres on the sheet and in the sentence only
    return { lvl: into > LANE * 0.6 ? 3 : 2, dR, short: into < 0.3 ? "ชิดซ้ายสุด ท้ายรถเฉียดเลนขวา" : "ชิดซ้ายสุด ท้ายรถกินเลนขวา ~" + fmt(into) + " ม.", bshort: into < 0.3 ? "ชิดซ้ายสุด ท้ายเฉียดเลนขวา" : "ชิดซ้ายสุด ท้ายกินเลนขวา" };
  }
  // (v4.11, P20) not on a ramp: a one-way ramp has no lane beside it to keep out of (the tractor's "หักศอก … ท้ายรถกินเลนขวา" would be said
  // on every loop; line 3 round 7, 3.3)
  const laneCurves = () => CURVES.filter(c => !c.ramp && laneNeed(c.R, c.dir, c.lanes).lvl >= 2);
  // (v4.20 draft, line 3 round 17, P72) where the route changes road between travel km t0 and t1 with a turn to the right: the road's
  // heading 200 m after the change against 150 m before it, 30° or more clockwise (Talat Khae +54° and +80°; its left turns -53° and -61°)
  const turnRightIn = (t0, t1) => (COR.roads || []).slice(1).some(r => { const x = td(r.d0); if (x < t0 || x > t1) return false;
    const h = t => posAt(sd(Math.max(0, Math.min(L, t))))[2]; return ((h(x + 0.2) - h(x - 0.15)) % 360 + 540) % 360 - 180 >= 30; });

  // what to drive at travel position t
  // (v4.13, line 3 round 10, P31) lead: the plan the warnings' distances are worked out from (vIn) — with P16 from a drop of 40 as in v4.12, so
  // the earlier step-down of P31 (a drop of 30-39) never shortens a warning; the sign, the "ช้าลง" and the trip time use 30
  // (v4.17, line 3 round 14 P55, must-have) the warnings' distances (lead) from the plan without the road-type ceiling: a tractor at 55 by
  // L4-09 is not told "ช้าลง" for it (answer 12 "ข") and may still be at 65, so its warnings start where they did (they began 50-150 m later)
  let ZLEAD = false;
  function planAt(t, lead) { const z0 = ZLEAD; ZLEAD = !!lead; try { return lead ? planAt0(t, lead) : signHold(t, planAt0(t)); } finally { ZLEAD = z0; } }
  // (v4.18, line 3 rounds 13–15 P53 + P60 · line 6 round 12 L6-116 ข) two rules for the sign only, on top of the plan (the warnings' distances
  // keep planAt(t, true) as P31; "ช้าลง" keeps the sign as it was, v0 — drive.js; gsrsGate keeps planAt0):
  //  P53 after a crawl, when the next crawl starts within 2.6 km: the sign rises from the crawl's top by 10 every 100 m at most (for 1.2 km) —
  //      over Hwy 12's crests it went 10 -> 50/60/70 and down again to the next crawl in a few hundred metres (Lom Sak way km 400.7: now
  //      10 -> 20 -> 30 -> 40 -> 50 -> 45 …; past km 380.5 before Huai Tong 10 -> 55 -> 70 -> 50 is now 30 -> 40 -> 50)
  //  P60 in the step-down before a descent (rampLen): the sign never goes back up — the lowest it showed since the step-down began, or since the
  //      last crawl ended (past a crest it may rise, P53). Signs only lower: every route both ways, 7 set-ups, against v4.17 (line 3 round 15)
  // The raw sign every 25 m (PW, with RUNS) is kept until the runs or the warnings are built again
  // (a crawl's own points do not count: the window can start on the last point of the crawl before it, where runAt still gives the crawl)
  const rawSign = x => { const k = Math.round(x * 40); let v = PW.get(k); if (v === undefined) { const p = planAt0(k / 40); v = p.kind === "tier" ? Infinity : p.v; PW.set(k, v); } return v; };
  // (v4.22 draft, line 3 round 18, P76) a level crossing's span, as its banner has it (v4.11 · P38): the rail at t, where a truck stops 5 m
  // before it (stopAt), and where the back of the truck is over it (until). RXW: [t - 200 m, until] of each crossing on the way — the last
  // 200 m before the rail, always under its banner (the banner's lead is 200 m at least, up50)
  const railSpan = x => { const a0 = Math.abs(x.a == null ? 90 : x.a) % 180, th = Math.max(20, Math.min(a0, 180 - a0)) * Math.PI / 180, sk = 3.0 / Math.tan(th) / 1000;
    const t = td(railD(x)); return { t, th, sk, stopAt: t - 0.005 - sk - 0.00057 * (1 / Math.sin(th) - 1), until: t + (combo() ? 0.025 : 0.015) + sk + 0.0016 * (1 / Math.sin(th) - 1) }; };
  let RXW = null;
  const rxw = () => RXW || (RXW = (COR.rail || []).map(railSpan).filter(w => w.t >= 0 && w.t <= L).map(w => ({ a: Math.max(0, w.t - 0.2), u: w.until })));
  function signHold(t, p) {
    if (p.kind !== "normal") return p;
    let v = p.v, held = null;
    const E = r => r.t1x || r.t1; // where a crawl ends (P50 holds it on: t1x)
    const prev = RUNS.reduce((m, r) => E(r) <= t + 1e-9 && (!m || E(r) > E(m)) ? r : m, null);
    const nx = RUNS.reduce((m, r) => { const e = tierStart(r); return e > t && (!m || e < tierStart(m)) ? r : m; }, null);
    if (prev && nx && tierStart(nx) - E(prev) <= 2.6 && t - E(prev) < 1.2) { const cap = rangeOf(prev)[1] + 10 * (1 + Math.floor((t - E(prev)) / 0.1 + 1e-9)); if (cap < v) { v = cap; held = "p53"; } }
    // (line 3 round 16 P67) from a descent the driver picks the speed on (open / wide, 5–30) to a crawl descent (5–10) within 2.6 km: the sign
    // stays at that descent's top + 10 — towards Lom Sak km 380.5 is 5–30 again (user 14:46 answer 1 "ข") and Huai Tong's crawl starts 2.2 km past
    // it: the sign went 30 -> 40 -> 50 -> 60 in 200 m while "ลงเขาชัน เกิดเหตุบ่อย ค่อยๆ ลดทีละเกียร์ ให้เหลือ 5–10" was said, and down to 10 again
    // (now 40 -> 30 -> 20 -> 10). The ranges of both descents are as they were; the sign only, as P53 ("ช้าลง" keeps v0)
    if (prev && nx && prev.sign < 0 && (prev.open || prev.wide) && nx.sign < 0 && !nx.open && !nx.wide && tierStart(nx) - E(prev) <= 2.6) {
      const cap = rangeOf(prev)[1] + 10; if (cap < v) { v = cap; held = "p67"; } }
    if (nx && nx.sign < 0) { const end = tierStart(nx), A0 = rampLen(nx);
      if (t >= end - A0) { const w0 = Math.max(end - A0, prev ? E(prev) : -Infinity); let m = Infinity;
        for (let x = Math.ceil(w0 * 40 - 1e-9) / 40; x < t - 1e-9; x += 0.025) m = Math.min(m, rawSign(x));
        if (m < v) { v = m; held = "p60"; } } }
    // (line 3 round 18 P76) a level crossing (user rule: a banner and its sheet only, no sound): in the last 200 m before the rail, under its
    // banner "ชะลอ ห้ามแซง พร้อมหยุดก่อนราง" (with no light and no barrier every vehicle must stop 5 m before the rail: ม.63, line 4 round 6), and
    // until the back of the truck is over it, the sign never goes back up: the lowest it showed since 200 m before (the 25 m point at or before).
    // Past the rail, for 300 m, it rises no higher than it will be again before those 300 m end (no 30 -> 40 -> 30). Si Sa Ket, ถนนกสิกรรม: the
    // rail is 205 m past a 30 turn and 205 m before the next one; the sign went 30 -> 50 (60 empty, 45 towing) in the last 100 m before the rail.
    // The whole banner (250-400 m) was too long: past the Udon ring junction (E3 -> E4, 410 m before หนองขอนกว้าง) the sign stayed 30 instead of 80.
    // The sign only, as P53/P60: "ช้าลง" keeps v0, the warnings' distances the plan (vIn); the banner itself as it was
    for (const w of rxw()) {
      if (t < w.a - 1e-9 || t > w.u + 0.3 + 1e-9) continue;
      let h = Infinity; const e = Math.min(t, w.u);
      for (let x = Math.floor(w.a * 40 + 1e-9) / 40; x <= e + 1e-9; x += 0.025) h = Math.min(h, x >= t - 1e-9 ? p.v : rawSign(x)); // (from the sign the banner comes up over)
      let cap = h;
      if (t > w.u + 1e-9) { let m = Infinity; for (let x = Math.ceil(t * 40 - 1e-9) / 40; x <= w.u + 0.3 + 1e-9; x += 0.025) m = Math.min(m, rawSign(x)); cap = Math.max(h, m); }
      if (cap < v) { v = cap; held = "p76"; }
    }
    return held ? Object.assign({}, p, { v, held, v0: p.v }) : p;
  }
  function planAt0(t, lead) {
    const run = runAt(t);
    if (run) { const rg = rangeOf(run); return { kind: "tier", run, lo: rg[0], hi: rg[1], v: rg[1], plate: plateOf(run) ? gearLabel() : null, fresh: run.sign > 0 && t < tierStart(run) + 0.1 }; }
    const zn = zoneAt(t, vMax());
    let v = Math.min(vMax(), zn.v), ease = zn.ease, to = zn.v < vMax() ? zn.to : null; // (v4.11, P22: where the step-down ends)
    const vd = full() ? 60 : 70;
    // (line 3 round 16 P69 = round 14's P56) where the road-type ceiling sets the sign (L4-09 · L4-25 ramps) a bend's step-down also starts from
    // the speed without it (vN): the tractor not told "ช้าลง" for the ceiling, still at 65, got the step-down from 55 to a ramp's loop 100–200 m
    // later than without it (v4.17). The sign only goes lower; the warnings' distances are P55's (lead: no ceiling, vN unused)
    let vN = null, tie = false;
    if (zn.rcap) { const z0 = ZLEAD; ZLEAD = true; try { vN = Math.min(vMax(), zoneAt(t, vMax()).v); } finally { ZLEAD = z0; } }
    for (const g of DESC) {
      if (t > g.t1 || t < g.t0 - 0.5) continue;
      if (t >= g.t0) { if (vd < v) { v = vd; to = null; } if (vN !== null) vN = Math.min(vN, vd); continue; }
      if (vN !== null && vd < vN) { const pN = easeKm(vN, vd); if (t >= g.t0 - pN) vN = Math.min(vN, stepDown(vN, vd, g.t0 - t, pN)); }
      if (vd >= v) continue;
      const pre = easeKm(v, vd); // 300 m from 80 loaded, 450 from 90, 150 empty
      if (t >= g.t0 - pre) { const vr = stepDown(v, vd, g.t0 - t, pre); if (vr < v) { v = vr; ease = true; to = [vd, g.t0, 1]; } }
    }
    // bends: the bend's speed from 50 m before it; before that the sign steps down by 10 from where a gentle slow-down has to start
    // (v4.3, line 3 round 4: at least the 150 m it was)
    const vb = v, vbN = vN !== null && vN > v ? vN : null; let jn = false; // (v4.10, P15: the sign is a junction turn's) · (P69) vbN
    // (v4.16, line 6 round 11, L6-110) a delivery reached straight on at a light ("st", the six Udon city places from Nong Khai): the turn
    // of the route at that junction is not on this trip — no 25 on the sign and no "ช้าลง" for a turn the truck does not make (24 of 24)
    let stT; const stSkip = c => { if (stT === undefined) { const pp = destPoi(), pi = pp && pp[S.dir]; stT = pi && pi.st ? td(pi.d) : null; } return stT !== null && Math.abs(c.ta - stT) <= 0.1; };
    for (const c of CURVES) {
      if (c.jn && stSkip(c)) continue;
      if (t > c.t1 + (c.ramp ? 0.03 : 0)) continue; // (v4.15, line 3 round 11, P44b) a ramp's bend's speed 30 m past its end: on the ways back the app's bend sits 10-50 m ahead of the real one, and the sign went up before the truck was out of the bend (10 of 14 bends)
      const vc = cSpeed(c), c0 = c.t0 - 0.05;
      // (line 3 round 16 P71) a bend that asks what the ceiling does (a tractor's 55: R 130–155 m) is the bend's sign, not the ceiling's (tie)
      if (t >= c0) { if (vc < v || (vc === v && zn.rcap)) { v = vc; jn = !!c.jn; to = null; tie = true; } continue; }
      if (vc >= vb && (vbN === null || vc >= vbN)) continue; // (P69: a bend rated the ceiling's 55 still steps down from 65)
      // v4.11 (P16, line 3 round 7, 2.5): a bend 40 or more under the sign that is not a junction's turn (a loop, the corner of a ramp):
      // the step-down starts one more perception time (2.5 s) earlier, so a driver who follows the sign is not told "ช้าลง"
      // (v4.13, P31: from a drop of 30 — the U-turn at the Korat bus terminal for a tractor 45 -> 10, liquids at Hin Dat 60 -> 30, K4's turns,
      // Nong Khai's return loop with P21 80 -> 45: "ช้าลง" for a driver slowing as the app expects)
      // (v4.15, line 3 round 11, P40b: a ramp's bend (c.ramp) from a drop of 20 for the sign — Nong Khai's return loop 60 -> 40 for liquids, "ช้าลง" 3
      // of 3 for a driver slowing at 0.4 m/s²; the warnings' distances keep 40)
      const pre = Math.max(0.1, easeKm(vb, vc) + (vb - vc >= (lead ? 40 : c.ramp ? 20 : 30) && !c.jn ? vb / 3.6 * BRK.prt / 1000 : 0));
      if (vc < vb && t >= c0 - pre) { const vr = stepDown(vb, vc, c0 - t, pre); if (vr < v) { v = vr; ease = true; jn = !!c.jn; to = [vc, c0]; } }
      if (vbN !== null && vc < vbN) { const pN = Math.max(0.1, easeKm(vbN, vc) + (vbN - vc >= (c.ramp ? 20 : 30) && !c.jn ? vbN / 3.6 * BRK.prt / 1000 : 0));
        if (t >= c0 - pN) { const vr = stepDown(vbN, vc, c0 - t, pN); if (vr < v || vr === v) { v = vr; ease = true; jn = !!c.jn; to = [vc, c0]; tie = true; } } }
    }
    // ease down before the crawl: about 10 km/h less every few hundred metres, changing down one gear at a time. v4.6 (line 3 round 5, P2):
    // before a descent the next lower ten as soon as the line goes below it, so the sign is at the crawl speed before the crawl starts (it
    // stayed 10 over it for a few hundred metres and dropped where the "ช้าลง" margin went from 10 to 5: "ช้าลง" at the top of every steep
    // descent); before a climb as before, the hill slows the truck, and the margin stays 10 for the first 100 m of the crawl ("fresh")
    // (v4.6: only towards the next crawl ahead — with the sign rounded down, the ramp to the steep part after the check-in stop on the Pu
    // Thon descent went below the 10–20 of the stretch before the stop)
    let ramp = null;
    const nx = RUNS.reduce((m, r) => { const e = tierStart(r); return e > t && (!m || e < tierStart(m)) ? r : m; }, null);
    if (nx) {
      const end = tierStart(nx), A = rampLen(nx);
      if (t >= end - A) {
        // v4.8 (line 3 round 6, P9): before a descent one line from the speed at the start of the step-down (the ceiling, the town's limit
        // there unless its own sign is stepping down, 60/70 if that point is on a 2 % stretch), not from the sign a bend or a 2 % stretch has
        // already brought down here: on 304 km 234.1 towards Korat the bend's first step and the ramp's added up (80 to 60 at once, "ช้าลง"),
        // and the line went up again after a bend in the middle of a step-down (18 places, 40 → 50 → 40). Before a climb as before
        const rsT = end - A, zs = nx.sign < 0 ? zoneAt(rsT, vMax()) : null;
        const base = nx.sign > 0 ? v : Math.min(vMax(), zs.ease ? Infinity : zs.v, DESC.some(g => rsT >= g.t0 && rsT <= g.t1) ? vd : Infinity);
        const hi = rangeOf(nx)[1], x = hi + (base - hi) * (end - t) / A, vr = Math.max(hi, (nx.sign < 0 ? Math.floor(x / 10 - 1e-9) : Math.ceil(x / 10)) * 10);
        if (vr < v) { v = vr; ramp = nx; to = [hi, end]; }
      }
    }
    // (P71) rcap only where the ceiling alone sets the sign — at a bend rated what the ceiling is, or where the step-down to one from 65 has come
    // down to it, "ช้าลง" is the bend's as before L4-09 (v4.16.1 told it; a tractor loaded dry, every route both ways: 22 bends rated 55 on Hwy 12 and 5 on the ramps were silent at 65)
    return { kind: "normal", v, ramp, ease: ease && !ramp, plate: ramp ? "ค่อยๆ ลดเกียร์" : null, jn: jn && !ramp, to, rcap: zn.rcap && v === zn.v && !ramp && !tie };
  }

  // ---------- time: planned speed every 100 m (no traffic or stops) ----------
  let TCUM = [];
  function buildTime() {
    TCUM = [0];
    for (let i = 1; i < NE; i++) { const p = planAt((i - 0.5) / 10), v = p.kind === "tier" ? (p.lo + p.hi) / 2 : p.v * 0.85; TCUM.push(TCUM[i - 1] + 0.1 / Math.max(4, v)); }
  }
  const timeLeft = t => { if (!TCUM.length) return 0; const a = Math.max(0, Math.min(NE - 1, Math.round(t * 10))), b = Math.max(a, Math.min(NE - 1, Math.round(endT() * 10))); return TCUM[b] - TCUM[a]; };

  // ---------- notices on the trip card (v4.2, the user's answers 4 and 5 of 17 Oct 2026 20:11): only when they apply, no sound ----------
  // festival truck bans: the highway police close these stretches to trucks of 10 wheels or more on set days each New Year and Songkran
  // (New Year 2569: 30–31 Dec and 2–4 Jan · Songkran 2568 on Hwy 304 · line 4 rounds 3–4: Thansettakij 19 Dec 2568, the Royal Gazette
  // order for New Year 2566). The days and the exemptions change each time, so the card says "usually" and to check the order
  // (v4.35, line 4 round 32 L4-121) Hwy 348 km 71–83 (เขาช่องตะโก): in every festival truck-ban order found (both ways, all day); 10 wheels up
  const BAN348 = { road: "348", k0: 71, k1: 83 };
  const BANS = [{ road: "2", k0: 15.6, k1: 102, n: "ทล.2 ทับกวาง–สีคิ้ว" }, { road: "304", k0: 165, k1: 222, n: "ทล.304 กบินทร์บุรี–วังน้ำเขียว" }, { road: "1", k0: 99.8, k1: 106.15, n: "ทล.1 เข้าเมืองสระบุรี" }];  // (v4.37, line 4 round 33 L4-128: New Year 2568 2569, Songkran 2569)
  // gaur crossing Hwy 304 at Wang Nam Khiao (line 7 rounds 2–3: trucks hit gaur at about 05:10 in Jul 2568 and Feb 2569, between Udom Sap
  // and Thai Samakkhi): when the plan puts the truck there between 03:30 and 06:30
  const GAUR = { road: "304", k0: 222, k1: 250 };
  // (v4.17, user 22 Oct 2026 10:37 answer 14 "ข"; line 4 round 12 and line 7 round 16: ONEP 9 Nov 2021 — Nam Nao's wild elephants by Hwy 12
  // Lom Sak – Chumphae, crossing from the afternoon into the evening, near km 409–410 about 3.5 km from the park office road; the park in OSM
  // relation 6009657 covers Hwy 12 km 428.1 → 388.4, fetched by line 1 on 22 Oct 2026; line 7 round 17: the park chief, Feb 2026 — herds at km 409
  // by the helipad in the afternoon and evening, Sep 2025 km 412–413 "บ่ายไปจนถึงค่ำ"; stop 30 m off, no horn): a card when the plan puts the truck
  // anywhere in the park 13:00–20:00
  const ELEPHANT = { road: "12", k0: 388.4, k1: 428.1 };
  const ELEPHANT317 = { road: "317", k0: 44.2, k1: 91 };  // (v4.38, line 7 round 36 L7-191) ทล.317 สอยดาว–เขาแหลม: ช้างป่าข้ามถนนกลางคืน
  // (v4.33, line 4 round 30 L4-107 · user 29 Oct 2026 end of round 37 answer 1 "ก"): Saraburi's provincial traffic order (in force 1 Sep 2568)
  // keeps trucks of 10 wheels or more off Hwy 2 km 0–4+500 and the Mittraphap interchange's ramps — Hwy 362 instead. The app's routes from
  // and to Saraburi run on it (its node is at Hwy 2 km 0.51; M1 goes west to the ramp onto Hwy 1, a piece with no km posts in the data: the
  // box round the interchange). A trip card, no sound, until the way by 362 is in (when line 7 confirms the order is enforced)
  const SBR = { road: "2", k0: 0, k1: 4.5, box: [14.51, 100.905, 14.535, 100.93] };  // (v4.37: the box round the Mittraphap interchange only, not the Robinson one at 100.95)
  // (v4.37, line 4 round 33 L4-127) the order's Hwy 1 km 103+750-106+500 too (H3, Hwy 1 into Saraburi from the south); the way round is in the
  // network now: 362 (R5) from Hwy 1 km ~99.2 to Hwy 2 km ~4.6, the routes นครราชสีมา – วงแหวน 362 – หินกอง and – นครนายก
  const SBR1 = { road: "1", k0: 103.75, k1: 106.5 };
  const sbrT = () => { let a = null, b = null; for (let i = 0; i <= Math.round(L * 10); i++) { const d = i / 10; if (roadAt(d) !== SBR.road) continue; const k = kmOfD(d);
      if (k === null) { const q = posAt(d); if (!(q[0] >= SBR.box[0] && q[0] <= SBR.box[2] && q[1] >= SBR.box[1] && q[1] <= SBR.box[3])) continue; } else if (k < SBR.k0 || k > SBR.k1) continue;
      const t = td(d); a = a === null ? t : Math.min(a, t); b = b === null ? t : Math.max(b, t); }
    const h = stretchT(SBR1.road, SBR1.k0, SBR1.k1); if (h) { a = a === null ? h[0] : Math.min(a, h[0]); b = b === null ? h[1] : Math.max(b, h[1]); }  // (v4.37)
    return a === null ? null : [a, b]; };
  const stretchT = (road, k0, k1) => { let a = null, b = null; for (let i = 0; i <= Math.round(L * 10); i++) { const d = i / 10; if (roadAt(d) !== road) continue; const k = kmOfD(d); if (k === null || k < k0 || k > k1) continue; const t = td(d); a = a === null ? t : Math.min(a, t); b = b === null ? t : Math.max(b, t); } return a === null ? null : [a, b]; };
  // (v4.35, line 7 round 34) a border checkpoint that ends a route and is not known to take goods trucks (Ban Khlong Luek, Aranyaprathet:
  // probably still closed, news of June 2026): the trip card says to check first when the trip goes to that end (screen only, no voice)
  const CK_NODE = { chongmek: ["ด่านพรมแดนช่องเม็ก", "ตรวจสอบเวลาเปิดด่านและเอกสารก่อนไป · รถน้ำมันอาจออกไม่ได้ ตรวจก่อนไป"], pw221: ["ทางขึ้นเขาพระวิหาร เฉพาะรถอุทยาน · ด่านปิด", "ชายแดน ตรวจสอบก่อนไป"], cc214: ["ด่านช่องจอมปิด", "ข้ามแดนไม่ได้ ตรวจสอบก่อนไป"], sb311: ["สะพานเจ้าพระยา ทล.311 สิงห์บุรี", "แผนที่บอกรับไม่เกิน 12 ตัน · เส้นนี้จบก่อนสะพาน รถหนักเกินห้ามข้าม ดูป้ายก่อนไป"], rs305: ["เข้าเมืองรังสิต", "ในเมือง ดูป้ายห้ามรถบรรทุก"], br33: ["ด่านคลองลึก น่าจะปิด", "ข้ามแดนอาจไม่ได้ ตรวจสอบก่อนไป"] };
  const ckEnd = () => { const R_ = typeof NET_ROUTE !== "undefined" ? NET_ROUTE : null; if (!R_ || !R_.path || !R_.path.length || destPoi()) return null;
    const x = S.dir === "S" ? R_.path[R_.path.length - 1] : R_.path[0], e = NET.edges[x[0]]; if (!e) return null;
    const nd = (S.dir === "S") === (x[1] > 0) ? e.to : e.from; return CK_NODE[nd] && td(destD()) >= L - 0.5 ? CK_NODE[nd] : null; };
  // (v4.35, L7-167, the user 29 Oct 2026 ~22:55) Hwy 348 km 45–80, Kaeo Phet Phloi – Chong Tako by the border: check the situation first
  const BORDER348 = { road: "348", k0: 45, k1: 80 };
  // (v4.43, line 7 round 39 · the coordinator for the user 30 Oct 2026) Hwy 366 km ~5.4–5.8 towards Hwy 1 (B43 against its line, edge km 5.45–5.85):
  // OSM maxweight=25 on that way's bridge (w293728116 w293728118; the other way none) — a card when the trip drives it that way, screen only
  const WT366 = { e: "B43a", d0: 5.45, d1: 5.85, fwd: false };
  const wtT = w => { const R_ = typeof NET_ROUTE !== "undefined" ? NET_ROUTE : null; if (!R_ || !R_.segs) return null;
    for (const g of R_.segs) { if (g.id !== w.e || ((S.dir === "S") === g.fwd) !== w.fwd) continue;
      const a = Math.max(w.d0, g.lo), b = Math.min(w.d1, g.hi); if (a > b) continue;
      const c = x => g.fwd ? g.off + (x - g.lo) : g.off + (g.hi - x), t0 = td(c(a)), t1 = td(c(b)); return [Math.min(t0, t1), Math.max(t0, t1)]; } return null; };
  function tripNotes(now = new Date()) {
    const out = [], m = now.getMonth(), dd = now.getDate();
    const fest = (m === 11 && dd >= 26) || (m === 0 && dd <= 5) ? "ปีใหม่" : m === 3 && dd >= 9 && dd <= 17 ? "สงกรานต์" : null;
    if (fest) BANS.forEach(b => { const s = stretchT(b.road, b.k0, b.k1); if (s && s[1] >= S.pos) out.push({ k: "ban", h: "ช่วง" + fest + " มักห้ามรถ 10 ล้อขึ้นไป", t: b.n + (fest === "สงกรานต์" ? " บางปีรถน้ำมันได้ยกเว้น" : "") + " ดูประกาศตำรวจหรือขออนุญาตก่อนออกรถ" }); });
    if (fest && vCls() !== "6w") { const s348 = stretchT(BAN348.road, BAN348.k0, BAN348.k1); if (s348 && s348[1] >= S.pos) out.push({ k: "ban", h: "ช่วง" + fest + " ทล.348 ห้าม 10 ล้อขึ้นไป", t: "กม. 71–83 เขาช่องตะโก ทั้งสองทิศ ดูประกาศตำรวจหรือขออนุญาตก่อนออกรถ" }); }  // (v4.35, L4-121) (line 6 round 31: the festival of the day, as the other ban cards — 2 + 3 lines at 360 px were 1 + 2)
    const g = stretchT(GAUR.road, GAUR.k0, GAUR.k1);
    if (g && g[1] >= S.pos && TCUM.length) {
      const a = Math.max(0, Math.min(NE - 1, Math.round(S.pos * 10))), hrs = t => TCUM[Math.max(a, Math.min(NE - 1, Math.round(t * 10)))] - TCUM[a];
      const hod = h => { const x = new Date(now.getTime() + h * 3600e3); return x.getHours() + x.getMinutes() / 60; };
      const h0 = hod(hrs(Math.max(g[0], S.pos))), h1 = hod(hrs(g[1])), dawn = h => h >= 3.5 && h <= 6.5;
      if (dawn(h0) || dawn(h1) || (h0 < 3.5 && h1 > 6.5)) out.push({ k: "gaur", h: "เช้ามืด ระวังกระทิงข้ามถนน", t: "ทล.304 วังน้ำเขียว ราวตี 4 ถึง 6 โมงเช้า เคยชนรถบรรทุก ชะลอความเร็ว" });
    }
    const el = stretchT(ELEPHANT.road, ELEPHANT.k0, ELEPHANT.k1);
    if (el && el[1] >= S.pos && TCUM.length) {
      const a = Math.max(0, Math.min(NE - 1, Math.round(S.pos * 10))), hrs = t => TCUM[Math.max(a, Math.min(NE - 1, Math.round(t * 10)))] - TCUM[a];
      const hod = h => { const x = new Date(now.getTime() + h * 3600e3); return x.getHours() + x.getMinutes() / 60; };
      const h0 = hod(hrs(Math.max(el[0], S.pos))), h1 = hod(hrs(el[1])), aft = h => h >= 13 && h <= 20;
      if (aft(h0) || aft(h1) || (h0 < 13 && h1 > 20)) out.push({ k: "elephant", h: "บ่ายถึงค่ำ ระวังช้างป่าข้ามถนน", t: "ทล.12 น้ำหนาว ช้างออกบ่อย กม. 409–413 เจอช้าง หยุดห่าง 30 เมตร ห้ามบีบแตร" });
    }
    const el7 = stretchT(ELEPHANT317.road, ELEPHANT317.k0, ELEPHANT317.k1);
    if (el7 && el7[1] >= S.pos && TCUM.length) {
      const a = Math.max(0, Math.min(NE - 1, Math.round(S.pos * 10))), hrs = t => TCUM[Math.max(a, Math.min(NE - 1, Math.round(t * 10)))] - TCUM[a];
      const hod = h => { const x = new Date(now.getTime() + h * 3600e3); return x.getHours() + x.getMinutes() / 60; };
      const h0 = hod(hrs(Math.max(el7[0], S.pos))), h1 = hod(hrs(el7[1])), nite = h => h >= 18 || h < 6;
      if (nite(h0) || nite(h1) || h1 < h0) out.push({ k: "elephant", h: "กลางคืน ระวังช้างป่าข้ามถนน", t: "ทล.317 สอยดาว–เขาแหลม กม. 44–91 ช้างออกหากินกลางคืน เจอช้าง หยุดห่าง 30 เมตร ห้ามบีบแตร" });
    }
    const sb = vCls() !== "6w" ? sbrT() : null;
    if (sb && sb[1] >= S.pos) out.push({ k: "ban", h: "สระบุรี ห้ามรถ 10 ล้อขึ้นไป", t: "ทล.1 กม. 103.7–106.5 ทล.2 กม. 0–4.5 และทางต่างระดับมิตรภาพ ให้ใช้ ทล.362 แทน (เส้น นครราชสีมา – วงแหวน 362 – หินกอง)" });
    // (v4.17 draft, line 5 rounds 7–8, L5-05) driving at night: the plan (no stops) puts the truck on the road between 22:00 and 06:00 —
    // trucks' crashes at those hours killed more often (Department of Highways 2565–2569 on the app's roads: 9.7% of crashes against 6.5%
    // by day, 41% of the deaths). On the trip card only, no sound, nothing while driving; the rest warning stays by hours driven
    if (TCUM.length) {
      const T = timeLeft(S.pos), late = h => { const x = new Date(now.getTime() + h * 3600e3).getHours(); return x >= 22 || x < 6; };
      let night = late(T);
      for (let h = 0; !night && h < T; h += 0.25) night = late(h);
      if (night) out.push({ k: "night", h: "ขับกลางคืน ง่วงง่าย", t: "ดึกถึงเช้ามืด เหตุรถบรรทุกรุนแรงกว่ากลางวัน ง่วงเมื่อไรจอดพักทันที" });
    }
    // (v4.17, user 22 Oct 2026 09:49 answer 4 "ข") the six Udon city places (no truck ban found on the way in: line 4 round 11, line 7 rounds 12-15)
    const dp = destPoi(); if (dp && dp.cn) out.push({ k: "city", h: "เข้าเมือง" + (!dp.town || dp.town === "อุดรธานี" ? "อุดร" : dp.town), t: "ในเมือง ดูป้ายห้ามรถบรรทุก" });
    // (v4.21, user 22 Oct 2026 21:30 answer 2 "ไม่รู้") a depot whose way in from the network is not checked (PTT Sao Hai: 12 km off Hwy 2 km 0)
    // (v4.28: user 25 Oct 2026 round 28 answer 2 "ก ไม่รู้ ใส่ไว้ก่อน") a checkpoint not known yet to take goods trucks (the 5th Friendship Bridge)
    if (dp && dp.ck) out.push({ k: "city", h: "ด่านเปิด 06–22 น.", t: "ยังไม่รู้ว่ารถบรรทุกสินค้าผ่านได้ ตรวจสอบก่อนไป" });
    const w366 = wtT(WT366); if (w366 && w366[1] >= S.pos) out.push({ k: "city", h: "สะพาน ทล.366 กม. ~5.4–5.8 (ไป ทล.1)", t: "แผนที่บอกรับไม่เกิน 25 ตัน · รถหนักเกินดูป้ายก่อนไป" });  // (v4.43)
    const ckN = ckEnd(); if (ckN) out.push({ k: "city", h: ckN[0], t: ckN[1] });  // (v4.35, line 7 round 34) Ban Khlong Luek
    const b348 = stretchT(BORDER348.road, BORDER348.k0, BORDER348.k1); if (b348 && b348[1] >= S.pos) out.push({ k: "city", h: "ทล.348 ช่วงแก้วเพชรพลอย–ช่องตะโก", t: "ใกล้ชายแดน ตรวจสอบสถานการณ์ก่อนไป" });  // (v4.35, L7-167, user 29 Oct 2026 ~22:55)
    if (dp && dp.nv) out.push({ k: "city", h: "ทางเข้าคลังยังไม่ตรวจ", t: "ช่วงสุดท้าย " + fmt0((((S.dir === "N" ? dp.N : dp.S) || dp.S || dp.N || {}).off || 0) / 1000) + " กม. ไม่อยู่ในแอป ดูป้ายเอง" });
    // (line 6 round 20, L6-178) the U-turn past a place across a divided road goes under the road (v4.24 draft: on the card's line under
    // the place, "ทางเข้าขวามือ ต้องกลับรถ · เข้าไป 500 ม. · จุดกลับรถแถวนี้ลอดใต้สะพาน สูง 2.5 ม. รถบรรทุกผ่านไม่ได้ หาที่กลับรถอื่น": 5 lines
    // at 360 px, the button 123 px tall): a note of its own at the top of the card, where "เข้าเมืองอุดร" is; the card's line as in v4.23
    const di = dp && dp[S.dir], ut = di && di.u && di.side === "R" && !di.st ? utPast(di) : null;
    if (ut) { const dt = ut.t - td(di.d), alt = ((COR.utAlt || {})[S.dir] || []).map(x => ({ n: x.n, t: td(x.d) })).filter(x => x.t > td(di.d) && x.t - td(di.d) <= 12).sort((a, b) => a.t - b.t)[0];
      out.push({ k: "city", h: "กลับรถใต้สะพานไม่ได้", t: (dt > 0.05 ? "ที่กลับรถเลยทางเข้า " + distText(dt) : "ที่กลับรถแถวทางเข้า") + (ut.x.h ? " สูง " + fmt(ut.x.h, 1) + " ม." : " เป็นทางลอด") + " รถบรรทุกลอดไม่ได้ "
        // (v4.24, line 7 round 24 L7-69) where it turns instead, when the data has it (Ubon's ring road: the roundabout at Dong U Phueng)
        + (alt ? "กลับที่" + alt.n + " เลยไปอีก " + distText(alt.t - td(di.d)) : "หาที่กลับรถอื่น") }); }
    // (v4.74) a car or a motorcycle: no truck ban, no note for trucks only
    return vtTruck() ? out : out.filter(n => n.k !== "ban" && !(n.k === "city" && /รถบรรทุก|รถหนัก/.test(n.h + n.t)));
  }

  // ---------- accidents ----------
  const TH_M = ["ม.ค.", "ก.พ.", "มี.ค.", "เม.ย.", "พ.ค.", "มิ.ย.", "ก.ค.", "ส.ค.", "ก.ย.", "ต.ค.", "พ.ย.", "ธ.ค."];
  function thDate(iso) { const p = String(iso).split("-"), y = +p[0] + 543; return p.length === 1 ? "ปี " + y : p.length === 2 ? TH_M[+p[1] - 1] + " " + y : (+p[2]) + " " + TH_M[+p[1] - 1] + " " + y; }
  let INC;
  const hasD = i => i.d !== null && i.d !== undefined;
  const incNear = (t, r) => INC.filter(i => hasD(i) && Math.abs(td(i.d) - t) <= r);
  const isTruck = i => (i.cats || [i.cat]).includes("truck");
  // accident clusters every 500 m, for the road view
  // places where the news put 5 or more crashes within 3 km (user, round 1: warn at every bend with frequent crashes);
  // the Pu Thon descent has its own warning, so it is left out here
  let PLACE_NAMES;
  // fixed: the Highway Office 10 (via THE STANDARD, 22 Mar 2018) named km 242+000 a downhill bend on a steep slope about 6 km long
  // (km 244.2–241.3; v3.0: official km → d 27.51–30.43)
  let OFFICIAL_HOT;
  // bends with frequent crashes in the Department of Highways' crash records, per direction (v3.1, line 5 round 3, recounted by line 1;
  // user, round 1: "เตือนทุกโค้งที่มีเหตุบ่อย เช่น 5 เหตุ ขึ้นไป"): 5 or more crashes on the bend in 2565–2569 in this direction, within
  // 150 m of it (data/hot_doh.json). A stretch that meets a news hotspot or Makrut Wan widens it instead of making a second warning
  let HOT_D;
  // (v4.17 draft, line 5 round 8, L5-03) a crash warning where half or more of the Department's crashes in it were on a wet road surface
  // (5 or more; data/net/hot_net.json and data/hot_doh.json "wet", team/line5-r8/wet_merge.py): the rain line moves up to the second line
  // and says why — the same warning, the same sound, one line in another place
  const WET_LINE = "ถนนเปียก เกิดเหตุบ่อย ช้าลงอีก", wetH = (n, w) => n > 0 && w >= 5 && w >= 0.5 * n;
  function hotspotsFor(dir) {
    const ds = INC.filter(hasD).map(i => i.d).sort((a, b) => a - b), win = [];
    for (let a = 0; a < ds.length; a++) { let b = a; while (b + 1 < ds.length && ds[b + 1] - ds[a] <= 3) b++; if (b - a + 1 >= 5) win.push([ds[a], ds[b]]); }
    const out = [];
    win.forEach(w => { const o = out.find(x => w[0] <= x[1] && w[1] >= x[0]); if (o) { o[0] = Math.min(o[0], w[0]); o[1] = Math.max(o[1], w[1]); } else out.push(w.slice()); });
    const zp = ZONES.find(z => z.id === "putorn");
    // windows are kept 0.2 km inside the stretch and padded back at the end (as the news windows are)
    const add = (f, doh) => {
      const mid = (f.d0 + f.d1) / 2, a = Math.min(f.d0 + 0.2, mid), b = Math.max(f.d1 - 0.2, mid), o = out.find(x => a <= x[1] + 0.2 && b >= x[0] - 0.2);
      if (o) { o[0] = Math.min(o[0], a); o[1] = Math.max(o[1], b); } else out.push([a, b]);
      if (doh) { const w = o || out[out.length - 1]; (w.doh = w.doh || []).push(f); }
    };
    OFFICIAL_HOT.forEach(f => add(f, false));
    (HOT_D[dir] || []).forEach(f => add(f, true));
    return out.filter(w => !(zp && w[0] <= zp.hot[1] && w[1] >= zp.hot[0])).sort((x, y) => x[0] - y[0]).map(w => {
      const inc = INC.filter(i => hasD(i) && i.d >= w[0] && i.d <= w[1]), mid = (w[0] + w[1]) / 2;
      const nm = PLACE_NAMES.filter(p => Math.abs(p.d - mid) <= 1.5).sort((a, b) => Math.abs(a.d - mid) - Math.abs(b.d - mid))[0];
      // (v4.19) one Department warning cut in two where a section is cut (Hwy 2 at Talat Khae): its two parts are one (the same km)
      const yrs = inc.map(i => +String(i.iso).slice(0, 4) + 543), doh = (w.doh || []).filter((f, i, a) => f.km0 === undefined || a.findIndex(g => g.km0 === f.km0 && g.km1 === f.km1 && g.kind === f.kind && g.n === f.n) === i);
      // bend: a bend in the Department's records (round 4 rule "ซ": also the wide bends of the 4-lane highways, which are not in the
      // app's curve list) · spot: only crash stretches on the plain road (user, 17 Oct 2026: "จุดที่ไม่ทางขึ้น-ลงเขา แต่มีเหตุบ่อยครั้งก็เตือน")
      return { d0: w[0] - 0.2, d1: w[1] + 0.2, n: inc.length, name: nm ? nm.n : null, y0: Math.min(...yrs), y1: Math.max(...yrs),
        dn: doh.reduce((s, f) => s + f.n, 0), dtr: doh.reduce((s, f) => s + (f.n_truck || 0), 0), dw: doh.reduce((s, f) => s + (f.wet || 0), 0),
        bend: doh.some(f => (f.kind || "bend") === "bend"), spot: doh.length > 0 && doh.every(f => f.kind === "spot"),
        // what the data says about a crash stretch on the plain road: pumps on the left in it, a junction at its end (line 5 round 5)
        x: [...new Set(doh.flatMap(f => f.x || []))], k: 1 };
    }).reduce((acc, h) => {
      // crash bends less than 2 km apart are one warning, said once (v4.3, user 17 Oct 2026 23:49 "yes" to line 6 L6-34: the same
      // sentence was spoken again 26–58 s later); named places (มะกรูดหวาน) and crash stretches on the plain road stay on their own
      const p = acc[acc.length - 1], bendy = x => x.bend || (!x.spot && CV[dir].some(c => c.d1 >= x.d0 && c.d0 <= x.d1));
      if (p && !p.name && !h.name && bendy(p) && bendy(h) && h.d0 - p.d1 < 2.0) {
        const inc = INC.filter(i => hasD(i) && i.d >= p.d0 && i.d <= h.d1), yrs = inc.map(i => +String(i.iso).slice(0, 4) + 543);
        Object.assign(p, { d1: Math.max(p.d1, h.d1), n: inc.length, y0: Math.min(...yrs), y1: Math.max(...yrs), dn: p.dn + h.dn, dtr: p.dtr + h.dtr, dw: p.dw + h.dw, bend: true, spot: false,
          x: [...new Set(p.x.concat(h.x))], k: p.k + h.k });
      } else acc.push(h);
      return acc;
    }, []);
  }
  let HOTSPOTS_BY;
  // traffic lights on the route (route km per direction: the lights on the nodes of that direction's own route; v4.1)
  let SIG_BY; const SIG_LOOK = 0.6, SIG_TURN = 15, SIG_FAR = 1.2;
  const hotspots = () => HOTSPOTS_BY[S.dir] || [];
  let INC_CL;

  // ---------- fuel & stations ----------
  const BIG_BRANDS = /ปตท|PTT|บางจาก|Bangchak|พีที|\bPT\b|เชลล์|Shell|เอสโซ่|Esso|คาลเท็กซ์|Caltex|ซัสโก้|Susco/i;
  let STA;
  let WGH = []; // (v4.33 draft, line 6 round 29) the Department's weigh stations on the route (src/net.js WEIGH): rows of "ข้างหน้า" only (map.js marks every road's)
  const FUELS = {
    diesel: { name: "ดีเซล", word: "น้ำมัน", unit: "ลิตร", u: "ล.", eff: 0.38 * 36, reserve: 0.15, win: 0.15, has: s => s.diesel },
    ngv: { name: "NGV", word: "แก๊ส", unit: "กิโลกรัม", u: "กก.", eff: 0.30 * 47, reserve: 0.25, win: 0.20, has: s => s.ngv },
    lpg: { name: "LPG", word: "แก๊ส", unit: "ลิตร", u: "ล.", eff: 0.30 * 25, reserve: 0.25, win: 0.20, has: s => s.lpg }
  };
  const fu = () => FUELS[S.fuel] || FUELS.diesel;
  const isGas = () => S.fuel !== "diesel";
  const tankKey = () => S.vid + ":" + S.fuel;
  function modelTank() {
    const v = curVeh(), c = CLS[vCls()];
    if (S.fuel === "diesel") return (v && v.tank_l) || c.tank;
    if (S.fuel === "ngv") return (v && v.gas_kg) || c.gas;
    return 200;
  }
  const tankSize = () => CFG.tank[tankKey()] || modelTank();
  const gaugeBars = () => CFG.bars || (curVeh() && curVeh().gauge_bars) || 8;
  function rateFor(load) { // km per litre (kg) on flat road, at the truck's top speed (user 22 Oct 2026 09:49 "6.ก")
    // (L8-13) half a load: halfway in litres per km (the rolling and the climbs go with the weight), from the two set or typed in
    if (load === "half") return 2 / (1 / rateFor("full") + 1 / rateFor("empty"));
    const c = CLS[vCls()], o = CFG.rate[S.fuel + ":" + load];
    return o || c.kmpl[S.fuel][load === "full" ? 1 : 0] * (drawbar() ? 0.8 : 1);
  }
  const rateFlat = () => rateFor(S.load);
  const massKg = () => { const m = drawbar() ? [15000, 47000] : CLS[vCls()].mass; return half() ? (m[0] + m[1]) / 2 : full() ? m[1] : m[0]; };
  const stSide = s => !s.side ? null : (S.dir === "S" ? s.side : (s.side === "L" ? "R" : "L"));
  const stT = s => td(s.d);
  const onRoute = s => s.d >= 0 && s.d <= L;
  const stName = s => s.name || s.brand || "ปั๊มไม่ทราบชื่อ";
  const shortName = s => stName(s).replace(/\s*\([^)]*\)/g, "").replace(/ปิโตรเลียม/g, "").replace(/\s+/g, " ").trim(); // the panel line (v3.1, L6-32)
  const sideText = s => stSide(s) === "L" ? "ฝั่งซ้าย" : stSide(s) === "R" ? "ฝั่งขวา ต้องกลับรถ" : "ไม่ทราบฝั่ง";

  // fuel level: FS.lv is the tank fraction at the start of the route (travel direction); the level here = start - use so far
  const FS = Object.assign({ lv: 0.6 }, readJSON("fuel2", {}));
  const saveFS = () => store.set("fuel2", JSON.stringify(FS));
  let FUSE = [];
  // (v4.17, line 8 rounds 1–2, L8-01 + L8-02) fuel every 100 m from what the truck does there (calculation; FM: line 8's assumptions, to be
  // confirmed). The flat rate (rateFor) holds at the truck's top speed vMax() (user 22 Oct 2026 09:49 "6.ก": a tanker at 60 counts as a dry
  // load at 80); a slower stretch (a town, a bend, a crawl) scales it by a truck's fuel per km at that speed (friction and fittings per hour +
  // rolling + air: c0/v + (crr·m·g + ½ρCdA·v²)/η, η 14.2 MJ per litre at the wheels — the shape only). Climbs and descents from the grade over
  // 500 m: the 100 m points carry ±2–3 m of SRTM noise and v4.16 counted every wiggle as climbing (13–53 % over the flat rate, Udon – Nong Khai
  // 53 %, more than the real hills); a descent gives back only what the truck need not brake away (net energy at the wheels, fuel cut on the
  // overrun, never below 0; the speed free to vary ±2.5 km/h over a crest) — nothing here touches the speed plan, the gears or the brakes.
  // Speeding up after a bend or a town costs ½mΔv²; each traffic light half a stop (80 % of the speed into the brakes, 45 s at idle)
  // (line 8 round 3, L8-18) a tractor's c0: 6 L/h crawling in a low gear (≤ 20 km/h, the engine turning fast for the speed), 2.5 L/h (its idle)
  // from 45 km/h in the top gears, in between on a line. With 6 at every speed 50.5 t on the flat came to 2.47–2.51 km/L at 45–65, 26–30 % worse
  // than Isuzu's GXZ 360 run of 2022 with a 40 ft container over 50 t (3.41–3.56 at 45–60 · line 7 round 18; a best case: a fuel-saving run,
  // mostly flat) — 2.5 gives 2.92–3.09 at 45–60 and 2.84 at 65, a driver 9–18 % short of that run; 40 t at 85 (round 1's European check) 30.7
  // L/100 km. The 6- and 10-wheeler keep theirs (no measured Thai figure yet)
  const FM = { "6w": [3.0, 1.5, 0.007, 4.5], "10w": [4.0, 2.0, 0.007, 5.5], tractor: [6.0, 2.5, 0.0065, 6.5, 2.5], pRed: 0.5, wait: 45, loss: 0.8, dv: 2.5 }; // [c0 L/h (≤ 20 km/h), idle L/h, crr, CdA m², c0 from 45 km/h]
  // (v4.17, line 8 round 2, L8-09 · user 22 Oct 2026 09:49 "8.ก เผื่อ 5% พอ") the plan counts 5 % more until the app has learnt this truck
  // from 3 fills to full (L8-03: FK, kept on the phone; none yet = 0 fills): the pumps, "วิ่งได้อีก" and the gauge follow the same line.
  // (line 3 round 13, P49) a learnt factor no lower than 0.85: the 15 % reserve has to cover a truck that burns more than the app thinks.
  // (line 8 round 2, L8-14 not taken: a loaded tractor keeps v4.16.1's count instead, oldUse below)
  // (line 8 round 3, L8-21) one record for each truck — the model (a truck of the driver's own: its class), the fuel, a drawbar trailer —
  // a factor learnt on one truck is not another's (a 0.85 from a thrifty truck would leave a thirsty one 15 % short). An older single
  // record ({k, n}) is the truck's that is set now
  const FKD = () => ({ k: 1, W: 0, n: 0, pred: 0, lit: 0, km: 0, ok: false, hist: [], rej: 0, gap: 0, at: null, part: 0, wind: 0 });
  const fkKey = () => S.vid + (S.vid === "custom" ? ":" + vCls() : "") + ":" + S.fuel + (drawbar() ? ":t" : "");
  const FKS = (o => o.v && typeof o.v === "object" ? o.v : "k" in o || "n" in o ? { [fkKey()]: o } : {})(readJSON("fuelk", {}));
  let FK, fkAt = null;
  // (line 8 round 4, L8-23) another truck set while the app is open: that record's last fix (FK.at) is not where the app was just now — the
  // straight line from it would be a gap that never was (litres added to that chain: its value pulled down); the next fix starts it again
  function fkSel() { const key = fkKey(); if (key === fkAt) return; const sw = fkAt !== null; fkAt = key; FK = FKS[key] = Object.assign(FKD(), FKS[key] || {}); if (sw) FK.at = null; }
  fkSel();
  const saveFK = () => store.set("fuelk", JSON.stringify({ v: FKS }));
  const fk = () => Math.max(0.85, Math.min(1.6, +FK.k || 1));
  const fkMargin = () => FK.n >= 3 ? 1 : 1.05;
  // (v4.17, line 1: user 22 Oct 2026 09:49 "7.ข" keep 3.1 and "8.ก เผื่อ 5% พอ") a loaded tractor keeps v4.16.1's count (the flat rate + every
  // metre climbed) + 5 %, as v4.17: with the L8-01 line, 3.1 and 5 % the last pump named was out of reach in 65 of 155 runs to dry of a tractor
  // that burns line 8's 2.47 (L8-14 asked 25 % more, which goes against "5 % พอ"). (line 8 round 3, L8-20) until the fills have taught the app this truck (3 fills to full, L8-03): from then
  // on the L8-01 line × what they taught, like every truck — the fills are learnt against the L8-01 line (FNEW) for every truck, v4.16.1's
  // count being 25–100 % over it, and more on some roads than others (the SRTM wiggles), it could not be learnt itself
  const oldUse = () => vCls() === "tractor" && full() && !(FK.n >= 3);
  const fkPlan = () => oldUse() ? 1.05 : fk() * fkMargin();
  let FNEW = [];
  function buildFuelUse() {
    FNEW = [0];
    const P = FM[vCls()] || FM["10w"], cTop = P[4] === undefined ? P[0] : P[4], cda = P[3] + (drawbar() ? 1.5 : 0), m = massKg(), eff = fu().eff * 1e6, rate = rateFlat();
    const c0 = v => (v <= 20 ? P[0] : v >= 45 ? cTop : P[0] + (v - 20) / 25 * (cTop - P[0])) + (drawbar() ? 0.5 : 0); // (L8-18) litres per hour
    const q = v => c0(v) / v + (P[2] * m * 9.81 + 0.58 * cda * (v / 3.6) ** 2) / 14.2e3, qr = q(vMax()); // litres per km (for the shape only)
    const ke = v => m * (v / 3.6) ** 2 / 2 / eff; // litres for the truck's speed
    const E = []; for (let i = 0; i < NE; i++) E.push(elevAtD(sd(i / 10)));
    const H = E.map((_, i) => { let s = 0, n = 0; for (let j = Math.max(0, i - 2); j <= Math.min(NE - 1, i + 2); j++) { s += E[j]; n++; } return s / n; });
    const add = new Float64Array(NE);
    ((COR.signals || {})[S.dir] || []).forEach(d => { const t = td(d); if (t < 0.05 || t > L - 0.05) return;
      const p = planAt0(Math.max(0, t - 0.15)), x = FM.pRed * (FM.loss * ke(p.kind === "tier" ? p.hi : p.v) + P[1] * FM.wait / 3600 * 13.68e6 / eff); // (v4.18: the plan as v4.17, P53/P60 are the sign's only)
      add[Math.min(NE - 1, Math.ceil(t * 10 - 1e-9))] += x; });
    let B = 0, vp = null;
    for (let i = 1; i < NE; i++) {
      const p = planAt0((i - 0.5) / 10), v = Math.max(3, p.kind === "tier" ? (p.lo + p.hi) / 2 : p.v); // (v4.18: as v4.17 — the fuel stops do not move for P53/P60)
      const D = 0.1 / rate * q(v) / qr + m * 9.81 * (H[i] - H[i - 1]) / eff + (vp === null ? 0 : ke(v) - ke(vp)), Bm = ke(v + FM.dv) - ke(Math.max(0, v - FM.dv));
      let use = 0; vp = v;
      if (D <= 0) B = Math.min(Bm, B - D); else { const x = Math.min(B, D); B -= x; use = D - x; }
      FNEW.push(FNEW[i - 1] + use + add[i]);
    }
    FUSE = FNEW;
    if (oldUse()) { const climb = m * 9.81 / eff; FUSE = [0];
      for (let i = 1; i < NE; i++) { const dh = elevAtD(sd(i / 10)) - elevAtD(sd((i - 1) / 10)); FUSE.push(FUSE[i - 1] + 0.1 / rate + Math.max(0, dh) * climb); } }
  }
  // (v4.17, line 8 rounds 1–2, L8-03) this truck's own fuel, learnt from the fills: a fill to full with its litres typed in gives the litres
  // put in since the last full fill (with the part fills typed in between) ÷ the litres the L8-01 line gave for what was driven since (fuelOdo
  // in drive.js, GPS only). A fill counts by its litres and older ones fade (× 0.8 a fill); the first leans to 1 (as 50 litres that agree);
  // one outside 0.6–1.6, or more than 25 % from the learnt value after 2 fills, is left out (a part fill not typed in; "บรรทุก" left on for the
  // way back empty). (line 3 round 13, P49) a fill that pulls the value down moves it half as far, and it stays 0.85–1.6: a wrong low value is
  // what can empty a tank, the 15 % reserve covers 0.85. Monte Carlo (line 8 round 1): within ±9 % for 9 trucks in 10 after 3 fills
  function learnFill(litres, toFull) {
    const x = +litres, has = isFinite(x) && x > 0 && x < 3000;
    if (!toFull) { if (has) FK.lit += x; else { FK.ok = false; FK.part = 1; } saveFK(); return null; } // a part fill not typed in: the next full fill starts again
    // (line 6 round 14, L6-134) what the toast says: the km and litres it learnt from, or why it did not ("first": no full fill before it to count
    // from; "short": too little driven since; a value far from the usual one: left out)
    // (line 8 round 4, L8-23) the km the GPS did not count (FK.gap, drive.js fuelOdo: the straight line from the last fix the app saw — the app
    // closed, a long gap off the route) at this chain's own litres per km; more than a quarter of the way: this fill is not learnt (a fill
    // learnt with 35 % of the way missing read 1.54 for a truck at 1.00, and after two of them the value stayed at 1.47 for good)
    // (line 8 round 6, L8-28) the straight line is short of the road where the road winds or comes back (surinptg-ubon out of the PTG depot,
    // into Surin and back out on 226: 3.7 of 10 km; the Huai Tong descent 0.47): the value read too high, the safe side, but the app said to
    // fill too early until later fills evened it out (a closure of 30 km out of the depot read 1.25 for a truck at 1.10). FK.wind (drive.js
    // fuelOdo): what the straight line missed where the route is known to be over 1.3 × as long between the two fixes; over 2 % of the way:
    // this fill is not learnt either ("GPS ขาดช่วงมาก"). The road itself is not counted instead: the truck may not have kept to the route
    // while the app was closed — a shorter way counted as the route's length reads the truck as burning less than it does (the side that
    // empties a tank, P49)
    const gap = Math.max(0, +FK.gap || 0), pred = FK.km > 0 ? FK.pred * (1 + gap / FK.km) : FK.pred, wind = Math.max(0, +FK.wind || 0);
    const gapOut = gap > 0.25 * (FK.km + gap) || wind > 0.02 * (FK.km + gap);
    let r = has && !FK.ok ? { why: FK.part ? "part" : "first" } : has && gapOut ? { why: "gap" } : has ? { why: "short" } : null; const was = oldUse();
    if (has && FK.ok && !gapOut && pred >= Math.max(20, 0.15 * tankSize())) {
      const act = FK.lit + x, ki = act / pred, far = FK.n >= 2 && Math.abs(ki - FK.k) / FK.k > 0.25;
      // (line 8 round 4, L8-24) "far from the usual" (over 25 % after 2 fills) could lock a wrong value in for good, every later fill left out:
      // 2 fills of a run back empty with "บรรทุก" left on taught 0.92, and a truck that burns 1.20 was then planned at 0.96 for ever (20 % short:
      // more than the 15 % reserve). A fill that says the truck burns MORE is never left out for being far (P49: a low value is what can empty
      // a tank; still 0.6–1.6); one that says LESS by over 25 % is left out unless the fill before said so too, within 10 % of it — then
      // it is taken (half the step, P49), and so are the next ones that agree
      const low = far && ki < FK.k, agree = low && FK.rej > 0 && Math.abs(ki - FK.rej) / FK.rej <= 0.1, off = ki < 0.6 || ki > 1.6 || (low && !agree);
      FK.rej = low ? ki : 0;
      if (!off) { if (!FK.n) FK.W = 50; FK.W = 0.8 * FK.W + pred; const step = pred / FK.W * (ki - FK.k); FK.k = Math.max(0.85, Math.min(1.6, FK.k + (step < 0 ? step / 2 : step))); FK.n++; }
      FK.hist = (FK.hist || []).concat([{ t: Date.now(), act: Math.round(act), pred: Math.round(pred), km: Math.round(FK.km), gap: Math.round(gap), ki: Math.round(ki * 1000) / 1000, used: !off }]).slice(-20);
      r = { ki, used: !off, km: FK.km + gap, act };
    }
    Object.assign(FK, { pred: 0, lit: 0, km: 0, gap: 0, ok: true, part: 0, wind: 0 }); saveFK();
    if (was !== oldUse()) buildFuelUse(); // (L8-20) the third fill: a loaded tractor moves onto the L8-01 line (the caller sets the level)
    return r;
  }
  const useBetween = (t0, t1) => { const a = Math.max(0, Math.min(NE - 1, Math.round(t0 * 10))), b = Math.max(0, Math.min(NE - 1, Math.round(t1 * 10))); return (FUSE[b] - FUSE[a]) * fkPlan(); };
  const useAt = t => { const x = Math.max(0, Math.min(NE - 1, t * 10)), i = Math.max(0, Math.min(NE - 2, Math.floor(x))); return FNEW[i] + (FNEW[Math.min(NE - 1, i + 1)] - FNEW[i]) * (x - i); };
  const useRaw = (t0, t1) => useAt(t1) - useAt(t0); // (L8-03) the L8-01 line's litres, before this truck's own factor (for learning it)
  const leftAt = t => tankSize() * FS.lv - useBetween(0, t);
  const fracNow = () => Math.max(0, Math.min(1, leftAt(S.pos) / tankSize()));
  function setLevelNow(frac) { FS.lv = (tankSize() * frac + useBetween(0, S.pos)) / tankSize(); saveFS(); try { G.fuelAnn = 0; G.fuelNear = false; } catch (e) { /* not driving yet */ } }
  function runsOutAt(t0, left) { const a = Math.max(0, Math.round(t0 * 10)), e = Math.min(NE - 1, Math.round(endT() * 10)), k = fkPlan(); for (let i = a; i <= e; i++) if ((FUSE[i] - FUSE[a]) * k >= left) return i / 10; return null; }
  // the last two pumps (big brands, on the road) before the tank reaches its reserve; earlier pumps are not mentioned
  // (v4.74, user 29 Nov 2026 13:44 "ตัดเรื่องการคำนวนน้ำมันออกทั้งหมด") no fuel plan: no pump to fill at, no level, no warning, no row
  const NOFUEL = true;
  function fuelPlan(t) {
    if (NOFUEL) return { cap: 1, start: 1, reserve: 0, left: 1, out: null, resAt: null, stops: [], ahead: [], pick: null, late: [] };
    const cap = tankSize(), start = cap * FS.lv, reserve = cap * fu().reserve;
    const left = start - useBetween(0, t);
    const out = runsOutAt(t, Math.max(0, left)), resAt = runsOutAt(t, Math.max(0, left - reserve));
    // only pumps on the left in the direction of travel: a truck does not cross over and U-turn for fuel (user, round 1)
    const all = STA.filter(s => s.kind === "fuel" && fu().has(s) && onRoute(s) && stSide(s) === "L").map(s => ({ s, t: stT(s) })).filter(o => o.t <= endT() + 0.2).sort((a, b) => a.t - b.t);
    // (v4.17, line 8 rounds 1–2, L8-06) pumps less than 300 m from the first of them are one place — the same pump twice (Kabin Buri
    // 107.2 / 107.26; a node and an area in OSM: 24 pairs of one brand 0–170 m apart) or two side by side: "the last two" were one place in
    // 24 of 290 cases and the earlier chance was lost. A diesel truck's place is named by a pump without LPG/NGV in its name when there is one
    // (line 8 round 5, L8-27) and a pump of P.O. Oil (grp: the user's company, 22 Oct 2026 15:54) names its place when it is one: at Ta Chan on
    // Hwy 2 towards Korat its pump (OSM diesel=yes) is 170 m past a PTT node OSM tags LPG only, and that node named the place on 12 ways
    const gas = o => S.fuel === "diesel" && /LPG|NGV|แก๊ส/i.test(stName(o.s)), rank = o => (gas(o) ? 0 : 2) + (o.s.grp ? 1 : 0), pumps = [];
    all.forEach(o => { const g = pumps[pumps.length - 1]; if (g && o.t - g.t0 < 0.3) { if (rank(o) > rank(g)) { g.s = o.s; g.t = o.t; } } else pumps.push({ s: o.s, t: o.t, t0: o.t }); });
    let stops = [], late = [];
    if (resAt !== null) {
      // only pumps not yet passed (v4.1, line 6 L6-36: set below the reserve, the last two pumps were the ones behind the truck, and the
      // one just passed was announced as the place to fill); none before the reserve point: the next pump ahead (fl-)
      if (left > reserve) stops = pumps.filter(o => o.t <= resAt && o.t >= t - 0.05).slice(-2);
      // (line 8 round 4, L8-22) the reserve reached at the last pump before it — the level goes by 100 m steps, so up to 50 m before or
      // after the pump: that pump stays the one named ("ปั๊มสุดท้ายก่อนใกล้หมด") until the truck is past it, and is not named a second
      // time as "ใกล้หมด เติมที่" (fl-: a second banner for the pump the truck is at, spoken too if fewer than 2 were · 10-wheeler with a trailer
      // Korat – Surin towards Korat, 3 bars, n8120938123 d 100.29), nor does its banner go 40–50 m before the pump (3 runs of 1,792: Ban Phai –
      // Lom Sak, 2 bars, n375683430 d 44.09, gone at 44.05). Only a pump within 50 m of here can be one (the reserve point is
      // at most 50 m ahead once the level is down to it); none: as before
      else if (start > reserve) { const near = pumps.filter(o => o.t >= t - 0.05 && o.t <= t + 0.06), r0 = near.length ? runsOutAt(0, start - reserve) : null;
        if (r0 !== null) stops = near.filter(o => o.t <= r0).slice(-1); }
      // (v4.16.1, user 22 Oct 2026 09:55: "ถ้าวิ่งได้ 100 กิโลแล้วหมด ให้เตือนแค่ 2 ปั้มสุดท้ายก่อนน้ำมันหมดพอ ตอนนี้เตือนทุกปั้มตั้งแต่ใกล้หมด
      // เตือนเป็น 30-40 ปั้ม") below the reserve already, or no pump before it: the last two pumps before the tank is down to 5 % (the user's
      // margin, answer 8), or before the end of the route if it gets there — not the next pump, then the next, at every pump. Both of
      // those passed too: the last two before it runs dry; then "จะหมด" (fout) only when no pump is left before that
      if (!stops.length) {
        const m5 = cap * 0.05, dry = left > m5 ? runsOutAt(t, left - m5) : null, lim = left <= m5 ? null : dry !== null ? dry : out !== null ? out : endT() + 0.2;
        if (lim !== null) late = pumps.filter(o => o.t >= t - 0.05 && o.t <= lim).slice(-2);
        if (!late.length && out !== null) late = pumps.filter(o => o.t >= t - 0.05 && o.t <= out).slice(-2);
      }
    }
    const ahead = stops.filter(o => o.t >= t - 0.05);
    return { cap, start, reserve, left, out, resAt, stops, ahead, pick: ahead[0] || null, late };
  }
  const fuelLevel = t => { const p = fuelPlan(t); return p.left <= p.reserve ? "danger" : p.stops.length || p.late.length ? "warn" : "ok"; };
  const rangeKm = (left, load) => Math.max(0, left) * rateFor(load || S.load) / fkPlan(); // (L8-09) with the same 5 % as the plan

  // ---------- texts for the descents (line 3, round 2; sources checked by line 1) ----------
  // exhaust brake / retarder only on a dry road: Jacobs Exhaust Brake manual "Never operate ... on wet or icy road surfaces", NY CDL 2.3.4;
  // wet: slower, and off as soon as the wheels slip or the tail swings (Jacobs Engine Brake manual, SGI) — this does not contradict Isuzu's
  // "use it in the rain" either. Empty tractor or empty trailer on a wet road: no engine brake (Jacobs Engine Brake manual)
  const combo = () => vehType() !== "rigid";
  const T = {
    dryBrake: "ถนนแห้ง เปิดเบรกไอเสีย/รีทาร์เดอร์",
    rain: () => combo() && !full() ? "รถเปล่า ฝนตก ปิดเบรกไอเสีย ช้าลงอีก" : "ฝนตก ช้าลงอีก ล้อลื่น ท้ายส่าย ปิดเบรกไอเสีย",
    spells: rg => "ถึง " + rg[1] + " เบรกให้ช้าชัด เหลือ " + rg[0] + " ปล่อย ห้ามย้ำถี่", // CDL 5.4.6; shorter wording so it stays on one line (line 3)
    spellsWide: "ถึงความเร็วที่เลือก เบรกลด 8 ปล่อย ห้ามย้ำถี่", laneWide: "ลงช้าอยู่ซ้ายสุด เร็วขึ้นใช้เลนถัดไป",
    ramp: "เบรกไม่อยู่ เข้าทางหนีภัย กม. 211, 210 ซ้าย",
    // trailer hand valve: test only, never to slow down or park (Georgia DDS 6.2, Ontario air brake handbook); a swinging trailer: release (GA 6.1.5)
    noHandValve: "รถพ่วง ห้ามใช้เบรกมือหางชะลอรถ", swing: "หางปัด ปล่อยเบรก ห้ามดึงเบรกมือหาง", parkHandValve: "หัวลาก ห้ามใช้เบรกมือหางจอดรถ",
    emptyCombo: "รถพ่วงเปล่า เบรกไกลกว่า ล้อล็อกง่าย" // GA 6.1.3
  };

  // ---------- alerts: short title + one line on screen, a short spoken sentence, details on tap ----------
  let ALERTS = [];
  // (v4.69) Bangkok's time-ban zone on the trip: where it goes in, the hours for this truck and whether the clock is in them (buildAlerts)
  let TZE = null;
  // the traffic police's hours (weekdays; public holidays free): 6 wheels 06–09 16–20 · 10 wheels+ 06–10 15–21 · fuel or gas, trailers and
  // semi-trailers 06–22 Monday to Saturday (the sources disagree on trailers: the longer hours kept — a warning, not a plan)
  const tzHours = () => liquid() || drawbar() || vCls() === "tractor" ? { r: [[6, 22]], days: [1, 2, 3, 4, 5, 6], txt: "06–22 น. จ.–ส." }
    : vCls() === "6w" ? { r: [[6, 9], [16, 20]], days: [1, 2, 3, 4, 5], txt: "06–09 16–20 น. จ.–ศ." } : { r: [[6, 10], [15, 21]], days: [1, 2, 3, 4, 5], txt: "06–10 15–21 น. จ.–ศ." };
  const tzOn = (h, d) => { const x = d.getHours() + d.getMinutes() / 60; return h.days.includes(d.getDay()) && h.r.some(([a, b]) => x >= a && x < b); };
  // (v4.74, user 29 Nov 2026 13:44 "เพิ่มจุดแวะพักได้ แบบเลือกจุดหมายได้มากกว่าปลายทางอย่างเดียว" · "ถ้าเลือกรถหนัก ต้องเพิ่มจุดจุดแวะที่เป็นด่านชั่ง
  // น้ำหนักทุกด่านที่อยู่ทางที่ผ่านไปด้วย") the stops of this trip in trip km: those picked in "ไปไหน" (the plan's stops: the path's element k and
  // the section's km d where each leg ends, null at a town's node) and, for a loaded truck, every weigh station of this way (and one whose
  // way is not sure: read off its sign)
  function planStops() {
    const P = COR.route && COR.route.plan, sg = (window.NET_ROUTE && window.NET_ROUTE.segs) || [];
    return ((P && P.stops) || []).map((x, i) => { const s = sg[x.k]; if (!s) return null;
      const d = x.d == null ? s.end : s.fwd ? s.off + (x.d - s.lo) : s.off + (s.hi - x.d);
      return { n: x.n, key: x.key, t: td(d), id: "st" + i }; }).filter(Boolean);
  }
  // (v4.76, user 5 Dec 2026 18:47 "แก้ไขเพิ่มหรอลดก็ไม่ได้") the stops the driver took off in "จุดแวะ" ("ไม่แวะ"): a weigh station "wg<id>", the
  // fuel stop "uf<id>" — kept in this phone for every trip until put back; all: with them (off: true), for the list
  const stopOff = () => { try { const v = JSON.parse(localStorage.getItem("rt304_stopOff") || "[]"); return Array.isArray(v) ? v.filter(x => typeof x === "string") : []; } catch (e) { return []; } };
  function stopOffSet(id, off) { const l = stopOff().filter(x => x !== id); if (off) l.push(id); try { localStorage.setItem("rt304_stopOff", JSON.stringify(l)); } catch (e) { /* the list as it was */ } }
  function weighStops(all) {
    if (!(vtTruck() && full())) return [];
    const off = stopOff();
    return WGH.filter(w => w.d >= 0 && w.d <= L && (w.nc || w.leg === S.dir)).map(w => ({ n: "ด่านชั่ง " + w.n, t: td(w.d), id: "wg" + w.id, wg: true, nc: !!w.nc, off: off.includes("wg" + w.id) })).filter(x => all || !x.off);
  }
  // (v4.75, user 3 Dec 2026 18:16 "จุดนี้คือจุดที่ต้องแวะเติมน้ำมันทุกครั้งที่ผ่าน" + a pin: 62สเตชั่น สาขาปักธงชัย, 14.6318878,102.0082491) a
  // truck's stop every time its way passes it, loaded or empty: Hwy 304, section D (ปักธงชัย -> กบินทร์บุรี) 10.901 km from ptc, 40 m off the
  // road on its west side: F (going south) the pump is on the right, across the road; B (north, to Korat) on the left
  // (v4.76) p: its place in "ไปไหน" (a trip to it ends there: no stop of its own at the end)
  const USTOP = [{ id: "62ptc", e: "D", d: 10.901, n: "62สเตชั่น ปักธงชัย", s: "62สเตชั่น", F: "R", B: "L", p: "p:x-62ptc" }];
  function fuelStops(all) {
    if (!vtTruck()) return [];
    const sg = (window.NET_ROUTE && window.NET_ROUTE.segs) || [], out = [], off = stopOff(), to = COR.route && COR.route.plan ? COR.route.plan.to : "";
    USTOP.forEach(u => sg.forEach(s => { if (s.id !== u.e || u.d < s.lo - 1e-6 || u.d > s.hi + 1e-6) return;
      const side = (s.fwd === (S.dir === "S")) ? u.F : u.B, t = td(s.fwd ? s.off + (u.d - s.lo) : s.off + (s.hi - u.d));
      if (to === u.p && Math.abs(endT() - t) < 0.5) return;
      out.push({ n: "เติมน้ำมัน " + u.n, s: u.s, t, id: "uf" + u.id, uf: true, side, off: off.includes("uf" + u.id) }); }));
    return out.filter(x => all || !x.off);
  }
  const tripStops = all => planStops().concat(weighStops(all), fuelStops(all)).filter(x => x.t >= 0 && x.t <= endT() + 0.02).sort((a, b) => a.t - b.t);
  const nextTripStop = t => tripStops().find(x => x.t >= t - 0.02) || null;
  function buildAlerts() {
    VIN.clear(); PW.clear(); RXW = null; // the plan may have changed (route, way, truck, load)
    const A = [], g = gearLabel(), gs = lowGearSay();
    const dohYears = "ปี " + HOT_D.years[0] + "–" + HOT_D.years[1];
    // crash stretches on a steep descent (line 5, round 4: Hwy 2 km 38→36 towards Saraburi, 84 crashes, 77% trucks): not a banner of
    // their own (it would sit on top of the descent banner and be spoken twice in 2.5 km) but joined to the descent: the count first
    // on the sheet, "เกิดเหตุบ่อย" in the sentence before the descent, and the danger banner kept on to the foot of the stretch
    const DZ = ((HOT_D.dz || {})[S.dir] || []).map(z => ({ z, a: Math.min(td(z.d0), td(z.d1)), b: Math.max(td(z.d0), td(z.d1)), used: false }));
    // crashes under a steep climb (line 5 round 5: Hwy 2 km 36.4–37.5 towards Korat, 25 crashes, 17 with trucks): the count on the climb sheet
    const CZ = ((HOT_D.cz || {})[S.dir] || []).map(z => ({ z, a: Math.min(td(z.d0), td(z.d1)), b: Math.max(td(z.d0), td(z.d1)) }));
    // no lane changes (v4.1, line 7 round 4: the Nakhon Ratchasima traffic officer's order in the Royal Gazette, 18 Nov 2568 — Hwy 2
    // km 35+770–39+800 at Noen Klang Dong: towards Saraburi no lane change at all, towards Korat not into the rightmost lane). The user's
    // lane by speed on the descent (20:46) is kept, but the lane is picked before the zone starts
    const NL = ((COR.nolane || {})[S.dir] || []).map(z => ({ z, a: Math.min(td(z.d0), td(z.d1)), b: Math.max(td(z.d0), td(z.d1)) }));
    const kmT = t => { const k = kmAt(t); return k === null ? "" : "กม. " + fmt(k, 1); };
    // the km of a zone's start or end, rounded outwards (v4.2, line 4 round 4: the zone ends at km 35+770, "ถึง กม. 35.8" ended 30 m early;
    // going towards Saraburi the km count down, so the end is 35.7 and the start 39.8)
    const kmZ = (t, end) => { const k = kmAt(t); if (k === null) return ""; const a = kmAt(Math.max(0, t - 0.05)), b = kmAt(Math.min(L, t + 0.05));
      const up = a !== null && b !== null && b > a; const ceil = end ? up : !up;
      return "กม. " + fmt((ceil ? Math.ceil(k * 10 - 0.06) : Math.floor(k * 10 + 0.06)) / 10, 1); }; // 6 m slack for the km <-> route km round trip
    RUNS.forEach((r, i) => {
      if (r.tier !== "steep") return; // only the steep ones need a warning; moderate grades just follow the speed sign
      const z = r.zone && r.zone.short ? " " + r.zone.short : "", rg = rangeOf(r), sp = rangeText(rg), steep = r.tier === "steep", putorn = r.zone && r.zone.id === "putorn";
      const gear = plateOf(r), gSay = gear ? " เกียร์ " + gs : "";
      // before a steep descent: 2.5 km as it was (option ก — line 3 round 4 offers ข 1.6 km; the user's "ค่อยๆ ลดทีละเกียร์" decides, asked
      // at the end of round 5). Noen Klang Dong towards Saraburi needs at least 2.1 km to pick the lane before the no-lane-change zone
      const lead = steep ? BRK.descent : 1.2;
      if (r.sign < 0) {
        const name = (steep ? "ลงเขาชัน" : "ลงเขายาว") + z;
        const dz = !putorn && DZ.find(x => !x.used && x.a <= r.t1 && x.b >= r.t0);
        if (dz) dz.used = true;
        // no check-in stop before the descent (Hwy 2): what can be checked while moving — the air gauge and the warning light (v4.1, line 3
        // round 3: CDOT "check brake function ... before descending", RI 5.4.7, MTO)
        // a crash stretch in the 2.5 km before the descent (line 5 round 5: Hwy 2 km 38.9–40.6 towards Saraburi, 47 crashes): its count on
        // this sheet, in place of the last line when the sheet would pass 6 lines
        const preN = dz && dz.z.pre ? "กรมทางหลวง: " + dz.z.pre.n + " เหตุ ช่วงก่อนลงเขา" : null;
        const nl = !putorn && NL.find(x => x.z.rule === "all" && x.a <= r.t1 && x.b >= r.t0);
        let pre = [putorn ? "จุดลงเวลา กม. 214 ซ้าย เช็กเบรก ยาง เกจลม" : null, "ลดตามป้ายทีละ 10 กม./ชม. ลดทีละเกียร์", "ให้ถึง " + sp + " กม./ชม." + (gear ? " " + g : "") + " ก่อนเริ่มลงเขา", putorn ? null : "ดูเกจลมเต็ม ไฟเตือนไม่ติด ก่อนถึงทางลง", preN, T.dryBrake, T.rain(), "เว้นระยะคันหน้าให้มากกว่าปกติ"].filter(Boolean).slice(0, 6);
        if (nl) { // [line, rank]: the lane is picked before the zone; at most 6 lines, the order on the sheet as written
          const P6 = [["ลดตามป้ายทีละ 10 กม./ชม. ลดทีละเกียร์", 3], ["ให้ถึง " + sp + " กม./ชม." + (gear ? " " + g : "") + " ก่อนเริ่มลงเขา", 1], ["เลือกเลนก่อน " + kmZ(nl.a, false) + " แล้วห้ามเปลี่ยนเลน", 2],
            [r.wide ? "ช้าอยู่ซ้ายสุด เร็วขึ้นเลนถัดไป" : "อยู่ช่องซ้ายสุด", 5], ["ดูเกจลมเต็ม ไฟเตือนไม่ติด ก่อนถึงทางลง", 6], preN ? [preN, 7] : null, [T.dryBrake, 4], [T.rain(), 8], ["เว้นระยะคันหน้าให้มากกว่าปกติ", 9]].filter(Boolean);
          const cut6 = P6.map(x => x[1]).sort((a, b) => a - b)[Math.min(6, P6.length) - 1];
          pre = P6.filter(x => x[1] <= cut6).map(x => x[0]);
        }
        // Pu Thon: the speed sign before the check-in stop starts stepping down earlier than 2.5 km before the stop (line 3 round 4: 0.4 km
        // before the banner explained it), so the banner starts with it
        const prv = putorn && r.split && RUNS[i - 1] && RUNS[i - 1].pre ? RUNS[i - 1] : null, at0 = prv ? Math.min(r.t0 - lead, tierStart(prv) - rampLen(prv)) : r.t0 - lead;
        A.push({ id: "r" + i + "p", at: at0, until: r.t0, target: r.t0, level: "warn", icon: "down", title: name, head: steep ? "ลงเขาชัน" : "ลงเขายาว", line: "ลดความเร็วตามป้าย ลดทีละเกียร์",
          steps: pre,
          // spoken (v3.1, line 6 L6-27: about 4 s): with a check-in stop the speed comes from the sign (10–20 to the stop, then 5–10)
          say: (steep ? "ลงเขาชัน" : "ลงเขายาว") + (dz ? " เกิดเหตุบ่อย" : "") + (nl ? " ลดทีละเกียร์ ให้เหลือ " + sp + " เลือกเลนตอนนี้" : " ค่อยๆ ลดทีละเกียร์" + (putorn ? ". แวะเช็กเบรกจุดลงเวลา" : " ให้เหลือ " + sp)) });
        // 500 m before the Pu Thon check-in stop, once more where to pull in (user, 17 Oct 2026: yes to line 6 L6-27 option ข). v4.7: at
        // 500 m as the sentence the user said yes to ("อีก 500 ม. จุดลงเวลาซ้ายมือ แวะเช็กเบรก"; user 18 Oct 05:30 "ก", line 3 round 5 P7):
        // v4.3-v4.6 took the pump lead at the speed coming in (10-20 there: 200-250 m)
        if (putorn && r.split) A.push({ id: "chk", at: r.t0 - Math.max(0.5, vIn(r.t0, LEAD.pump).lead), until: r.t0, target: r.t0, level: "warn", icon: "rest", title: "จุดลงเวลา ซ้ายมือ", head: "จุดลงเวลา", line: "แวะเช็กเบรก ยาง เกจลม", steps: pre, say: "จุดลงเวลาซ้ายมือ แวะเช็กเบรก" });
        let down;
        if (putorn) down = [T.spells(rg), "ลมเบรกตก/ไฟเตือนติด รีบจอดที่ปลอดภัย", "ห้ามปลดเกียร์ว่างไหลลงเขา", T.ramp, "อย่าลังเล ชิดซ้ายไว้ เข้าตรง ล้อตรง", liquid() ? "เบรกให้เสร็จก่อนโค้ง น้ำมันในถังดันรถ" : null].filter(Boolean).concat(combo() ? [T.swing] : []).slice(0, 6);
        else {
          // a descent with no escape ramp (v4.1, line 3 round 3): keep to the left lane all the way down (Land Traffic Act s.35, line 4);
          // brakes gone: the least hazardous way out, a side road that is level or goes uphill (Georgia CDL 2.17.3, opened by line 1).
          // At most 6 lines: [line, rank] — when there are more, the highest ranks go first; the order on the sheet stays as written
          const L6 = [dz ? ["กรมทางหลวง: " + dz.z.n + " เหตุ " + dohYears, 5] : null, dz && dz.z.n_truck >= dz.z.n / 2 ? ["ส่วนใหญ่เป็นรถบรรทุกขาลง", 9] : null,
            // a wide range: brake in spells from the speed the driver picked, about 5 mph (8 km/h) down, then release (Georgia CDL 2.16.4);
            // slow in the left lane, faster one lane out (user, 17 Oct 2026)
            [r.wide || r.open ? T.spellsWide : T.spells(rg), 1], ["ลมเบรกตก/ไฟเตือนติด รีบจอดที่ปลอดภัย", 2], ["ห้ามปลดเกียร์ว่างไหลลงเขา", 4],
            nl ? ["ห้ามเปลี่ยนเลน ถึง " + kmZ(nl.b, true), 2.5] : [r.wide ? T.laneWide : r.open ? "อยู่ช่องซ้ายสุด ห้ามแซง ตลอดทางลง" : "อยู่ช่องซ้ายสุด ตลอดทางลง", 7], // (P58: 5 and 30 mixed on a 1+1 road)
            ["เบรกไม่อยู่ รีบหาทางข้างที่ราบหรือขึ้นเนิน", 3], liquid() ? ["เบรกให้เสร็จก่อนโค้ง น้ำมันในถังดันรถ", 8] : null, combo() ? [T.swing, 6] : null].filter(Boolean);
          const cut = L6.map(x => x[1]).sort((a, b) => a - b)[Math.min(6, L6.length) - 1];
          down = L6.filter(x => x[1] <= cut).map(x => x[0]);
        }
        let r1 = dz ? Math.max(r.t1, dz.b) : r.t1;
        if (nl && nl.b > r1 && nl.b - r1 <= 0.5) r1 = nl.b; // v4.2 (line 4 round 4): the banner ended 150 m before the zone
        A.push({ id: "r" + i + "n", at: r.t0, until: r1, end: r1, level: steep ? "danger" : "warn", icon: "down", title: "กำลัง" + name, head: steep ? "ลงเขาชัน" : "ลงเขายาว", line: steep ? "ห้ามเปลี่ยนเกียร์ ห้ามเหยียบเบรกค้าง" : "คุมความเร็ว " + sp + " กม./ชม.",
          // brake in spells (CDL 5.4.6): firm enough to slow clearly, release at the low end, never fan; low air: stop safely (CDL 5.4.7, Ontario MTO);
          // runaway: straight into the ramp, wheels straight (Colorado DOT) — line 3, round 1
          steps: down.slice(0, 6),
          // (v4.17 draft, L5-15) open: no lane, no "ถึง 30 เบรกให้เหลือ 5" (the wide range is braked in spells from the speed picked) — wording for lines 3 and 6
          say: nl ? "ลงเขา ห้ามเปลี่ยนเกียร์ ห้ามเปลี่ยนเลน" : r.wide && !putorn ? "ลงเขา ห้ามเปลี่ยนเกียร์. " + T.laneWide : r.open ? "ลงเขา ห้ามเปลี่ยนเกียร์ คุมไม่เกิน " + rg[1] : "ลงเขา คงความเร็ว " + sp + (gear ? " ใช้เกียร์" + gs : "") + ". ห้ามเปลี่ยนเกียร์ ถึง " + rg[1] + " เบรกให้เหลือ " + rg[0] });
        // past the descent there is no panel any more (v2.8, user: only dangerous road and fuel on the panel): the brake check
        // (afterSteps) opens by itself when the truck parks within 10 km of the foot (drive.js afterStop)
      } else {
        const name = (steep ? "ขึ้นเขาชัน" : "ขึ้นเนินยาว") + z, cz = CZ.find(x => x.a <= r.t1 && x.b >= r.t0), nlu = NL.find(x => x.a <= r.t1 && x.b >= r.t0);
        // a climb: the decision distance (v4.3, line 3 round 4: 2.5 km → about 400 m at 80); a no-lane-change zone that starts before the
        // climb: the banner starts 200 m before the zone (Noen Klang Dong towards Korat)
        let cl = vIn(r.t0, LEAD.climb).lead; if (nlu && nlu.a < r.t0) cl = Math.max(cl, r.t0 - nlu.a + 0.2);
        A.push({ id: "r" + i + "p", at: r.t0 - cl, until: r.t0 + 0.3, target: r.t0, level: "warn", icon: "up", title: name, head: steep ? "ขึ้นเขาชัน" : "ขึ้นเนินยาว", line: "ลดทีละเกียร์ตามความเร็วที่ตก",
          steps: ["ขึ้นด้วยความเร็วที่มี ลดทีละเกียร์ก่อนรอบตก", gear ? "ช่วงชันที่สุดใช้" + g + " " + sp + " กม./ชม." : "ช่วงชันใช้ " + sp + " กม./ชม.", "ถ้ารถหยุดกลางเนิน ดึงเบรกมือก่อนออกตัวใหม่",
            nlu && nlu.a > r.t0 - cl - 0.05 ? (nlu.z.rule === "all" ? "ห้ามเปลี่ยนเลน ตั้งแต่ " : "ห้ามเข้าช่องขวาสุด ตั้งแต่ ") + kmZ(nlu.a, false) : null].filter(Boolean), say: name + " ลดทีละเกียร์ตามความเร็วที่ตก" }); // the gear number is on the gear plate
        A.push({ id: "r" + i + "n", at: r.t0, until: r.t1, end: r.t1, level: "warn", icon: "up", title: "กำลัง" + name, head: steep ? "ขึ้นเขาชัน" : "ขึ้นเนินยาว", line: "ใช้ช่องซ้ายสุด ดูความร้อนเครื่อง", // trucks in the leftmost lane: Land Traffic Act s.35; signal left before pulling over: s.36; hazard lights when stopped (PRD/DLT advice) — line 4 + check
          steps: [cz ? "กรมทางหลวง: " + cz.z.n + " เหตุ " + dohYears : null, "อยู่ช่องซ้าย ปล่อยรถเล็กแซง", nlu ? (nlu.z.rule === "all" ? "ห้ามเปลี่ยนเลน ถึง " : "ห้ามเข้าช่องขวาสุด ถึง ") + kmZ(nlu.b, true) : null, "เครื่องร้อนจัด จอดไหล่ทางกว้าง เปิดไฟฉุกเฉิน", putorn ? "ระวังรถขาลงเสียหลักข้ามมา" : null].filter(Boolean), say: (steep ? "ขึ้นเขาชัน" : "ขึ้นเนินยาว") + " ใช้ช่องซ้ายสุด ดูความร้อนเครื่อง" });
      }
    });
    // (v4.18, line 3 rounds 14–15 P59 · line 6 round 12 L6-116 ก) a steep stretch's "before" warning (r<i>p) that would start while an earlier
    // steep stretch's banner is still up (Hwy 12: 0.2–0.8 km after it, "อีก 2.5 กม. ลงเขาชัน…" said over "ขึ้นเขาชัน ใช้ช่องซ้ายสุด…"): it starts
    // when that banner ends, and is dropped when the sign from there to the crawl never goes over the crawl's top + 10 (the truck is at the
    // crawl speed already; the descent's own banner "ลงเขา คงความเร็ว…" comes at its top) or when less than 50 m are left; a climb less than
    // 500 m on is dropped (its own banner came 18 s after "อีก 300 ม. ขึ้นเขาชัน…"). Hwy 12's three routes both ways, a loaded rigid truck:
    // 34 dropped, 3 later (1.8 km before the descent); nowhere else. A.p59 = the ones dropped (id, target, at, say: tests)
    { let upTo = -Infinity; const drop = [];
      RUNS.forEach((r, i) => { if (r.tier !== "steep") return; const p = A.find(a => a.id === "r" + i + "p"), n = A.find(a => a.id === "r" + i + "n");
        // (never one that says or lists crashes, a lane rule or the check-in stop: "เกิดเหตุบ่อย" before a crash stretch, "เลือกเลนตอนนี้"
        // before Noen Klang Dong, "ห้ามเข้าช่องขวาสุด ตั้งแต่ …" — those stay as they are)
        const keep = p && (/เหตุ|เลน|ช่องขวา|จุดลงเวลา/.test([p.say, p.title].concat(p.steps || []).join(" ")) || (r.zone && r.zone.id === "putorn"));
        if (p && !keep && p.at < upTo - 1e-6) {
          p.at0 = p.at; p.at = upTo;
          if (r.sign > 0 && r.t0 - upTo < 0.5) drop.push(p);
          else { const goal = r.sign < 0 ? tierStart(r) : r.t0; let mx = 0;
            for (let x = upTo; x <= goal + 1e-9; x += 0.025) { const q = planAt(x); mx = Math.max(mx, q.kind === "tier" ? q.hi : q.v); }
            if (mx <= rangeOf(r)[1] + 10 || p.at >= p.target - 0.05) drop.push(p); } }
        if (n) upTo = Math.max(upTo, n.until); });
      drop.forEach(p => A.splice(A.indexOf(p), 1)); A.p59 = drop.map(p => ({ id: p.id, target: p.target, at: p.at0, say: p.say })); }
    const zp = ZONES.find(z => z.id === "putorn"), h0 = zp ? Math.min(td(zp.hot[0]), td(zp.hot[1])) : 0, h1 = zp ? Math.max(td(zp.hot[0]), td(zp.hot[1])) : 0;
    if (zp && S.dir === "S") {
      const hi = INC.filter(i => hasD(i) && i.d >= zp.hot[0] && i.d <= zp.hot[1]), n = hi.length;
      // this banner takes over in the middle of the steep descent, so its line keeps the descent instruction; the count goes into the steps
      A.push({ id: "hot", at: h0 - vIn(h0, LEAD.hs).lead, until: h1, end: h1, target: h0, level: "danger", icon: "warn", title: "โค้งอันตราย กม. 207–211", head: "โค้งอันตราย", line: "ห้ามเปลี่ยนเกียร์ ห้ามเหยียบเบรกค้าง", steps: ["ข่าว " + n + " เหตุ ส่วนใหญ่เบรกไม่อยู่", "อยู่ช่องซ้าย คุมความเร็วตามแผน", T.rain(), "ทางหนีภัย กม. 211 และ 210 ฝั่งซ้าย"], say: "โค้งอันตราย เกิดเหตุบ่อย อยู่ช่องซ้าย คุมความเร็ว" });
    }
    hotspots().forEach((h, i) => {
      const a = Math.min(td(h.d0), td(h.d1)), b = Math.max(td(h.d0), td(h.d1)), curvy = h.bend || (!h.spot && CURVES.some(c => c.t1 >= a && c.t0 <= b));
      // (v4.19) a warning whose ends are on two roads (the crash bend at Talat Khae, padded onto Hwy 206 by a route turning there): the km of its middle
      const two = roadAt(h.d0) !== roadAt(h.d1), km_ = two ? kmNear((h.d0 + h.d1) / 2) : null;
      const k0 = two ? km_ : kmNear(h.d0), k1 = two ? km_ : kmNear(h.d1), kr = k0 === null || k1 === null ? null : [fmt0(Math.min(k0, k1)), fmt0(Math.max(k0, k1))];
      const where = h.name || (kr ? "กม. " + (kr[0] === kr[1] ? kr[0] : kr[0] + "–" + kr[1]) : rdName(roadAt(h.d0), true)), word = curvy ? "โค้งอันตราย" : "จุดอันตราย";
      // the count from the Department of Highways when the stretch is in its records (source named on the sheet, line 4 round 3)
      const count = h.dn ? "กรมทางหลวง: " + h.dn + " เหตุ ปี " + HOT_D.years[0] + "–" + HOT_D.years[1] : h.n ? "ข่าว " + h.n + " เหตุ ปี " + h.y0 + "–" + h.y1 : "กรมทางหลวงแจ้งว่าเป็นจุดอันตราย";
      // a crash stretch on the plain road (line 5 round 5): keep a safe gap, nothing about lanes or bends; what the data says about the place
      // a spot just past the top of a steep climb waits for the climb banner to end (at least 200 m before the spot: Hwy 2 km 39–42)
      const hl = vIn(a, LEAD.hs).lead; // v4.3: 0.8 km → about 400 m at 80 loaded (line 3 round 4)
      // (v4.20 draft, line 3 round 17, P72) the route turns right off the road while the warning is up (Talat Khae: Hwy 2 northbound onto
      // Hwy 206, Hwy 206 onto Hwy 2 northbound — a right turn at the lights, from the right-hand lane): nothing about the left lane
      const keepL = !turnRightIn(a - hl, b);
      const climbEnd = RUNS.filter(r => r.tier === "steep" && r.sign > 0 && r.t1 > a - hl && r.t1 < a).reduce((m, r) => Math.max(m, r.t1), -1e9);
      if (h.spot) A.push({ id: "hs" + i, at: Math.min(a - 0.2, Math.max(a - hl, climbEnd)), until: b, end: b, target: a, level: "danger", icon: "warn", title: "จุดอันตราย " + where, head: "จุดอันตราย", line: "ลดความเร็ว เว้นระยะคันหน้า",
        steps: wetH(h.dn, h.dw) ? [count, WET_LINE].concat(h.x || []) : [count].concat(h.x || [], ["ฝนตกให้ช้าลงอีก"]), say: "จุดอันตราย" + (h.name ? " " + h.name : "") + " เกิดเหตุบ่อย ลดความเร็ว" });
      else A.push({ id: "hs" + i, at: a - hl, until: b, end: b, target: a, level: "danger", icon: "warn", title: word + " " + where, head: word, line: keepL ? "ลดความเร็ว อยู่ช่องซ้าย" : "ลดความเร็ว เว้นระยะคันหน้า",
        steps: [count, wetH(h.dn, h.dw) ? WET_LINE : null, h.k > 1 ? "โค้งเกิดเหตุ " + h.k + " ช่วงติดกัน" : null, curvy ? "ลดความเร็วก่อนเข้าโค้ง" : "ลดความเร็ว เว้นระยะคันหน้า", wetH(h.dn, h.dw) ? null : "ฝนตกให้ช้าลงอีก"].filter(Boolean),
        // spoken without the km numbers (line 5 round 3): a place name if there is one
        say: word + (h.name ? " " + h.name : "") + " เกิดเหตุบ่อย ลดความเร็ว" + (keepL ? " อยู่ช่องซ้าย" : "") });
    });
    // a crash stretch on a descent that no descent warning picked up (the grade can move with other elevation data): a banner of its own
    DZ.filter(x => !x.used).forEach((x, i) => {
      const k0 = kmNear(x.z.d0), k1 = kmNear(x.z.d1), kr = k0 === null || k1 === null ? null : [fmt0(Math.min(k0, k1)), fmt0(Math.max(k0, k1))];
      const where = kr ? "กม. " + (kr[0] === kr[1] ? kr[0] : kr[0] + "–" + kr[1]) : rdName(roadAt(x.z.d0), true);
      A.push({ id: "dz" + i, at: x.a - vIn(x.a, LEAD.hs).lead, until: x.b, end: x.b, target: x.a, level: "danger", icon: "warn", title: "จุดอันตราย " + where, head: "จุดอันตราย", line: "ลดความเร็ว อยู่ช่องซ้าย",
        steps: ["กรมทางหลวง: " + x.z.n + " เหตุ " + dohYears, wetH(x.z.n, x.z.wet || 0) ? WET_LINE : null, "ลดความเร็ว เว้นระยะคันหน้า", wetH(x.z.n, x.z.wet || 0) ? null : "ฝนตกให้ช้าลงอีก"].filter(Boolean), say: "จุดอันตราย เกิดเหตุบ่อย ลดความเร็ว อยู่ช่องซ้าย" });
    });
    // traffic lights just past a bend (user, 17 Oct 2026: "บอกไฟแดง เฉพาะจุดที่เลยโค้งมาแล้วเจอไฟแดง บางคนไม่ชินทางอาจมาเร็วและเบรคไม่ทัน"):
    // lights from OpenStreetMap on the route; the road turns 15° or more in the 600 m before the light (from the line itself, so wide bends
    // of the 4-lane highways count too, and a light seen down a straight road does not). Said once, from 900 m before the light
    const brgAt = d => posAt(Math.max(0, Math.min(L, d)))[2];
    // where the route changes road (v4.2): the turn at a junction is not a bend before the light (Hwy 218 into Hwy 24 at Nang Rong),
    // so the look-back stops just past the junction, and a light less than 200 m past it is left out
    const JOINTS = (COR.roads || []).slice(1).map(r => r.d0);
    (SIG_BY[S.dir] || []).forEach((sd0, i) => {
      const ts = td(sd0); if (ts < SIG_LOOK + 0.05 || ts > L) return;
      const back = k => S.dir === "S" ? sd0 - k : sd0 + k;
      let lim = SIG_FAR;
      JOINTS.forEach(j => { const k = S.dir === "S" ? sd0 - j : j - sd0; if (k > 0.03 && k < lim + 0.02) lim = Math.min(lim, k - 0.02); });
      const limJ = lim; // (v4.17, line 3 round 12 P46b) the look-back as a change of road left it
      // (v4.13, P35) a turn at a junction (P15 "jn") is not the bend: one wholly before the light ends the look-back as a change of road
      // does (Hwy 218 at Krasang: 86° 400 m before the light, a straight road after it); one the light stands in — the route turns at the
      // light — is left out and the look-back starts just before it (226 at Sawai Chik and Ban Phluang; the 66° bend 300–600 m before
      // Sawai Chik going west still counts). Lights the Department of Highways gives at junctions (P34) made these
      let k0 = 0.03;
      CURVES.forEach(c => { if (!c.jn) return;
        if (c.t1 <= ts - 0.03) { const k = ts - c.t1; if (k < lim + 0.02) lim = Math.min(lim, Math.max(0, k - 0.02)); }
        else if (c.t0 <= ts + 0.03) k0 = Math.max(k0, ts - c.t0 + 0.03); });
      // the turn of a road in 100 m, k km back from the light
      const turn100 = k => Math.abs((brgAt(back(k)) - brgAt(back(k + 0.1)) + 540) % 360 - 180);
      // a turn of more than 90° within 100 m is a turn at a junction or onto a link road, not a bend (v4.6, line 3 round 5, P5: the light on
      // 304 km 275.8 at Pak Thong Chai, 134° in about 75 m from Hwy 24): the look-back stops there, as at a change of road
      for (let k = k0; k + 0.1 <= lim + 1e-9; k += 0.025) if (turn100(k) > 90) { lim = Math.max(0, k - 0.02); break; }
      const far = Math.min(SIG_LOOK, lim);
      if (far < 0.2 || far - k0 < 0.17) return;
      // (v4.17, P46b) a look-back cut short by a change of road and ending there: the turn no more than the road 100-150 m beyond the cut shows
      // (Pak Thong Chai's west junction, the ramp from Hwy 24 up to 304 going N: the cut 481 m back lands in a 60 m jog off Hwy 24, "37°" on a
      // straight ramp whose light is seen from 430 m — the one warning of 81 route-ways it changes)
      const tb = k => Math.abs((brgAt(back(k0)) - brgAt(back(k)) + 540) % 360 - 180), turn0 = tb(far),
        turn = lim === limJ && limJ < SIG_FAR && far === lim ? Math.min(turn0, tb(far + 0.1), tb(far + 0.15)) : turn0;
      // (v4.13, P36) a light standing in a sharp bend (30° or more, R 300 m or less; not a turn at the junction, P35) is past a bend
      // whatever the net turn of the 600 m before it: Hwy 23 km 45.2 going west, a light 80 m into an 88° bend R 111 — 14° net once the
      // light is put at its first stop line (L6-96), 23° before
      // (v4.22 draft, line 3 round 18, P77) at least 30 m into the bend (it was 10): K6 d 32.6 going to Surin, a light 5-12 m into a bend R 185
      // 40° after 600 m of straight road (0.9°) — seen from far off — warned on one of the three Ubon routes only (the bend's start 7 m apart by
      // the rounding of the pieces); Hwy 23 km 45.2 (78-81 m into R 111 88°) as before. Every light of every route both ways: no other one in 10-30 m
      const inB = CURVES.find(c => !c.jn && c.defl >= 30 && c.R <= 300 && c.t0 < ts - 0.025 + 1e-6 && c.t1 > ts - 0.03); // (v4.77: at least 30 m, the start on CURVES' 10 m grid — 5 m)
      if (turn < SIG_TURN && !inB) return;
      // v4.3 (line 3 round 4): ready to stop from the speed it comes in at (0.9 km → about 400 m at 80), and heard before the bend begins
      let kb = far; for (let k = Math.max(0.05, k0); k < far; k += 0.025) if (tb(k) >= turn - 2) { kb = k; break; }
      if (inB) kb = Math.max(kb, Math.min(far, ts - inB.t0 + 0.02));
      // v4.6 (line 3 round 5, P4): the road still turns at the end of the 600 m (long wide bends, R 400–1,500 m: the warning ended 2.6–9.5 s
      // into the bend): look on for where it has run straight. v4.8 (line 3 round 6, P10, rule "q50s"): from kb walk out until 100 m where
      // every 50 m turns the bend's way less than 1.45° (R 2,000 m), at most 1.2 km, not past a junction — a small turn back after the bend
      // does not count (Hwy 2 km 336.9), a wide lead-in does (304 km 165.2 towards Korat 54 → 14 m short, 331 km 12.4 35 → 8 m)
      const sgn = Math.sign((brgAt(back(k0)) - brgAt(back(far)) + 540) % 360 - 180) || 1;
      const t50 = k => sgn * ((brgAt(back(k)) - brgAt(back(k + 0.05)) + 540) % 360 - 180);
      const quiet = k => t50(k) < 1.45 && t50(k + 0.025) < 1.45 && t50(k + 0.05) < 1.45;
      { let k = kb; while (k + 0.1 <= lim + 1e-9 && k <= SIG_FAR + 1e-9 && !quiet(k)) k += 0.025; kb = Math.max(kb, Math.min(k, lim, SIG_FAR)); }
      const sl = vIn(ts, v => Math.max(LEAD.sg(v), up50(kb * 1000 + v / 3.6 * (BRK.gps + BRK.chime.warn + BRK.say)))).lead;
      // the bend already has a crash warning (Hwy 2 km 197): the light goes on that sheet and sentence, not a second banner. v4.6 (line 3
      // round 5, P8): that banner starts no later than the light's own warning would, counting the longer sentence (about 1 s more)
      const hs = A.find(x => /^hs/.test(x.id) && x.at <= ts && (x.until || x.at) >= ts - sl);
      if (hs) { if (!hs.sig) { hs.sig = true; hs.steps.splice(1, 0, "มีไฟจราจรหลังโค้ง พร้อมหยุด"); hs.steps = hs.steps.slice(0, 6); hs.say += ". มีไฟแดงหลังโค้ง";
        const sl5 = vIn(ts, v => Math.max(LEAD.sg(v), up50(kb * 1000 + v / 3.6 * (BRK.gps + BRK.chime.danger + BRK.say + 1)))).lead;
        hs.at = Math.min(hs.at, Math.max(0, ts - sl5)); } return; }
      A.push({ id: "sg" + i, at: Math.max(0, ts - sl), until: ts, target: ts, level: "warn", icon: "signal", title: "ไฟแดงหลังโค้ง", head: "ไฟแดงหลังโค้ง", line: "ชะลอก่อนเข้าโค้ง พร้อมหยุด",
        steps: ["มีไฟจราจรหลังโค้ง มองเห็นได้ช้า", "ชะลอก่อนเข้าโค้ง พร้อมหยุดที่ไฟแดง", "รถหนักใช้ระยะเบรกยาวกว่ารถเล็ก"], say: "ไฟแดงหลังโค้ง ชะลอก่อนเข้าโค้ง" });
    });
    // (v4.17, line 3 round 14 P61 · line 6 L6-118) two red lights past a bend whose warnings overlap (Lom Sak): the far one's starts 30 m past
    // the near light (the near one is said first and stays up until the truck is at it) when what is left still covers its own stop distance
    { const SG = A.filter(a => /^sg/.test(a.id)).sort((x, y) => x.target - y.target);
      for (let k = 1; k < SG.length; k++) { const a = SG[k - 1], b = SG[k];
        if (b.at < a.target + 0.03 && b.target - (a.target + 0.03) >= vIn(b.target, LEAD.sg).lead - 1e-9) { b.at0 = b.at; b.at = a.target + 0.03; } } }
    // (v4.74, user 29 Nov 2026 13:44 "แจ้งเตือนก่อนถึงไฟแดงที่ 1 กิโลเมตร และ 500 เมตร"; answer "ไม่พูดซ้อน") every light of this way (OpenStreetMap,
    // the route's lights each way): a blue banner and its sentence 1 km before it and again 500 m before it. A round that would start before
    // the light before it is passed (lights less than 1 km / 500 m apart in a town) is left out — never two lights said over each other.
    // A light past a bend keeps its own warning ("ไฟแดงหลังโค้ง", from where the truck can stop), from 500 m at the latest, in place of its
    // 500 m round; one inside a crash warning (its sheet and sentence have the light, P8) keeps that one. Said once each (G.spoken)
    { const LT = (SIG_BY[S.dir] || []).map(d => td(d)).filter(t => t > 0.05 && t <= L + 1e-9).sort((a, b) => a - b);
      LT.forEach((ts, i) => {
        const prev = i ? LT[i - 1] + 0.03 : 0, bend = A.find(a => /^sg/.test(a.id) && Math.abs(a.target - ts) < 0.005),
          hz = !bend && A.find(a => /^hs/.test(a.id) && a.sig && ts >= a.at && ts <= (a.until || a.at) + 0.05);
        let h0 = ts - 0.5; // where the 500 m round (or the light's own warning) starts
        if (bend) { if (bend.at > h0 && h0 >= prev - 1e-9) { bend.at0 = bend.at0 || bend.at; bend.at = h0; } h0 = bend.at; }
        else if (hz) h0 = Math.min(h0, hz.at);
        else if (h0 >= prev - 1e-9 && h0 >= 0) A.push({ id: "lt" + i + "h", at: h0, until: ts, target: ts, level: "info", icon: "signal", title: "ไฟแดง 500 ม.", head: "ไฟแดง",
          line: "อีก 500 ม. พร้อมหยุดที่ไฟแดง", steps: ["ไฟจราจรข้างหน้า 500 ม.", "ชะลอ พร้อมหยุดที่เส้นหยุด"], say: "ไฟแดง" });
        const k0 = ts - 1; if (k0 < prev - 1e-9 || k0 < 0 || k0 >= h0 - 0.05) return;
        A.push({ id: "lt" + i + "k", at: k0, until: h0, target: ts, level: "info", icon: "signal", title: "ไฟแดง 1 กม.", head: "ไฟแดง",
          line: "อีก 1 กม. ไฟแดง เตรียมชะลอ", steps: ["ไฟจราจรข้างหน้า 1 กม.", "เตรียมชะลอ ไม่เร่งเข้าไฟ"], say: "ไฟแดง" });
      }); }
    // level crossings (v4.11; user 18 Oct 2026, answer 2 "ข"): a banner and its sheet only — no voice, no beep (quiet), from where a truck can
    // stop 5 m before the rail as at a red light past a bend, until the back of the truck is over it (line 4 round 6, option ข; no barrier,
    // light or guard known: the "unknown" text set, so nothing on it says there is one, nor when a train comes, nor that it is safe)
    (COR.rail || []).forEach((x, i) => {
      // (v4.13, line 3 round 10 — their P36, here P38) a skewed crossing (หมูม่น 23-24°): a truck in a lane up to 1.75 m off the
      // carriageway's line, 2.5 m wide, meets the near rail up to 3.0 m / tan(a) + 0.57 m × (1 / sin(a) − 1) sooner at a front corner, and is
      // clear of the train (± 1.6 m) 3.0 m / tan(a) + 1.6 m × (1 / sin(a) − 1) later (a = the acute angle of rail and road: a piece driven the
      // other way keeps a + 180°); at 76-90° as before within 2 m
      const w = railSpan(x), th = w.th, sk = w.sk, t = w.t, stopAt = w.stopAt; if (t < 0 || t > L) return; // (P76: the span in railSpan, as before)
      const near = CURVES.filter(c => c.t1 >= t - 0.15 && c.t0 <= t + 0.15), sharp = c => c.R <= 100;
      const first = near.some(c => sharp(c) && c.ta <= t + 0.01) && near.some(c => sharp(c) && c.ta >= t - 0.01) ? "ชะลอ ห้ามแซง ทางรถไฟอยู่ระหว่างโค้งหัก"
        : near.some(c => c.defl >= 30 && c.t0 - 0.05 <= t && c.t1 + 0.05 >= t) ? "ชะลอ ห้ามแซง ทางรถไฟอยู่ในโค้ง" : "ชะลอ ห้ามแซง ก่อนถึงทางรถไฟ";
      A.push({ id: "rx" + i, at: Math.max(0, stopAt - vIn(stopAt, LEAD.sg).lead), until: w.until, target: t, level: "warn", icon: "rail", quiet: true, prio: 1,
        title: "ทางรถไฟ " + x.n, head: "ทางรถไฟ", line: "ชะลอ ห้ามแซง พร้อมหยุดก่อนราง",
        // (line 6 round 7, L6-84: the third line as a condition — it read as saying there is no light or barrier there)
        steps: [first, "ไฟกะพริบหรือไม้กั้นลง หยุดก่อนราง 5 ม.ขึ้นไป", "ถ้าไม่มีไฟและไม้กั้น หยุดก่อนราง 5 ม.ขึ้นไป", "มองซ้ายขวา ฟังเสียงรถไฟ ก่อนเข้าราง", "อีกฝั่งต้องมีที่พอทั้งคัน ห้ามหยุดบนราง", "อย่าเปลี่ยนเกียร์ขณะอยู่บนราง"] });
    });
    // (v4.58, user 12 Nov 2026 08:46 "เพิ่มด่านชั่งน้ำหนักเพราะรถบรรทุก ต้องเข้าด่านทุกด่าน") every weigh station of this way, and one whose way
    // is not sure (both ways, read off its sign): a blue banner from 1 km before it until the truck is at it, one beep as it comes up (no
    // voice), under any danger or warning. Its row in "ข้างหน้า" as before
    WGH.filter(w => w.d >= 0 && w.d <= L && (w.nc || w.leg === S.dir)).forEach(w => { const t = td(w.d); if (!(t >= 0 && t <= L)) return;
      // (v4.74) a loaded truck: a stop — said, not a beep ("ต้องเพิ่มจุดแวะที่เป็นด่านชั่งน้ำหนักทุกด่าน")
      const hv = vtTruck() && full() && !stopOff().includes("wg" + w.id); // (v4.76: one taken off in "จุดแวะ": its beep, as for an empty truck)
      A.push({ id: "wg" + w.id, at: Math.max(0, t - 1), until: t + 0.03, target: t, level: "info", icon: "weigh", beep: !hv,
        say: hv ? "แวะด่านชั่งน้ำหนัก " + w.n + " " + (w.nc ? "ดูป้ายหน้าด่าน" : "ชิดซ้าย เข้าด่าน") : undefined,
        title: (hv ? "แวะด่านชั่ง " : "ด่านชั่งน้ำหนัก ") + w.n, head: "ด่านชั่ง " + w.n, line: w.nc ? "เข้าด่านตามป้าย" : "ชิดซ้าย เข้าด่าน",
        steps: ["รถบรรทุกต้องเข้าด่านชั่งน้ำหนักทุกด่าน", w.nc ? "ยังไม่ยืนยันว่าด่านอยู่ฝั่งไหน ดูป้ายหน้าด่าน" : "ด่านอยู่ฝั่งซ้าย ชิดซ้ายก่อนถึง", "ลดความเร็วตามป้ายในด่าน"] }); });
    // (v4.24, user 24 Oct 2026 07:20 "บางที่ผ่านได้แค่รถเล็ก") a bridge or footbridge over the road lower than the truck (its height, VH_MARGIN
    // 0.15 m to spare; line 6 round 20: the draft's comment said 0.2): a danger warning with its voice from where the truck can stop before it (as for a red light) and 1 km more, to take
    // another way; at the bridge until the truck is under it. The sign's height (OpenStreetMap) and the Department's where it differs
    // (the ways of one place — a ramp and the road under the same footbridge — are one warning: the lowest within 300 m)
    const LOW = [];
    (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "low" && x.h != null).map(x => ({ t: Math.min(td(x.d0), td(x.d1)), t1: Math.max(td(x.d0), td(x.d1)), h: x.h, h2: x.h2 }))
      .sort((a, b) => a.t - b.t).forEach(x => { const q = LOW[LOW.length - 1];
        if (q && x.t <= q.t1 + 0.3) { q.t1 = Math.max(q.t1, x.t1); if (x.h < q.h) q.h = x.h; if (x.h2 != null) q.h2 = q.h2 == null ? x.h2 : Math.min(q.h2, x.h2); } else LOW.push(Object.assign({}, x)); });
    // (v4.24 draft, line 3 round 21 P81) a truck too tall for it cannot back a trailer up a divided road: where a U-turn bridge for this
    // way (tools/net_build.py clear_for "ub", the Department's) leaves the road 0.15-4 km before the bridge, the warning starts so that a
    // truck slowing gently (as for a hairpin, LEAD.lane) gets down to 30 where its ramp leaves the road, 100 m more to move over and see it —
    // the stop-before lead above came 190-210 m past the ramp of the U-turn bridge at Hwy 2 km 117+850 going to Korat
    const UB = (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "ub").map(x => ({ t: Math.min(td(x.d0), td(x.d1)), km: x.km, n: x.n }));
    LOW.forEach((x, i) => {
      const vh = vehH(), room = Math.round((x.h - vh) * 100) / 100; if (room >= VH_MARGIN) return;
      const t = x.t, t1 = x.t1; if (t < 0 || t > L) return;
      const lead = Math.max(vIn(t, LEAD.sg).lead + 1.0, 1.5), hs = fmt(x.h, 1), out = room < 0, vs = fmtH(vh);
      const ub = out ? UB.filter(u => u.t <= t - 0.15 && u.t >= t - 4).sort((a, b) => b.t - a.t)[0] : null, kIn = ub ? kmAt(ub.t) : null;
      const at = ub ? Math.min(t - lead, ub.t - vIn(ub.t, (u, tt) => LEAD.lane(u, 30, tt)).lead - 0.1) : t - lead;
      // (line 6 round 20, L6-173) the second line within the ruler on a 360 px phone, with both heights (v4.24 draft: "รถสูง 4.50 ม. ผ่าน
      // ไม่ได้ หาทางอื่นก่อน | ถึง", 326 px against the ruler's 289, "ถึง" alone on a line; the bridge's height only in the sheet and the
      // voice). The source as it is (OpenStreetMap's limit; the Department's figure where it differs), one line a step at 360 px
      // (L6-172) a truck taller than the bridge: its banner stays up to the bridge — at Sikhio going north-east "จุดอันตราย" took the panel
      // 150 m before it (same level, started later) and the truck that cannot pass lost the one warning that matters there
      // (L6-179) a bridge is a place, not a stretch: "อีก 300 ม." to it, then "ตอนนี้" for 200 m (v4.24 draft: going north-east the limit is on
      // OpenStreetMap's 0.46 km way under the footbridge, the panel read "เหลือ 500 ม." past the footbridge, the Department's km 119+192)
      A.push({ id: "clr" + i, at: Math.max(0, at), until: Math.min(t1, t + 0.2), target: t, level: "danger", icon: "warn", prio: out ? 2 : 0, h: x.h,
        title: (out ? "สะพานเตี้ยกว่ารถ" : "สะพานเตี้ย") + " สูง " + hs + " ม.", head: "สะพานเตี้ย",
        line: "สูง " + hs + " ม. รถ " + vs + " ม. " + (out ? "ผ่านไม่ได้" : "เฉียดมาก ชะลอ"),
        steps: [out ? "ห้ามฝืนลอด จอดก่อนถึงหรือเลี้ยวออกทางอื่น" : "ชะลอ ดูความสูงของที่บรรทุกก่อนลอด",
          ub ? "ทางขึ้นสะพานกลับรถ" + (kIn !== null ? " ก่อน กม. " + fmt(kIn, 1) : " ก่อนถึงสะพานเตี้ย") : null,
          "แผนที่บอกสูง " + hs + " ม." + (x.h2 != null && x.h2 !== x.h ? " · กรมทางหลวง " + fmt(x.h2, 1) + " ม." : ""),
          "ดูป้ายจำกัดความสูงจริงก่อนถึง",
          "รถสูง " + vs + " ม. " + (vehHSet() ? "ตามที่ใส่ไว้" : "ค่าประมาณ แก้ได้ในรถของฉัน")].filter(Boolean),
        say: out ? "สะพานเตี้ย สูง " + hs + " เมตร รถสูงเกิน " + (ub ? "กลับรถที่สะพานกลับรถ" : "หาทางอื่นก่อนถึง") : "สะพานเตี้ย สูง " + hs + " เมตร เฉียดหลังคา ชะลอ" });
    });
    // (v4.68, user 21 Nov 07:10 "อันไหนรถบรรทุกเข้าไม่ได้ค่อยเตือน") a stretch OpenStreetMap closes to trucks (hgv=no: clearance items "nt",
    // tools/net_build.py clear_for) on the way ahead — the plans keep off it where they can (NET.noTruck); one banner from 1.5 km before it
    // to 200 m into it, said once
    const NT = [];
    (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "nt").map(x => ({ t: Math.min(td(x.d0), td(x.d1)), t1: Math.max(td(x.d0), td(x.d1)), n: x.n }))
      .sort((a, b) => a.t - b.t).forEach(x => { const q = NT[NT.length - 1]; if (q && x.t <= q.t1 + 0.3) q.t1 = Math.max(q.t1, x.t1); else NT.push(Object.assign({}, x)); });
    NT.forEach((x, i) => {
      if (x.t1 < 0 || x.t > L) return; const t = Math.max(0, x.t), len = Math.max(0, Math.min(L, x.t1) - t);
      A.push({ id: "notruck" + i, at: Math.max(0, t - 1.5), until: Math.min(L, t + 0.2), target: t, level: "danger", icon: "warn", prio: 2,
        title: "ห้ามรถบรรทุก", head: "ห้ามรถบรรทุก", line: (x.n ? x.n + " " : "") + "ห้ามรถบรรทุก" + (len >= 0.1 ? " " + fmt(len, 1) + " กม." : ""),
        steps: ["ตามแผนที่ ช่วงนี้รถบรรทุกห้ามเข้า", "ถ้ามีป้ายห้าม เลี้ยวออกทางอื่นก่อนถึง", "ข้อมูล OpenStreetMap ดูป้ายจริงก่อนเข้า"],
        say: "ข้างหน้าห้ามรถบรรทุก" });
    });
    // (v4.69, user 21 Nov 07:10 "อันไหนรถบรรทุกเข้าไม่ได้ค่อยเตือน") Bangkok's time bans on trucks (clearance items "tz": inside ring 9 in Bangkok,
    // less the roads open at all hours — build2.py): the card gives the hours for this truck (TZE, src/ui.js); one banner from 3 km before going
    // in, only when the clock is inside the hours, said once. The plans do not change by the hour.
    TZE = null;
    const TZ = [];
    (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "tz").map(x => ({ t: Math.min(td(x.d0), td(x.d1)), t1: Math.max(td(x.d0), td(x.d1)) }))
      .sort((a, b) => a.t - b.t).forEach(x => { const q = TZ[TZ.length - 1]; if (q && x.t <= q.t1 + 1) q.t1 = Math.max(q.t1, x.t1); else TZ.push(Object.assign({}, x)); });
    const tz0 = TZ.find(x => x.t1 >= 0 && x.t <= L);
    if (tz0) {
      const h = tzHours(), now = tzOn(h, new Date()), t = Math.max(0, tz0.t); TZE = { t, t1: Math.min(L, tz0.t1), h, now };
      if (now) A.push({ id: "tzone", at: Math.max(0, t - 3), until: Math.min(L, t + 0.2), target: t, level: "danger", icon: "warn", prio: 2,
        title: "เขตห้ามรถบรรทุก กทม.", head: "ห้ามตามเวลา", line: "ตอนนี้อยู่ในเวลาห้าม " + h.txt,
        steps: ["รถรุ่นนี้ห้ามวิ่งในเขต กทม. ช่วง " + h.txt, "ทางที่เปิดตลอด: วงแหวน กาญจนาภิเษก พระราม 2 เพชรเกษม บางนา-ตราด", "วันหยุดราชการไม่ห้าม · ตามประกาศที่พบ ดูป้ายจริง"],
        say: "ข้างหน้าเขตห้ามรถบรรทุกตามเวลา กรุงเทพ" });
    }
    // the overpasses closed to 10 wheels and up (k "fly", ข้อบังคับ กทม. 2567): a banner 800 m before one, said once — the road under it is open.
    // OSM often tags the overpass itself hgv=no: that "ห้ามรถบรรทุก" banner at an overpass of the list is not shown (one banner, the rule's own)
    const FL = [];
    (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "fly").map(x => ({ t: Math.min(td(x.d0), td(x.d1)), t1: Math.max(td(x.d0), td(x.d1)), n: x.n }))
      .sort((a, b) => a.t - b.t).forEach(x => { const q = FL[FL.length - 1]; if (q && x.t <= q.t1 + 0.3) q.t1 = Math.max(q.t1, x.t1); else FL.push(Object.assign({}, x)); });
    for (let i = A.length - 1; i >= 0; i--) if (/^notruck\d/.test(A[i].id) && FL.some(x => A[i].target >= x.t - 0.6 && A[i].target <= x.t1 + 0.3)) A.splice(i, 1);
    if (vCls() !== "6w") {
      FL.forEach((x, i) => {
        if (x.t1 < 0 || x.t > L) return; const t = Math.max(0, x.t);
        A.push({ id: "fly" + i, at: Math.max(0, t - 0.8), until: Math.min(L, t + 0.1), target: t, level: "danger", icon: "warn", prio: 2,
          title: "ห้ามขึ้นสะพาน", head: "สะพานข้ามแยก", line: (x.n || "สะพานข้ามแยก") + " · 10 ล้อขึ้นไปใช้ทางล่าง",
          steps: ["ข้อบังคับ กทม. ห้ามรถ 10 ล้อขึ้นไปขึ้นสะพานข้ามแยกนี้", "ชิดเลนทางราบก่อนถึงตีนสะพาน", "ดูป้ายจริงก่อนถึง"],
          say: "ข้างหน้าสะพานข้ามแยก รถสิบล้อห้ามขึ้น ใช้ทางล่าง" });
      });
    }
    laneCurves().forEach((c, i) => {
      // (v4.11, line 3 round 8, P24) a roundabout is not a hairpin: "วงเวียน ลดเหลือ 25", the level as going round it clockwise (the app's
      // line goes the wrong way round the island coming back), no lane line yet (no source for one at a roundabout)
      // (v4.12, line 4 round 8) where no light stands at the roundabout (50 m), the one on it — coming from the right — goes first (the
      // traffic act as an article quotes it, and the Highway Code of the UK, which drives on the left too); with a light, the light says.
      // Its sheet: the right mirror going in, the left one going out (the Department of Land Transport: the left side of a truck is the
      // most dangerous blind spot). The sentence stays as it was (longer, it would run past 4 s)
      if (c.rb) { const a = laneNeed(c.R, "R", c.lanes), v = cSpeed(c); // (line 3 round 22, P86) the sign's speed: 20 round วนารมย์ going south (P54)
        const lit = ((COR.signals || {}).S || []).concat((COR.signals || {}).N || []).some(d => { const ts = td(d); return ts >= c.t0 - 0.05 && ts <= c.t1 + 0.05; });
        A.push({ id: "lane" + i, at: c.t0 - vIn(c.t0, (u, t) => LEAD.lane(u, v, t)).lead, until: c.t1, end: c.t1, target: c.t0, level: a.lvl >= 3 ? "danger" : "warn", icon: "curveR", title: "วงเวียน",
          line: "ลดเหลือ " + v + (lit ? "" : " ให้รถในวงเวียนไปก่อน"),
          steps: ["ลดเหลือ " + v + " ก่อนเข้าวงเวียน", lit ? "มองกระจกขวา ก่อนเข้าวงเวียน" : "มองกระจกขวา ให้รถในวงเวียนไปก่อน", "ออกจากวงเวียน มองกระจกซ้าย ระวังรถเล็ก"],
          say: "วงเวียน ลดเหลือ " + v }); return; }
      const a = laneNeed(c.R, c.dir, c.lanes), v = curveSpeed(c.R), nm = (c.dir === "L" ? "โค้งซ้าย" : "โค้งขวา") + "หักศอก";
      A.push({ id: "lane" + i, at: c.t0 - vIn(c.t0, (u, t) => LEAD.lane(u, v, t)).lead, until: c.t1, end: c.t1, target: c.t0, level: a.lvl >= 3 ? "danger" : "warn", icon: "curve" + c.dir, title: nm, line: "ลดเหลือ " + v + " " + a.short, bline: "ลดเหลือ " + v + " " + a.bshort, steps: [a.short, "มองกระจกขวา เปิดไฟเลี้ยวก่อนเข้าโค้ง"], say: nm + " ลดเหลือ " + v + ". " + a.short, sayShort: nm + ". " + a.short, vT: v }); // (sayShort vT: L6-160, drive.js driveSpeech)
    });
    // (v4.17, user 22 Oct 2026 09:49 answer 3 "ข"; line 2 round 4 L2-30; line 6 round 13 L6-123/124: R 55 or less as asked, and a bend of
  // 45 m or less on a joint piece even when it is not a junction's turn — the Pak Thong Chai ramp's end, Hwy 2 -> 216 at Udon; not a
  // roundabout, not a U-turn; the steps say which side the trailer cuts in and by how much) a tight turn at a junction (P15 "jn", 60° or more:
    // Buriram 218 x 226, the Udon south ring junction, the end of the Pak Thong Chai ramp, the 224 link at Korat, Khon Kaen onto Hwy 12) for a
    // tractor or a drawbar: a quiet bar — no sound — that the trailer cuts the corner, swing wide. The sign keeps the turn's speed
    if (combo()) CURVES.forEach((c, i) => {
      if (!(c.jn || (c.ramp && c.R <= 45)) || c.rb || c.R > 55 || c.defl < 60 || c.defl >= 170 || A.some(a => /^lane/.test(a.id) && Math.abs(a.target - c.t0) < 0.05)) return;
      // (v4.20 draft, line 3 round 17, P75) a tight turn under a crash warning's banner (Talat Khae, Hwy 206 onto Hwy 2, both ways: the bar
      // below never shows, the danger banner ranks higher): the crash banner's line says it instead, its sheet the trailer's cut (no sound)
      const hz = A.find(a => /^(hs|dz)/.test(a.id) && a.level === "danger" && c.t0 >= a.at && c.t0 <= a.until);
      if (hz) { hz.line = "ลดความเร็ว หางตัดโค้ง เลี้ยวกว้าง"; hz.steps = [hz.steps[0], "หางตัดเข้าด้าน" + (c.dir === "L" ? "ซ้าย" : "ขวา") + " ~" + fmt(laneNeed(c.R, c.dir, c.lanes).dR) + " ม. เลี้ยวกว้าง"].concat(hz.steps.slice(1)).slice(0, 6); }
      A.push({ id: "nt" + i, at: Math.max(0, c.t0 - 0.3), until: c.t1, target: c.t0, level: "warn", icon: "curve" + (c.dir || "L"), quiet: true, prio: 1,
        title: "เลี้ยวแคบ", head: "เลี้ยวแคบ", line: "หางตัดโค้ง เลี้ยวกว้าง",
        steps: ["ลดเหลือ " + cSpeed(c) + " ก่อนเลี้ยว", "หางตัดเข้าด้าน" + (c.dir === "L" ? "ซ้าย" : "ขวา") + " ~" + fmt(laneNeed(c.R, c.dir, c.lanes).dR) + " ม.", "เลี้ยวกว้าง ให้หัวรถค่อนไปขอบนอก", c.dir === "L" ? "มองกระจกซ้าย ระวังรถเล็กชิดซ้าย" : "มองกระจกขวา ระวังรถเลนข้างใน"] });
    });
    // (v4.74) the stops picked in "ไปไหน": a blue banner from 1 km before each, said once
    planStops().forEach(x => { if (x.t < 0.3 || x.t > endT() + 0.02) return;
      A.push({ id: x.id, at: Math.max(0, x.t - 1), until: x.t + 0.05, target: x.t, level: "info", icon: "flag", title: "จุดแวะ " + x.n, head: "จุดแวะ", line: x.n,
        steps: ["จุดแวะที่เลือกไว้ในไปไหน", "แวะแล้วไปต่อตามเส้นทางเดิม"], say: "ถึงจุดแวะ " + x.n }); });
    // (v4.75) a truck's fuel stop (USTOP): a blue banner from 1 km before, said once
    fuelStops().forEach(x => { if (x.t < 0.3 || x.t > endT() + 0.02) return; const w = x.side === "L" ? "อยู่ซ้ายมือ" : "อยู่ฝั่งขวา ตรงข้าม";
      A.push({ id: x.id, at: Math.max(0, x.t - 1), until: x.t + 0.05, target: x.t, level: "info", icon: "fuel", title: "แวะเติมน้ำมัน " + x.s, head: "แวะเติมน้ำมัน", line: x.s + " " + w,
        steps: ["จุดเติมน้ำมันประจำ แวะทุกครั้งที่ผ่าน", x.side === "L" ? "ปั๊มอยู่ซ้ายมือ" : "ปั๊มอยู่ฝั่งตรงข้าม"], say: "แวะเติมน้ำมัน " + x.s + " " + w }); });
    // (v4.74) a car or a motorcycle: none of the truck's own (weigh stations, low bridges, truck bans, Bangkok's truck hours and overpasses,
    // a trailer's cut at a tight turn)
    if (!vtTruck()) for (let i = A.length - 1; i >= 0; i--) if (/^(wg|clr|notruck|tzone|fly|nt\d)/.test(A[i].id)) A.splice(i, 1);
    return A.sort((a, b) => a.at - b.at);
  }
  // (line 8 round 8, L8-32) a pump's banner runs from where the truck can slow down to turn in (LEAD.pump) to 200 m past the pump, and a
  // road warning of its level or higher beats it while both are up (L6-21: at the same level the road first). A crash stretch (hs, danger)
  // round the pump hid it the whole way in: the banner was never shown nor spoken — on b5 the last pump before the tank runs low among them
  // (Hwy 2 km ~120 towards Korat n13017845038, km ~53 towards Saraburi n5431385021; Hwy 304 km ~178 towards Kabin Buri w482937617, km ~265
  // towards Korat w470508933: each inside a crash stretch's warning from before its lead to past the pump). Where such warnings leave the
  // banner less than 200 m before the pump, it starts in the last stretch of 200 m or more with none of them, up to its lead before that
  // stretch ends — not more than 5 km before the pump nor before the pump place behind it (+250 m: that pump's own banner ends 200 m past
  // it). The road warnings, their order and the pumps named are as before; none such stretch: as before
  const FREE = new Map(); let FREE_A = null;
  const RANKF = { danger: 4, warn: 3 };
  function fuelAt(tg, level) {
    const at0 = Math.max(0, tg - vIn(tg, LEAD.pump).lead);
    if (FREE_A !== ALERTS) { FREE.clear(); FREE_A = ALERTS; }
    const key = tg.toFixed(3) + level; if (FREE.has(key)) return FREE.get(key);
    const r = RANKF[level] || 4, end = tg - 0.05;
    const prev = STA.filter(s => s.kind === "fuel" && fu().has(s) && onRoute(s) && stSide(s) === "L").map(stT).filter(x => x < tg - 0.3).reduce((m, x) => Math.max(m, x), -1e9);
    const lo = Math.max(0, tg - 5, prev + 0.25);
    const C = ALERTS.filter(a => (RANKF[a.level] || 0) >= r && a.until > lo && a.at < end).map(a => [Math.max(lo, a.at), Math.min(end, a.until)]).sort((a, b) => a[0] - b[0]);
    const F = []; let x = lo; C.forEach(c => { if (c[0] > x) F.push([x, c[0]]); x = Math.max(x, c[1]); }); if (x < end) F.push([x, end]);
    const freeIn = F.reduce((n, f) => n + Math.max(0, f[1] - Math.max(f[0], at0)), 0);
    let at = at0;
    if (freeIn < 0.2 && at0 < end) { const f = F.filter(f => f[1] - f[0] >= 0.2).pop(); if (f && f[1] <= at0 + 0.2) at = Math.max(f[0], f[1] - (tg - at0)); }
    FREE.set(key, at); return at;
  }
  // fuel alerts follow the live fuel level, so they are worked out from the current position
  function fuelAlerts(t) {
    const p = fuelPlan(t), w = fu().word, A = [];
    p.stops.forEach((o, i) => {
      const last = i === p.stops.length - 1, pct = Math.round(Math.max(0, p.start - useBetween(0, o.t)) / p.cap * 100);
      // v4.3 (line 3 round 4): from where the truck can slow down gently to turn in (2 km → about 750 m at 80 loaded)
      A.push({ id: "f-" + (o.s.id || o.t), at: fuelAt(o.t, last ? "danger" : "warn"), until: o.t + 0.2, target: o.t, level: last ? "danger" : "warn", icon: "fuel", // (L8-32)
        title: "เติม" + w + "ที่ " + stName(o.s), head: "เติม" + w, bline: (last ? "ปั๊มสุดท้าย " : "") + shortName(o.s),
        line: (last ? "ปั๊มสุดท้ายก่อน" + w + "ใกล้หมด " : "อีกปั๊มเดียวก่อน" + w + "ใกล้หมด ") + sideText(o.s),
        steps: [w + "จะเหลือราว " + pct + "% เมื่อถึงปั๊มนี้", last ? "เลยปั๊มนี้ไป " + w + "จะลงถึงระดับสำรองแถว " + kmLabel(p.resAt) + " ก่อนถึงปั๊มถัดไป" : "ปั๊มสุดท้ายก่อนใกล้หมดอยู่ข้างหน้าอีกปั๊มเดียว", isGas() ? "รถแก๊สเติมจากแกลลอนไม่ได้ อย่าข้ามปั๊มสุดท้าย" : null].filter(Boolean),
        say: "เติม" + w + "ที่ " + shortName(o.s) + (last ? " ปั๊มสุดท้ายก่อนใกล้หมด" : "") });
    });
    if (p.late.length) {
      p.late.forEach((o, i) => {
        const last = i === p.late.length - 1;
        A.push({ id: "fl-" + (o.s.id || o.t), at: fuelAt(o.t, "danger"), until: o.t + 0.2, target: o.t, level: "danger", icon: "fuel", title: w + "ใกล้หมด เติมที่ " + shortName(o.s), // (L8-32)
          head: w + "ใกล้หมด", bline: (last ? "ปั๊มสุดท้าย " : "") + shortName(o.s), line: (last ? "ปั๊มสุดท้ายก่อน" + w + "หมด " : "อีกปั๊มเดียวก่อน" + w + "หมด ") + sideText(o.s),
          steps: ["ปั๊ม " + stName(o.s) + " " + sideText(o.s), last ? "เลยปั๊มนี้ไป " + w + "จะหมดก่อนถึงปั๊มถัดไป" : "ปั๊มสุดท้ายก่อนหมดอยู่ข้างหน้าอีกปั๊มเดียว", "ขับความเร็วคงที่เพื่อประหยัด", isGas() ? "รถแก๊สเติมจากแกลลอนไม่ได้ อย่าข้ามปั๊มสุดท้าย" : null].filter(Boolean),
          say: w + "ใกล้หมด เติมที่ " + shortName(o.s) + (last ? " ปั๊มสุดท้าย" : "") });
      });
    } else if (!p.stops.length && p.out !== null) {
      A.push({ id: "fout", at: Math.max(0, p.out - 10), until: p.out, target: p.out, level: "danger", icon: "fuel", title: w + "จะหมดแถว " + kmLabel(p.out), head: w + "จะหมด", line: "ไม่มีปั๊ม " + fu().name + " ก่อนถึงตรงนั้น", steps: ["ลดความเร็วให้คงที่เพื่อประหยัด", "หาที่จอดปลอดภัยก่อนหมด อย่าให้หมดกลางทางชัน"], say: w + "จะหมดก่อนถึงปั๊ม หาที่จอดปลอดภัย" });
    }
    return A;
  }
  let extraAlerts = () => []; // time-based warnings (hours at the wheel) are added by drive.js
  function currentAlert(t) {
    const all = ALERTS.concat(fuelAlerts(t), extraAlerts(t)).sort((a, b) => a.at - b.at);
    const rank = { danger: 4, warn: 3, ok: 2, info: 1 };
    // same level: a warning about the road beats fuel and the rest reminder (v3.1, line 6 L6-21: on the Pu Thon descent a gas truck
    // running low lost "ห้ามเปลี่ยนเกียร์ ห้ามเหยียบเบรกค้าง" to "แก๊สจะหมด"); the fuel warning waits and is spoken after the stretch
    const road = a => /^(f|rest-)/.test(a.id) ? 0 : 1;
    const active = all.filter(a => t >= a.at && t <= a.until && a.level !== "ok");
    // (v4.11) a level crossing's banner beats the other warnings of its level while it is up: at Hin Dat towards Buriram the red light past
    // the bend starts 5 m past the rail, and its sentence waits until the back of the truck is over the rail (line 4 round 6, proposal 6)
    // (line 6 round 28, L6-240) two of a level up at once about places ahead — a tractor over Phu Phan on Hwy 213, where the hairpins'
    // warnings start 0.3-1.4 km before them: the nearer place first (the one that began later, about a place farther on, came first: going
    // down to Sakon Nakhon "อีก 1.3 กม. โค้งขวาหักศอก", "อีก 1.3 กม. โค้งซ้าย…", "อีก 1.4 กม. …" before "อีก 600 ม." for the bend met first;
    // the nearer one's banner went for 1 s and came back). And a nearer place's warning of that level starting within 100 m: its "อีก X"
    // first (it was spoken second: "อีก 800 ม." 6 s before "อีก 300 ม."). A place passed, or a stretch the truck is in, as before
    const pl = a => a.target !== undefined && a.target > t + 0.02, same = (a, b) => a.level === b.level && (a.prio || 0) === (b.prio || 0) && road(a) === road(b);
    if (active.length) { active.sort((a, b) => rank[b.level] - rank[a.level] || (b.prio || 0) - (a.prio || 0) || road(b) - road(a) || (pl(a) && pl(b) ? a.target - b.target : 0) || b.at - a.at);
      const top = active[0], soon = pl(top) && all.find(a => a.at > t && a.at - t <= 0.1 && same(a, top) && pl(a) && a.target < top.target - 0.02);
      return soon ? { a: soon, ahead: soon.at - t } : { a: top, ahead: 0 }; }
    // the yellow "อีก X" before a warning starts: at most 20 s ahead at the speed now (it was 5 km: "บางสัญญาณเตือนไกลมาก 5-6 โล", user
    // 17 Oct 23:49; line 3 round 4); none before "fuel runs out" (10 km) or the rest reminders
    const p = planAt(t), vNow = G.mode && !G.off && G.speed !== null && G.speed > 5 ? G.speed : (p.kind === "tier" ? p.hi : p.v), win = Math.max(0.3, vNow * BRK.pre / 3600);
    const next = all.find(a => a.at > t && a.at - t <= win && a.level !== "ok" && !/^(rest-|fout)/.test(a.id));
    return next ? { a: next, ahead: next.at - t } : null;
  }
  // the next escape ramp while going down the Pu Thon descent towards Kabin Buri (L6-03): shown from the start of the steep stretch
  // to the last ramp. Both ramps are on the left (median barrier on the right all the way down, Street View Feb 2025 — v2.5)
  function rampAhead(t) {
    if (S.dir !== "S" || !RAMPS.length) return null;
    const r = RUNS.find(x => x.sign < 0 && x.tier === "steep" && x.zone && x.zone.id === "putorn");
    const ts = RAMPS.map(td).sort((a, b) => a - b);
    if (!r || t < tierStart(r) || t > ts[ts.length - 1] + 0.05) return null;
    const nx = ts.find(x => x >= t - 0.05);
    return nx === undefined ? null : { t: nx, dist: Math.max(0, nx - t) };
  }
  // the checklist that opens by itself while parked at the check-in stop before the Pu Thon descent (line 6 L6-18, user, round 1),
  // the last place a driver can read before going down (line 3, round 2): air leak test with the engine off (RI CDL 5.3.3), leave in the
  // low gear and keep it (user: "ปกติออกเกียร์ 1–2"; line 2), brake in spells, retarder on a dry road only, rain, the ramps.
  // The speed range is left out: the sign on the screen shows it all the way down. Drowsy: rest here (Department of Disease Control,
  // 23 Dec 2024: "หากง่วงให้หยุดรถจอดในที่ปลอดภัย"); hours: if the descent would take the driver past 4 hours, rest here (s.103 bis, line 4)
  function restChecklist(hoursMs) {
    const rg = tierRange("steep"), gear = gearAdvice("steep"), zp = ZONES.find(z => z.id === "putorn");
    const r = RUNS.find(x => x.sign < 0 && x.tier === "steep" && x.zone === zp), downH = r ? r.len / ((rg[0] + rg[1]) / 2) : 0.75;
    const tired = (hoursMs || 0) / 3600e3 + downH >= 4;
    const steps = ["ลมเต็ม ดับเครื่อง 1 นาที เข็มลมแทบไม่ตก", gear ? "ออกตัว" + gearLabel() + " ค้างไว้ตลอดทางลง" : null, T.spells(rg), combo() ? T.noHandValve : T.dryBrake, T.rain(), T.ramp].filter(Boolean);
    if (steps.length < 6) steps.push(combo() ? T.emptyCombo : "เบรกร้อน มีกลิ่นไหม้ พักให้เย็นก่อน");
    return { title: "ก่อนลงเขา ศาลปู่โทน", line: tired ? "ขับมาเกือบ 4 ชม. พักที่นี่ก่อน" : "ง่วง พักที่นี่ก่อนลงเขา", steps };
  }
  // past the descent (quiet): hot brakes: stop and let them cool (ONAB, IRU); very hot: chock the wheels on level ground, no parking brake;
  // set it once they have cooled (RI CDL 5.4.8); a tractor must not hold the rig with the trailer hand valve (ONAB, GA 6.2) — line 3, round 2
  const afterSteps = () => ["เบรกร้อน มีกลิ่นไหม้ จอดพักจนเย็น", "เบรกร้อนจัด หนุนล้อที่ราบ ห้ามดึงเบรกมือ", "เบรกเย็นแล้ว ค่อยดึงเบรกมือ", combo() ? T.parkHandValve : null].filter(Boolean);
  // when-text for the banner: distance to the place, or what is left of the stretch
  function whenText(cur, t) {
    if (!cur) return "";
    const a = cur.a;
    if (/^rest-/.test(a.id)) return ""; // a reminder about time, not a place (v3.1, L6-28)
    if (a.target !== undefined && a.target - t > 0.05) return "อีก " + distText(a.target - t);
    if (cur.ahead > 0) return "อีก " + distText(cur.ahead);
    if (a.end !== undefined && a.end - t > 0.2) return "เหลืออีก " + distText(a.end - t);
    return "ตอนนี้";
  }

  // ---------- the route (v4.4): everything above that comes from the route's data, worked out again when the route changes ----------
  // (RT_NET.build sets the globals ROUTE_HI … HOT_DOH for the new route; the app's own state — GPS, voice, settings — stays)
  const ROUTE_HOOKS = []; // the other parts add what they keep from the route (ui.js: the search index of the places)
  function initRoute() {
    EV = ROUTE_ELEV.split(",").map(Number); NE = EV.length;
    COR = typeof CORRIDOR !== "undefined" ? CORRIDOR : { L: 107.2, wps: [{ d: 0, n: "ปักธงชัย", dest: true }, { d: 107.2, n: "กบินทร์บุรี", dest: true }], roads: [{ d0: 0, d1: 107.2, ref: "304" }], km: [{ d0: 0, d1: 107.2, k0: 272.2, k1: 165.0 }], towns: [] };
    L = COR.L;
    HI = (() => {
    const p = [[0, 0, 0]]; let j = 0, x = 0, y = 0;
    ROUTE_HI.enc.split(";").forEach(s => { const a = s.split(",").map(Number); j += a[0]; x += a[1]; y += a[2]; p.push([j * ROUTE_HI.bin, x, y]); });
    return { o: ROUTE_HI.o, p };
    })();
    NC = Math.round(L / STEP) + 1;
    CX = new Float64Array(NC); CY = new Float64Array(NC); CZ = new Float64Array(NC);
    (() => {
    let k = 1;
    for (let i = 0; i < NC; i++) {
      const d = Math.min(L, i * STEP);
      while (k < HI.p.length - 1 && HI.p[k][0] < d) k++;
      const a = HI.p[k - 1], b = HI.p[k], f = Math.max(0, Math.min(1, (d - a[0]) / ((b[0] - a[0]) || 1)));
      CX[i] = a[1] + (b[1] - a[1]) * f; CY[i] = a[2] + (b[2] - a[2]) * f; CZ[i] = elevAtD(d);
    }
    for (let pass = 0; pass < 2; pass++) {
      const x = CX.slice(), y = CY.slice();
      for (let i = 1; i < NC - 1; i++) { CX[i] = (x[i - 1] + 2 * x[i] + x[i + 1]) / 4; CY[i] = (y[i - 1] + 2 * y[i] + y[i + 1]) / 4; }
    }
    })();
    SEG = [];
    for (let i = 1; i < HI.p.length; i++) {
    const a = HI.p[i - 1], b = HI.p[i], dx = b[1] - a[1], dy = b[2] - a[2];
    SEG.push({ ax: a[1], ay: a[2], dx, dy, l2: (dx * dx + dy * dy) || 1, d0: a[0], d1: b[0], brg: (Math.atan2(dx, dy) * 180 / Math.PI + 360) % 360 });
    }
    // v4.9: the loops of the route (a joint that comes back along itself, NET_ROUTE.segs u), as SEG index ranges: the way out (iA-iM)
    // to the turn (the point of the loop furthest from where it starts) and the way back (iM-iB)
    UZ = []; UJ = null;
    ((typeof NET_ROUTE !== "undefined" && NET_ROUTE.segs) || []).forEach(sg => {
      if (!sg.u) return;
      const a = sg.off - sg.gap, b = sg.off, iA = SEG.findIndex(q => q.d1 > a + 1e-6), iB = SEG.findIndex(q => q.d1 > b + 1e-6); // (a piece across the end: the road after)
      if (iA < 0) return;
      const end = iB < 0 ? SEG.length : iB; let iM = iA, far = -1;
      for (let i = iA; i < end; i++) { const r = Math.hypot(SEG[i].ax - SEG[iA].ax, SEG[i].ay - SEG[iA].ay); if (r > far) { far = r; iM = i; } }
      // (v4.14, line 6 L6-102) a loop that crosses itself (Nong Khai E5.f>E4.t, Korat C2.t>A1.f): split it between the two points where it
      // comes nearest itself 0.3 km or more apart along it — the point furthest from the start can leave both branches on one side
      { let bp = null; for (let i = iA; i < end; i++) for (let k = i + 1; k < end; k++) { if (SEG[k].d0 - SEG[i].d0 < 0.3) continue;
          const dd = Math.hypot(SEG[k].ax - SEG[i].ax, SEG[k].ay - SEG[i].ay); if (dd < 40 && (!bp || dd < bp[2])) bp = [i, k, dd]; }
        if (bp) iM = Math.round((bp[0] + bp[1]) / 2); }
      if (end - iA >= 4) UZ.push({ iA, iM, iB: end, a, b });
    });
    ZONES = (COR.zones || []).map(z => Object.assign({}, z)); TUNNEL = COR.tunnel || null; RAMPS = COR.ramps || [];
    DESTS = COR.wps.filter(w => w.dest);
    POIS = (COR.dests || []).filter(p => p.S || p.N);
    TOWN_ZONES = COR.towns || []; buildRoadCaps();
    CV = { S: parseCurves(CURVES_S), N: parseCurves(CURVES_N) };
    INC = (typeof INC_DATA !== "undefined" ? INC_DATA : []).map(x => Object.assign({}, x, { date: thDate(x.iso) })).sort((a, b) => b.iso.localeCompare(a.iso));
    PLACE_NAMES = COR.places || [];
    OFFICIAL_HOT = COR.offhot || [];
    HOT_D = typeof HOT_DOH !== "undefined" ? HOT_DOH : { years: [2562, 2569], S: [], N: [] };
    HOTSPOTS_BY = { S: hotspotsFor("S"), N: hotspotsFor("N") };
    SIG_BY = { S: ((COR.signals || {}).S || []).slice().sort((a, b) => a - b), N: ((COR.signals || {}).N || []).slice().sort((a, b) => a - b) };
    INC_CL = (() => { const m = {}; INC.forEach(i => { if (!hasD(i)) return; const k = Math.round(i.d * 2) / 2; (m[k] = m[k] || { d: k, n: 0, dead: 0 }); m[k].n++; m[k].dead += i.deaths || 0; }); return Object.values(m); })();
    STA = (typeof STATIONS !== "undefined" ? STATIONS : []).filter(s => s.kind !== "fuel" || BIG_BRANDS.test((s.brand || "") + " " + (s.name || ""))).sort((a, b) => a.d - b.d);
    WGH = (typeof WEIGH !== "undefined" ? WEIGH : []).slice().sort((a, b) => a.d - b.d);
    ROUTE_HOOKS.forEach(f => f());
  }
  initRoute();
  // =====================================================================
  // road view: 2D from above, turned with the road (v4.58: the 3D view is gone)
  // =====================================================================
  const V = { cv: null, ctx: null, w: 0, h: 0, dpr: 1, t: 0, raf: 0, last: 0, lastDraw: 0, hx: 0, hy: 1, pois: [], pickTs: [], dragY: null, font: "sans-serif" };
  const EXAG = 2; // hills are drawn twice as high so grades read clearly
  const hex = h => [parseInt(h.slice(1, 3), 16), parseInt(h.slice(3, 5), 16), parseInt(h.slice(5, 7), 16)];
  const PALS = {
    dark: { sky0: "#05080d", sky1: "#1b2939", ground: "#121a15", band: "#18221b", road: "#3b434c", opp: "#2b3238", mid: "#735a22", steep: "#86302a", line: "#e6e9ec", yel: "#e0b43a", fog: "#1b2939", text: "#f1f3f5", halo: "rgba(5,8,13,.85)", truck: "#ffc20e", hills: "#142130", tree: "#1d2d22", trunk: "#141b16", stripe: "rgba(255,255,255,0.2)", water: "#1d3a55", deck: "#59626b", deckLo: "#3a4148", ballast: "#4a453f", steel: "#c9ced3", rail2: "#aab0b6", brg: "#2c7a52" },
    light: { sky0: "#8fbbe3", sky1: "#e3eef8", ground: "#c4cfb7", band: "#b7c5a6", road: "#68707a", opp: "#7f8790", mid: "#c99a35", steep: "#c4493f", line: "#ffffff", yel: "#f2c43d", fog: "#e3eef8", text: "#15191d", halo: "rgba(255,255,255,.9)", truck: "#ffb800", hills: "#a8bccb", tree: "#557f49", trunk: "#6b5a45", stripe: "rgba(255,255,255,0.42)", water: "#78aed3", deck: "#a3abb3", deckLo: "#848c94", ballast: "#8d8378", steel: "#e9ecef", rail2: "#3b4045", brg: "#3f9a68" }
  };
  let PAL = PALS.dark, PRGB = {};
  function setPalette() {
    let light = document.documentElement.dataset.theme === "light";
    if (!document.documentElement.dataset.theme) { try { light = matchMedia("(prefers-color-scheme: light)").matches; } catch (e) { /* default dark */ } }
    PAL = light ? PALS.light : PALS.dark; PRGB = {};
    ["ground", "band", "road", "opp", "mid", "steep", "fog", "tree", "water", "deck", "deckLo", "ballast", "brg"].forEach(k => { PRGB[k] = hex(PAL[k]); });
  }
  const clampT = t => Math.max(0, Math.min(L, t));
  const tp = t => ptD(sd(clampT(t)));
  function tdir(t) { const a = tp(t - 0.015), b = tp(t + 0.015); const x = b[0] - a[0], y = b[1] - a[1], l = Math.hypot(x, y) || 1; return [x / l, y / l]; }

  // things drawn along the road, in travel order
  function buildPOIs() {
    const P = [];
    STA.forEach(s => {
      if (!onRoute(s)) return;
      if (s.kind === "rest") { P.push({ t: stT(s), kind: "rest", side: stSide(s) || "L", label: "จุดพักรถ" }); return; }
      if (!fu().has(s)) return;
      P.push({ t: stT(s), kind: "fuel", side: stSide(s) || "L", label: (s.brand || stName(s)).replace(/^ปตท\.?\s*NGV\s*/, "ปตท. ").slice(0, 16), sid: s.id });
    });
    try { fuelStops().forEach(x => P.push({ t: x.t, kind: "fuel", side: x.side, label: x.s })); } catch (e) { /* (v4.75) none */ }
    if (S.dir === "S") RAMPS.forEach(d => P.push({ t: td(d), kind: "ramp", side: "L", label: "ทางหนีภัย" }));
    INC_CL.forEach(c => P.push({ t: td(c.d), kind: "inc", side: "M", n: c.n }));
    RUNS.forEach(r => P.push({ t: r.t0, kind: "grade", side: "L", sign: r.sign, tier: r.tier, label: fmt(r.p90, 0) + "%" }));
    if (TUNNEL) P.push({ t: Math.min(td(TUNNEL.d0), td(TUNNEL.d1)), kind: "tunnel", side: "C" });
    const pe = destPoi(); P.push({ t: endT() - 0.02, kind: "end", side: pe ? pe[S.dir].side : "L", label: endName() });
    // (v4.12, user 18 Oct 2026 13:56 "3") every traffic light on the picture, without a sound: the warning is still for a light past a
    // bend only (core.js) · ("1.ก") the rails across the road at a level crossing · (14:10 "เพิ่มสะพานและทางลอดด้วย") a bridge over
    // the road; the road's own bridges and underpasses (V.br) and the roads that join it (V.jx, "2") are drawn with the road
    const turnA = a => S.dir === "S" ? a : (a - 180 <= -180 ? a + 180 : a - 180);
    ((COR.signals || {})[S.dir] || []).forEach(d => P.push({ t: td(d), kind: "sig", side: "L" }));
    // (v4.50) and the lights the driver marked (src/pts.js ptSigD: within 40 m of the route, not one the data has within 60 m) — both ways
    { let my = []; try { my = ptSigD(); } catch (e) { my = []; } my.forEach(d => P.push({ t: td(d), kind: "sig", side: "L", mine: 1 })); }
    (COR.rail || []).forEach(x => P.push({ t: td(railD(x)), kind: "rail", side: "C", a: turnA(x.a == null ? 90 : x.a) }));
    (COR.gx || []).forEach(g => { if (g[2] === "O" || g[2] === "R" || g[2] === "W") P.push({ t: td(g[0]), kind: "over", side: "C", k: g[2], a: turnA(g[3] || 90) }); });
    // (v4.24, user 24 Oct 2026 07:20) a bridge or footbridge over the road lower than 5 m: its height on a sign at the left, red when the
    // truck (vehH) has less than VH_MARGIN under it (core.js warns then); on the screen only
    // (line 6 round 20, L6-177) one sign a bridge: the ways under one footbridge within 300 m are one, the lowest (as core.js's warning;
    // v4.24 draft: two "4.2" signs 84 m apart at Sikhio going north-east, their labels over each other in 2D)
    const CL = [];
    (((COR.clear || {})[S.dir]) || []).filter(x => x.k === "low" && x.h != null).map(x => ({ t: Math.min(td(x.d0), td(x.d1)), t1: Math.max(td(x.d0), td(x.d1)), h: x.h }))
      .sort((a, b) => a.t - b.t).forEach(x => { const q = CL[CL.length - 1]; if (q && x.t <= q.t1 + 0.3) { q.t1 = Math.max(q.t1, x.t1); q.h = Math.min(q.h, x.h); } else CL.push(x); });
    CL.forEach(x => P.push({ t: x.t, kind: "clr", side: "L", h: x.h, bad: x.h - vehH() < VH_MARGIN, label: "สูง " + fmt(x.h, 1) + " ม." }));
    V.br = (COR.gx || []).filter(g => g[2][0] === "B" || g[2] === "U").map(g => { const a = td(g[0]), b = td(g[1]); return { t0: Math.min(a, b), t1: Math.max(a, b), k: g[2] }; }).sort((a, b) => a.t0 - b.t0);
    V.br.forEach(b => { if (b.k === "U") P.push({ t: b.t0, kind: "tunnel", side: "C" }); });
    V.jx = (COR.jx || []).map(j => ({ t: td(j[0]), a: turnA(j[1]), c: j[2] })).sort((a, b) => a.t - b.t);
    // (line 6 round 16) the roads of the network that leave here (COR.br, net.js): their real line, green, with the road's number — so
    // they read apart from the other side roads. A U-turn: only the turn (on, it runs on the other carriageway)
    V.brs = ((COR.br || {})[S.dir] || []).filter(b => b.g && b.g.length > 1).map(b => { const t = td(b.d); let g = b.g;
      if (b.side === "U") { let acc = 0; g = g.filter((p, i) => { if (i) acc += Math.hypot(p[0] - g[i - 1][0], p[1] - g[i - 1][1]); return acc <= 160; }); }
      // (no number plate where a pump, a rest stop, the place to go, a light or a level crossing is within 200 m: their labels come first)
      const busy = P.some(p => ["fuel", "rest", "end", "sig", "rail", "ramp"].includes(p.kind) && Math.abs(p.t - t) < 0.2);
      return { t, g, z: tp(t)[2], ref: busy ? "" : b.ref, side: b.side }; }).sort((a, b) => a.t - b.t);
    // (v4.16, user 22 Oct 2026 06:38 "3.อยากให้ทางสมจริงด้วย เช่น ทางจริงทีกี่เลนก็แสดงตามจริงเลย") the road's own lanes: the Department's
    // counts (COR.lanes: both ways, median, lane width; a ramp piece one lane one way), as stretches of t. An odd count's extra lane goes to
    // the way that climbs there (a climbing lane), else the other way. (L6-119) COR.lanesV: a joint's own lanes (one ramp lane only where
    // its road has no name)
    V.ln = (COR.lanesV || COR.lanes || []).map(x => { const a = td(x[0]), b = td(x[1]), t0 = Math.min(a, b), t1 = Math.max(a, b), n = x[2], w = x[5] || 3.5, ramp = !!x[6];
      let k = 1, ko = 0; if (!ramp && n > 1) { k = Math.floor(n / 2); ko = n - k; if (n % 2 && tp(t1)[2] > tp(t0)[2] + 2) { k++; ko--; } }
      return { t0, t1, k, ko, w, div: ramp ? 0 : x[3], dw: !ramp && x[3] ? Math.max(0.6, x[4] || 0) : 0 }; }).sort((a, b) => a.t0 - b.t0);
    V.pois = P.sort((a, b) => a.t - b.t);
  }
  // the cross-section at t: offsets from the route's line, + to the left (traffic keeps left): our lanes from xl to xr, the other way's
  // from oL to oR. A divided road: the line is our carriageway's middle; one not divided: the line is the road's middle (the centre line).
  // No data (a town road, 304/331): the picture as before v4.16, two lanes each way and a median
  const XS0 = { k: 2, ko: 2, w: 3.6, div: 1, dw: 5.9, xl: 3.6, xr: -3.6, oL: -9.5, oR: -16.5, und: false };
  function xsAt(t) {
    const A = V.ln || []; let lo = 0, hi = A.length - 1, z = null;
    while (lo <= hi) { const m = (lo + hi) >> 1; if (A[m].t1 < t) lo = m + 1; else if (A[m].t0 > t) hi = m - 1; else { z = A[m]; break; } }
    if (!z) return XS0;
    if (!z.xs) { const und = !z.div && z.ko > 0, xl = und ? z.w * z.k : z.w * z.k / 2, xr = und ? 0 : -z.w * z.k / 2, oL = und ? 0 : xr - z.dw;
      z.xs = { k: z.k, ko: z.ko, w: z.w, div: z.div, dw: z.dw, xl, xr, oL, oR: oL - z.w * z.ko, und }; }
    return z.xs;
  }
  const farR = x => (x.ko ? x.oR : x.xr); // the right edge of the paved road

  function sizeView() {
    if (!V.cv) return;
    if (!V.sc) { V.sc = $("ahead"); V.sctx = V.sc.getContext("2d"); }
    const dk = document.querySelector(".dock"); V.dockH = dk ? dk.offsetHeight : 0;
    // the sign, gear plate and speed sit just above the bottom panel, whose height follows its text size (v2.5)
    if (dk && V.dockH) $("stage").style.setProperty("--dock-h", V.dockH + "px");
    const r = V.cv.getBoundingClientRect(); if (!r.width) return;
    V.dpr = V.save ? 1 : Math.min(2, window.devicePixelRatio || 1);   // (v4.54 "ง.": 1x pixels when saving the battery)
    V.w = r.width; V.h = r.height;
    V.cv.width = Math.round(r.width * V.dpr); V.cv.height = Math.round(r.height * V.dpr);
    drawView();
  }
  function drawView() {
    if (!V.ctx || !V.w) return;
    const ctx = V.ctx; ctx.setTransform(V.dpr, 0, 0, V.dpr, 0, 0);
    // heading: smoothed look-ahead along the road
    const A = tp(V.t - 0.03), B = tp(V.t + 0.25);
    let hx = B[0] - A[0], hy = B[1] - A[1]; const hl = Math.hypot(hx, hy) || 1; hx /= hl; hy /= hl;
    const k = V.lastDraw && G.mode ? 0.25 : 1; V.hx += (hx - V.hx) * k; V.hy += (hy - V.hy) * k; const nl = Math.hypot(V.hx, V.hy) || 1; V.hx /= nl; V.hy /= nl;
    draw2d(ctx, V.w, V.h); // (v4.58, user 12 Nov 2026 08:46 "ตัด 3D ออกทั้งหมด": 2D only)
    drawStrip();
    V.lastDraw = performance.now();
  }

  function label(ctx, s, x, y, size, col) {
    ctx.font = "600 " + size + "px " + V.font;
    ctx.textAlign = "center"; ctx.textBaseline = "bottom"; ctx.lineJoin = "round";
    ctx.lineWidth = 3.5; ctx.strokeStyle = PAL.halo; ctx.strokeText(s, x, y); ctx.fillStyle = col; ctx.fillText(s, x, y);
  }
  // round badge with a small symbol
  function poiBadge(ctx, p, x, y, r) {
    const pick = p.kind === "fuel" && V.pickTs.some(x => Math.abs(p.t - x) < 0.05);
    if (p.kind === "sig") { // (v4.12) a traffic light: a dark head with the red lamp lit
      const w = r * 1.05, hh = r * 2.1; ctx.fillStyle = "#15181b"; ctx.strokeStyle = "#e9ecef"; ctx.lineWidth = Math.max(1, r / 7);
      ctx.beginPath(); ctx.rect(x - w / 2, y - hh / 2, w, hh); ctx.fill(); ctx.stroke();
      [["#ff4b3e", 1], ["#f2b01e", 0.45], ["#2fbf71", 0.45]].forEach((L, k) => { ctx.globalAlpha = L[1]; ctx.beginPath(); ctx.arc(x, y - hh / 2 + hh * (0.2 + k * 0.3), w * 0.3, 0, Math.PI * 2); ctx.fillStyle = L[0]; ctx.fill(); });
      ctx.globalAlpha = 1; return;
    }
    if (p.kind === "rail") { // (v4.12) a level crossing: the crossbuck
      ctx.beginPath(); ctx.arc(x, y, r, 0, Math.PI * 2); ctx.fillStyle = "#ffffff"; ctx.fill(); ctx.lineWidth = Math.max(1.5, r / 6); ctx.strokeStyle = "#e5483d"; ctx.stroke();
      ctx.lineWidth = Math.max(1.5, r / 4); ctx.beginPath(); ctx.moveTo(x - r * 0.55, y - r * 0.55); ctx.lineTo(x + r * 0.55, y + r * 0.55); ctx.moveTo(x + r * 0.55, y - r * 0.55); ctx.lineTo(x - r * 0.55, y + r * 0.55); ctx.stroke(); return;
    }
    const col = { fuel: pick ? "#f2b01e" : "#3b82c4", rest: "#2f9e6a", ramp: "#2f9e6a", inc: "#e5483d", grade: p.tier === "steep" ? "#e5483d" : "#e0a01e", end: "#e8ebee", clr: p.bad ? "#e5483d" : "#e0a01e" }[p.kind] || "#888";
    ctx.beginPath();
    if (p.kind === "grade") { ctx.moveTo(x, y - r * 1.1); ctx.lineTo(x + r * 1.1, y); ctx.lineTo(x, y + r * 1.1); ctx.lineTo(x - r * 1.1, y); ctx.closePath(); }
    else if (p.kind === "inc") { ctx.moveTo(x, y - r * 0.95); ctx.lineTo(x + r * 0.95, y + r * 0.75); ctx.lineTo(x - r * 0.95, y + r * 0.75); ctx.closePath(); }
    else ctx.arc(x, y, r, 0, Math.PI * 2);
    ctx.fillStyle = col; ctx.fill(); ctx.lineWidth = Math.max(1.5, r / 6); ctx.strokeStyle = "#fff"; ctx.stroke();
    const ink = p.kind === "end" || pick ? "#111417" : "#fff";
    ctx.fillStyle = ink; ctx.strokeStyle = ink; ctx.textAlign = "center"; ctx.textBaseline = "middle";
    const fs = Math.round(r * 1.05);
    if (p.kind === "fuel") { // pump
      const s = r * 0.9; ctx.fillRect(x - s * 0.42, y - s * 0.45, s * 0.5, s * 0.95);
      ctx.fillStyle = col; ctx.fillRect(x - s * 0.32, y - s * 0.35, s * 0.3, s * 0.25); ctx.fillStyle = ink;
      ctx.lineWidth = Math.max(1, s * 0.1); ctx.beginPath(); ctx.moveTo(x + s * 0.08, y - s * 0.2); ctx.lineTo(x + s * 0.35, y - s * 0.05); ctx.lineTo(x + s * 0.35, y + s * 0.35); ctx.stroke();
    } else if (p.kind === "rest") { ctx.font = "700 " + fs + "px sans-serif"; ctx.fillText("P", x, y + 1); }
    else if (p.kind === "ramp") { ctx.font = "700 " + fs + "px sans-serif"; ctx.fillText("↰", x, y + 1); }
    else if (p.kind === "inc") { ctx.font = "800 " + Math.round(r * 0.95) + "px sans-serif"; ctx.fillText(p.n > 1 ? String(p.n) : "!", x, y + r * 0.2); }
    else if (p.kind === "grade") { ctx.font = "800 " + Math.round(r * 0.8) + "px sans-serif"; ctx.fillStyle = "#fff"; ctx.fillText((p.sign < 0 ? "↓" : "↑") + p.label, x, y + 1); }
    else if (p.kind === "end") { ctx.font = "800 " + Math.round(r * 0.8) + "px sans-serif"; ctx.fillText("ถึง", x, y + 1); }
    else if (p.kind === "clr") { ctx.font = "800 " + Math.round(r * 0.78) + "px sans-serif"; ctx.fillStyle = "#fff"; ctx.fillText(fmt(p.h, 1), x, y + 1); }
  }

  // ---------- up and down, 3 km behind and 3 km ahead, the truck in the middle (user, 17 Oct 2026: "ให้จุดที่เราอยู่ไปอยู่ตรงกลาง
  // และเพิ่มทางที่ผ่านมาด้วย ... หน้าหลังอย่างละ 3 กิโล"): the road already driven is drawn faint; badges only for what is ahead ----------
  const STRIP_KM = 5; // v4.3 (user 17 Oct 2026 23:49): 5 km back and 5 km ahead (was 3)
  function drawStrip() {
    const cv = V.sc; if (!cv) return;
    const r = cv.getBoundingClientRect(); if (!r.width) return;
    const W = r.width, H = r.height;
    if (cv.width !== Math.round(W * V.dpr) || cv.height !== Math.round(H * V.dpr)) { cv.width = Math.round(W * V.dpr); cv.height = Math.round(H * V.dpr); }
    const ctx = V.sctx; ctx.setTransform(V.dpr, 0, 0, V.dpr, 0, 0); ctx.clearRect(0, 0, W, H);
    const now = V.t, t0 = now - STRIP_KM, t1 = now + STRIP_KM, pl = 10, pr = 10, top = 30, bot = 15;
    const X = t => pl + (t - t0) / (t1 - t0) * (W - pl - pr);
    // only where there is road: near the start or the end of the route the line stops short of the edge
    const a0 = Math.max(0, t0), a1 = Math.min(L, t1), pts = []; let eMin = 1e9, eMax = -1e9;
    for (let t = a0; t <= a1 + 1e-6; t += 0.05) { const e = elevAtD(sd(clampT(t))); pts.push([t, e]); eMin = Math.min(eMin, e); eMax = Math.max(eMax, e); }
    if (pts.length < 2) return;
    const span = Math.max(50, eMax - eMin) * 1.12, mid = (eMax + eMin) / 2, lo = mid - span / 2, hi = mid + span / 2;
    const Y = e => top + (hi - e) / (hi - lo) * (H - top - bot);
    const xn = X(now);
    // ground under the line: brighter ahead
    ctx.beginPath(); ctx.moveTo(X(pts[0][0]), H - bot);
    pts.forEach(p => ctx.lineTo(X(p[0]), Y(p[1]))); ctx.lineTo(X(pts[pts.length - 1][0]), H - bot); ctx.closePath();
    const g = ctx.createLinearGradient(0, top, 0, H - bot); g.addColorStop(0, "rgba(220,228,236,0.28)"); g.addColorStop(1, "rgba(220,228,236,0.04)");
    ctx.save(); ctx.clip(); ctx.fillStyle = g; ctx.fillRect(xn, 0, W - xn, H); ctx.globalAlpha = 0.45; ctx.fillRect(0, 0, xn, H); ctx.restore();
    // the line, coloured by how steep; the part already driven faint
    // one path per stretch of the same colour (a faint line drawn piece by piece would show beads where the round ends overlap)
    ctx.lineCap = "round"; ctx.lineJoin = "round";
    const runs = [];
    for (let i = 1; i < pts.length; i++) {
      const tm = (pts[i - 1][0] + pts[i][0]) / 2, key = (tierAt(tm) || "") + (tm < now ? "-" : "+"), last = runs[runs.length - 1];
      if (last && last.key === key) last.p.push(pts[i]); else runs.push({ key, p: [pts[i - 1], pts[i]] });
    }
    runs.forEach(r => {
      const tier = r.key.slice(0, -1);
      ctx.globalAlpha = r.key.endsWith("-") ? 0.4 : 1;
      ctx.strokeStyle = tier === "steep" ? "#ff5d50" : tier === "mid" ? "#ffc20e" : "#d5dce2"; ctx.lineWidth = tier === "steep" ? 5 : 3;
      ctx.beginPath(); r.p.forEach((q, j) => j ? ctx.lineTo(X(q[0]), Y(q[1])) : ctx.moveTo(X(q[0]), Y(q[1]))); ctx.stroke();
    });
    ctx.globalAlpha = 1;
    // km ticks both ways from the truck
    ctx.font = "600 11px " + V.font; ctx.textBaseline = "alphabetic"; ctx.fillStyle = "#aeb7bf";
    for (let k = -STRIP_KM; k <= STRIP_KM; k++) {
      const t = now + k; if (!k || t < -0.05 || t > L + 0.05) continue;
      const x = X(t), last = Math.abs(k) === STRIP_KM; ctx.fillRect(x - 0.5, H - bot + 1, 1, 4);
      ctx.textAlign = last ? (k < 0 ? "left" : "right") : "center"; ctx.fillText(last ? STRIP_KM + " กม." : String(Math.abs(k)), last ? x + (k < 0 ? -6 : 6) : x, H - 2);
    }
    // places on the way (ahead only)
    const rank = { fuel: 0, rest: 0, ramp: 0, end: 0, rail: 1, grade: 1, inc: 2, sig: 3 }, used = [];
    V.pois.filter(p => p.t > now + 0.02 && p.t <= t1 && rank[p.kind] !== undefined).sort((a, b) => rank[a.kind] - rank[b.kind] || a.t - b.t).forEach(p => {
      const x = X(p.t), gap = p.kind === "sig" ? 11 : 17; if (used.some(u => Math.abs(u - x) < gap)) return; used.push(x);
      const e = elevAtD(sd(clampT(p.t))), y = Math.max(top - 4, Math.min(Y(e) - 13, H - bot - 14));
      poiBadge(ctx, p, x, y, p.kind === "inc" ? 7.5 : p.kind === "sig" ? 5.5 : 8.5);
    });
    // you are here
    const yn = Y(elevAtD(sd(clampT(now))));
    ctx.strokeStyle = "rgba(255,255,255,0.55)"; ctx.setLineDash([3, 3]); ctx.lineWidth = 1; ctx.beginPath(); ctx.moveTo(xn, 6); ctx.lineTo(xn, H - bot); ctx.stroke(); ctx.setLineDash([]);
    ctx.beginPath(); ctx.arc(xn, yn, 6, 0, Math.PI * 2); ctx.fillStyle = "#ffc20e"; ctx.fill(); ctx.lineWidth = 2; ctx.strokeStyle = "#111417"; ctx.stroke();
    // left half: what is behind · right half: what the next 5 km does (shrinks the type if a narrow screen needs it)
    ctx.textBaseline = "top"; ctx.textAlign = "left"; ctx.font = "600 12px " + V.font; ctx.fillStyle = "#8d969e";
    if (now > 0.3) ctx.fillText("ผ่านมา", pl, 7);
    const end = Math.min(L, now + STRIP_KM), dE = elevAtD(sd(end)) - elevAtD(sd(clampT(now)));
    let gmax = 0; for (let t = now; t <= end; t += 0.1) { const gg = gradeWin(t); if (Math.abs(gg) > Math.abs(gmax)) gmax = gg; }
    if (end - now < 0.1) return;
    const what = Math.abs(dE) < 15 ? (Math.abs(gmax) >= 3 ? "ขึ้นลงสลับกัน" : "ทางเรียบ") : (dE < 0 ? "ลง " : "ขึ้น ") + fmt0(Math.abs(dE)) + " ม.";
    const steep = Math.abs(gmax) >= 3 ? " ชันสุด " + fmt(Math.abs(gmax), 0) + "%" : "", room = W - pr - (xn + 9);
    let fs = 13; ctx.font = "600 " + fs + "px " + V.font;
    while (fs > 10 && ctx.measureText(what + steep).width > room) { fs--; ctx.font = "600 " + fs + "px " + V.font; }
    ctx.fillStyle = "#eef1f4"; ctx.fillText(what, xn + 9, 6);
    if (steep) { ctx.fillStyle = (gmax < 0 ? -gmax >= 5 : gmax >= 6) ? "#ff8a80" : "#ffc20e"; // (P126) red: a descent from 5 %, a climb from 6 %
      ctx.fillText(steep, xn + 9 + ctx.measureText(what).width, 6); }
  }

  // ---------- 2D ----------
  // (v4.50, user 6 Nov 2026 14:05 "อยากเห็นใน maps แบบนี้ ลดเหลือแค่ 2 D พอ"): a street map under the road, as a phone map app's 2D view —
  // OpenStreetMap's own tiles (Thai names), turned with the truck (heading up), the route on it in blue (amber / red on the grades as
  // before). The tiles need the internet: without them (no signal, the preview) the plain ground as before, the tiles the phone already has
  // first (a tile's parent drawn while it loads). Off the route (GPS), the map follows the truck itself, not its last place on the route.
  // The scale follows the speed: about 700 m ahead parked, 1.8 km at 80 km/h
  // (the tests, under a browser driven by a script: no tiles unless RT_TILE_URL says where — no network in the tests, and no load on OSM's
  // servers; a run of failures (no signal) waits a minute before the next try)
  const TILE = { url: window.RT_TILE_URL || (navigator.webdriver ? "" : "https://tile.openstreetmap.org/{z}/{x}/{y}.png"), c: new Map(), busy: 0, raf: 0, failN: 0, pause: 0 };
  const llLoc = (la, lo) => [lo * KX - HI.o[0], la * KY - HI.o[1]];
  const locLL = (x, y) => [(y + HI.o[1]) / KY, (x + HI.o[0]) / KX];
  const mx = (lo, z) => (lo + 180) / 360 * Math.pow(2, z);
  const my = (la, z) => { const f = la * Math.PI / 180; return (1 - Math.log(Math.tan(f) + 1 / Math.cos(f)) / Math.PI) / 2 * Math.pow(2, z); };
  const mlon = (x, z) => x / Math.pow(2, z) * 360 - 180;
  const mlat = (y, z) => Math.atan(Math.sinh(Math.PI * (1 - 2 * y / Math.pow(2, z)))) * 180 / Math.PI;
  function tileGet(z, x, y, fetch) {
    const k = z + "/" + x + "/" + y; let e = TILE.c.get(k);
    if (e && e.bad && Date.now() - e.at > 30000 && fetch) { TILE.c.delete(k); e = null; }
    if (e) { TILE.c.delete(k); TILE.c.set(k, e); return e; }
    if (!fetch || !TILE.url || TILE.busy >= 6 || navigator.onLine === false || Date.now() < TILE.pause) return null;
    e = { img: new Image(), ok: false, bad: false, at: 0 }; TILE.busy++;
    e.img.onload = () => { e.ok = true; TILE.busy--; TILE.failN = 0; if (!TILE.raf) TILE.raf = requestAnimationFrame(() => { TILE.raf = 0; drawView(); try { if (MP.el && !MP.el.hidden) mapReq(); } catch (er) { /* no map page yet */ } }); };
    e.img.onerror = () => { e.bad = true; e.at = Date.now(); TILE.busy--; if (++TILE.failN >= 6) { TILE.failN = 0; TILE.pause = Date.now() + 60000; } };
    e.img.src = TILE.url.replace("{z}", z).replace("{x}", x).replace("{y}", y);
    TILE.c.set(k, e); if (TILE.c.size > 400) TILE.c.delete(TILE.c.keys().next().value);
    return e;
  }
  // the tiles under the screen: toS local metres -> screen, fromS back. true when at least one tile (or its parent) was drawn
  function drawTiles(ctx, W, H, s, toS, fromS) {
    const c = locLL(...fromS(W / 2, H / 2)), z = Math.max(5, Math.min(18, Math.round(Math.log2(s * 156543.03 * Math.cos(c[0] * Math.PI / 180)) + 0.2)));
    let x0 = 1e9, x1 = -1e9, y0 = 1e9, y1 = -1e9;
    [[0, 0], [W, 0], [0, H], [W, H]].forEach(q => { const l = locLL(...fromS(q[0], q[1])), tx = mx(l[1], z), ty = my(l[0], z);
      x0 = Math.min(x0, tx); x1 = Math.max(x1, tx); y0 = Math.min(y0, ty); y1 = Math.max(y1, ty); });
    x0 = Math.floor(x0); x1 = Math.floor(x1); y0 = Math.floor(y0); y1 = Math.floor(y1);
    if ((x1 - x0 + 1) * (y1 - y0 + 1) > 64) return false;
    const dark = PAL === PALS.dark; let n = 0;
    ctx.save(); if (dark && "filter" in ctx) ctx.filter = "invert(1) hue-rotate(180deg) brightness(0.82) contrast(0.88)";
    for (let ty = y0; ty <= y1; ty++) for (let tx = x0; tx <= x1; tx++) {
      let e = tileGet(z, tx, ty, true), sx = 0, sy = 0, sw = 256;
      if (!e || !e.ok) { const p = tileGet(z - 1, tx >> 1, ty >> 1, false); if (!p || !p.ok) continue; e = p; sx = (tx & 1) * 128; sy = (ty & 1) * 128; sw = 128; }
      const corner = (ax, ay) => { const l = [mlat(ay, z), mlon(ax, z)], q = llLoc(l[0], l[1]); return toS(q[0], q[1]); };
      const P0 = corner(tx, ty), P1 = corner(tx + 1, ty), P2 = corner(tx, ty + 1);
      ctx.save(); ctx.transform((P1[0] - P0[0]) / 256, (P1[1] - P0[1]) / 256, (P2[0] - P0[0]) / 256, (P2[1] - P0[1]) / 256, P0[0], P0[1]);
      try { ctx.drawImage(e.img, sx, sy, sw, sw, -0.6, -0.6, 257.2, 257.2); n++; } catch (er) { /* a broken image */ }
      ctx.restore();
    }
    ctx.restore();
    return n > 0;
  }
  function draw2d(ctx, W, H) {
    // the scale: (v4.58, user 12 Nov 2026 08:46 "เห็นทางล่วงหน้าแค่ 1 กิโลเมตร อยากปรับเป็น 2 กิโลเมตร"; v4.59, user 14:01 "เพิ่มระยะทางล่วงหน้า
    // จาก 2 กิโลเมตรเป็น 3 กิโลเมตร") the metres ahead from the truck to under the top row (60 px), by the speed (eased): 3 km from 60 km/h
    // (and not driving), 1 km standing still. V.span: the metres in 70 % of the height, as before (dragging the road uses it)
    const v = G.mode && G.speed !== null ? G.speed : 60, want = Math.max(1000, Math.min(3000, 600 + v * 40));
    V.ahead = V.ahead ? V.ahead + (want - V.ahead) * 0.05 : want;
    const ox = W / 2, oy = Math.min(H * 0.76, H - (V.dockH || 0) - 40), s = Math.max(40, oy - 60) / V.ahead; V.span = (H * 0.7) / s;
    // off the route (GPS): the map is on the truck, turned with the way it moves
    const free = G.mode === "gps" && G.ll && (G.off || G.pending) && HI;
    let T0 = tp(V.t), hx = V.hx, hy = V.hy;
    if (free) { const q = llLoc(G.ll[0], G.ll[1]); T0 = [q[0], q[1], T0[2]]; const hd = myHeading();
      if (hd !== null) { const a = hd * Math.PI / 180; V.fx = V.fx == null ? Math.sin(a) : V.fx + (Math.sin(a) - V.fx) * 0.3; V.fy = V.fy == null ? Math.cos(a) : V.fy + (Math.cos(a) - V.fy) * 0.3; }
      if (V.fx != null) { const l = Math.hypot(V.fx, V.fy) || 1; hx = V.fx / l; hy = V.fy / l; } }
    else { V.fx = hx; V.fy = hy; }
    const toS = (x, y) => { const dx = x - T0[0], dy = y - T0[1]; return [ox + (dx * hy - dy * hx) * s, oy - (dx * hx + dy * hy) * s]; };
    const fromS = (X, Y) => { const u = (X - ox) / s, w = (oy - Y) / s; return [T0[0] + u * hy + w * hx, T0[1] - u * hx + w * hy]; };
    ctx.fillStyle = PAL.ground; ctx.fillRect(0, 0, W, H);
    let map = false; try { map = drawTiles(ctx, W, H, s, toS, fromS); } catch (e) { map = false; }
    V.mapOn = map;
    // faint distance rings every 500 m (no map only)
    if (!map) { ctx.strokeStyle = PAL.band; ctx.lineWidth = 1; [500, 1000, 1500, 2000, 2500, 3000].forEach(r => { ctx.beginPath(); ctx.arc(ox, oy, r * s, 0, Math.PI * 2); ctx.stroke(); }); }
    const t0 = Math.max(0, V.t - 0.5), t1 = Math.min(L, V.t + 3.8), ts = [];
    for (let t = t0; t < t1; t += 0.02) ts.push(t); ts.push(t1);
    const P = ts.map(t => { const c = tp(t); return toS(c[0], c[1]); });
    const w = map ? Math.max(8, 10 * s) : Math.max(9, 14 * s);
    ctx.lineCap = "round"; ctx.lineJoin = "round";
    if (!map) {
      // (v4.12) the roads that join this one, under it
      (V.jx || []).forEach(j => { if (j.t < t0 || j.t > t1) return; const c = tp(j.t), dv = tdir(j.t), h = Math.atan2(dv[0], dv[1]) + j.a * Math.PI / 180, ux = Math.sin(h), uy = Math.cos(h);
        const a0 = toS(c[0], c[1]), a1 = toS(c[0] + ux * 130, c[1] + uy * 130); ctx.strokeStyle = j.c === 2 ? PAL.opp : PAL.road; ctx.globalAlpha = 0.9;
        ctx.lineWidth = Math.max(3, (j.c === 0 ? 0.8 : j.c === 1 ? 0.65 : 0.5) * w); ctx.beginPath(); ctx.moveTo(a0[0], a0[1]); ctx.lineTo(a1[0], a1[1]); ctx.stroke(); ctx.globalAlpha = 1; });
      // (line 6 round 16) the roads of the network that leave here: green, under the road, the number at its end
      (V.brs || []).forEach(b => { if (b.t < t0 - 0.5 || b.t > t1 + 0.3) return; const Q = b.g.map(p => toS(p[0], p[1]));
        ctx.strokeStyle = PAL.brg; ctx.lineWidth = Math.max(4, 0.75 * w); ctx.beginPath(); Q.forEach((q, i) => i ? ctx.lineTo(q[0], q[1]) : ctx.moveTo(q[0], q[1])); ctx.stroke();
        const e = Q[Math.min(Q.length - 1, Math.max(1, Math.round(Q.length * 0.6)))]; if (b.ref) label(ctx, isHwy(b.ref) ? "ทล." + b.ref : rdName(b.ref), e[0], e[1] - 8, 13, PAL.text); });
    }
    // (v4.50) the way in past the end of the app's roads (src/tails.js) and a recorded way being driven: blue, under the route
    const extra = [];
    try { const pp = typeof destPoi === "function" ? destPoi() : null, tl = pp && typeof TAILS !== "undefined" && TAILS[pp.id]; if (tl) extra.push(tl.P || (tl.P = trkUnpack(tl.p))); } catch (e) { /* none */ }
    try { if (TRK.rp) extra.push(TRK.rp.P); } catch (e) { /* none */ }
    extra.forEach(Q0 => { const Q = Q0.map(q => { const l = llLoc(q[0], q[1]); return toS(l[0], l[1]); });
      [[w + 3, map ? "#1d3f9e" : PAL.opp], [w, map ? "#4f7cff" : "#5b8def"]].forEach(([lw, col]) => { ctx.strokeStyle = col; ctx.lineWidth = lw; ctx.beginPath(); Q.forEach((q, i) => i ? ctx.lineTo(q[0], q[1]) : ctx.moveTo(q[0], q[1])); ctx.stroke(); }); });
    ctx.strokeStyle = map ? "#1d3f9e" : PAL.opp; ctx.lineWidth = map ? w + 3 : w + 6; ctx.beginPath(); P.forEach((p, i) => i ? ctx.lineTo(p[0], p[1]) : ctx.moveTo(p[0], p[1])); ctx.stroke();
    let i = 0;
    while (i < P.length - 1) { // runs of the same colour
      const tier = tierAt(ts[i]); let j = i + 1; while (j < P.length - 1 && tierAt(ts[j]) === tier) j++;
      ctx.strokeStyle = tier === "steep" ? PAL.steep : tier === "mid" ? PAL.mid : map ? "#4f7cff" : PAL.road; ctx.lineWidth = w;
      ctx.beginPath(); for (let k = i; k <= j; k++) k === i ? ctx.moveTo(P[k][0], P[k][1]) : ctx.lineTo(P[k][0], P[k][1]); ctx.stroke();
      i = j;
    }
    // steep runs get light dashes across, so they read without colour (L6-12)
    ctx.save(); ctx.setLineDash([3, 9]); ctx.strokeStyle = PAL.stripe; ctx.lineWidth = w; ctx.lineCap = "butt";
    for (i = 0; i < P.length - 1;) { const tier = tierAt(ts[i]); let j = i + 1; while (j < P.length - 1 && tierAt(ts[j]) === tier) j++; if (tier === "steep") { ctx.beginPath(); for (let k = i; k <= j; k++) k === i ? ctx.moveTo(P[k][0], P[k][1]) : ctx.lineTo(P[k][0], P[k][1]); ctx.stroke(); } i = j; }
    ctx.restore();
    if (!map) { ctx.setLineDash([8, 10]); ctx.strokeStyle = PAL.line; ctx.lineWidth = 1.4; ctx.beginPath(); P.forEach((p, k) => k ? ctx.lineTo(p[0], p[1]) : ctx.moveTo(p[0], p[1])); ctx.stroke(); ctx.setLineDash([]); }
    // (v4.12) the road's own bridges (a light edge each side), bridges over it and rails across it (bars at their angle)
    (V.br || []).forEach(b => { if (b.t1 < t0 || b.t0 > t1) return; const q0 = Math.max(t0, b.t0), q1 = Math.min(t1, b.t1);
      [1, -1].forEach(sd2 => { ctx.strokeStyle = b.k === "U" ? "#8a939c" : PAL.steel; ctx.lineWidth = 2; if (b.k === "U") ctx.setLineDash([5, 4]); ctx.beginPath();
        for (let t = q0; t <= q1 + 1e-6; t += 0.01) { const c = tp(Math.min(t, q1)), dv = tdir(Math.min(t, q1)), o = sd2 * (w / s / 2 + 5), q = toS(c[0] - dv[1] * o, c[1] + dv[0] * o); t === q0 ? ctx.moveTo(q[0], q[1]) : ctx.lineTo(q[0], q[1]); }
        ctx.stroke(); ctx.setLineDash([]); }); });
    V.pois.forEach(p => { if ((p.kind !== "over" && p.kind !== "rail") || p.t < t0 || p.t > t1) return;
      const c = tp(p.t), dv = tdir(p.t), h = Math.atan2(dv[0], dv[1]) + p.a * Math.PI / 180, ux = Math.sin(h), uy = Math.cos(h), L2 = Math.min(120, Math.max(55, 40 / Math.max(0.3, Math.abs(Math.sin(p.a * Math.PI / 180)))));
      const a0 = toS(c[0] - ux * L2, c[1] - uy * L2), a1 = toS(c[0] + ux * L2, c[1] + uy * L2);
      ctx.lineCap = "butt"; ctx.strokeStyle = p.kind === "rail" ? PAL.rail2 : PAL.deck; ctx.lineWidth = p.kind === "rail" ? 5 : p.k === "W" ? 5 : 9; ctx.beginPath(); ctx.moveTo(a0[0], a0[1]); ctx.lineTo(a1[0], a1[1]); ctx.stroke();
      if (p.kind === "rail") { ctx.setLineDash([2, 4]); ctx.strokeStyle = PAL.steel; ctx.lineWidth = 7; ctx.beginPath(); ctx.moveTo(a0[0], a0[1]); ctx.lineTo(a1[0], a1[1]); ctx.stroke(); ctx.setLineDash([]); }
      ctx.lineCap = "round"; });
    V.pois.forEach(p => {
      if (p.t < t0 || p.t > t1 || p.kind === "tunnel" || p.kind === "over" || p.kind === "rail") return;
      const c = tp(p.t), dv = tdir(p.t), off = (p.side === "L" ? 1 : p.side === "R" ? -1.6 : p.side === "M" ? -0.6 : 0) * (w / s / 2 + 22);
      const q = toS(c[0] - dv[1] * off, c[1] + dv[0] * off);
      poiBadge(ctx, p, q[0], q[1], 12);
      if (p.label && p.kind !== "grade") label(ctx, p.label, q[0], q[1] - 15, 12, PAL.text);
    });
    // (v4.50) the spots the driver marked (src/pts.js): their own badge; a light marked on the route is drawn with the route's lights
    try { ptDraw2d(ctx, W, H, (la, lo) => { const l = llLoc(la, lo); return toS(l[0], l[1]); }); } catch (e) { /* none */ }
    // truck arrow
    ctx.beginPath(); ctx.moveTo(ox, oy - 21); ctx.lineTo(ox + 15, oy + 15); ctx.lineTo(ox, oy + 7); ctx.lineTo(ox - 15, oy + 15); ctx.closePath();
    ctx.fillStyle = PAL.truck; ctx.strokeStyle = "#111417"; ctx.lineWidth = 2.5; ctx.fill(); ctx.stroke();
    V.tbox = [ox - 15, oy - 21, ox + 15, oy + 15]; // (L6-227)
    // north arrow
    const na = Math.atan2(-hx, hy), nx = 30, ny = H * 0.36;
    ctx.save(); ctx.translate(nx, ny); ctx.rotate(na);
    ctx.beginPath(); ctx.moveTo(0, -11); ctx.lineTo(6, 6); ctx.lineTo(0, 2); ctx.lineTo(-6, 6); ctx.closePath(); ctx.fillStyle = "#e5483d"; ctx.fill();
    ctx.restore(); label(ctx, "N", nx, ny + 22, 11, PAL.text);
    // the map's source, as OpenStreetMap asks (and the sources card)
    if (map) { ctx.font = "11px " + V.font; ctx.textAlign = "right"; ctx.textBaseline = "bottom"; const ay = H - (V.dockH || 0) - 4;
      ctx.fillStyle = "rgba(255,255,255,.75)"; const tw = ctx.measureText("© OpenStreetMap").width; ctx.fillRect(W - tw - 10, ay - 15, tw + 8, 15);
      ctx.fillStyle = "#222"; ctx.fillText("© OpenStreetMap", W - 6, ay - 1); ctx.textAlign = "left"; ctx.textBaseline = "alphabetic"; }
  }

  // ---------- animation ----------
  function tick(ts) {
    V.raf = 0;
    const dt = V.last ? Math.min(0.12, (ts - V.last) / 1000) : 0; V.last = ts;
    let target = S.pos;
    if (G.mode === "gps" && G.speed && G.fixAt) target = clampT(S.pos + G.speed / 3600 * Math.min(2, (Date.now() - G.fixAt) / 1000));
    const diff = target - V.t;
    if (Math.abs(diff) > 0.8 || !dt) V.t = target; else V.t += diff * Math.min(1, dt * 5);
    const moved = Math.abs(V.t - (V.drawnT === undefined ? -1 : V.drawnT)) > 0.00005;
    if (ts - V.lastDraw >= (G.mode ? (V.save ? 250 : 50) : 16) && (moved || ts - V.lastDraw > 1000)) { drawView(); V.drawnT = V.t; }
    // (v4.54 "ง.") saving the battery: driving, the next frame in 200 ms (not the screen's next frame, 60 a second)
    if (G.mode || Math.abs(target - V.t) > 0.0005) { if (V.save && G.mode) { if (!V.st) V.st = setTimeout(() => { V.st = 0; wake(); }, 200); } else wake(); }
  }
  function wake() { if (!V.raf && S.tab === "drive" && document.visibilityState === "visible" && V.ctx) V.raf = requestAnimationFrame(tick); }
  // =====================================================================
  // screens: drive (road view + what's next) and my truck
  // =====================================================================
  const SV = p => `<svg viewBox="0 0 24 24" aria-hidden="true">${p}</svg>`;
  const ICON = {
    down: SV('<path d="M4 6l16 12"/><path d="M12.5 18H20v-7.5"/>'),
    up: SV('<path d="M4 18L20 6"/><path d="M12.5 6H20v7.5"/>'),
    warn: SV('<path d="M12 3.5L21.5 20h-19z"/><path d="M12 10v4.5"/><path d="M12 17.2v.1"/>'),
    fuel: SV('<rect x="4" y="4" width="10" height="16.5" rx="1.6"/><path d="M7 8.2h4"/><path d="M14 9.5h2.4a1.4 1.4 0 0 1 1.4 1.4v5.7a1.5 1.5 0 0 0 3 0V8.6L18 5.8"/>'),
    tunnel: SV('<path d="M3 20.5V12a9 9 0 0 1 18 0v8.5"/><path d="M8.5 20.5V15a3.5 3.5 0 0 1 7 0v5.5"/>'),
    ok: SV('<circle cx="12" cy="12" r="9"/><path d="M8 12.4l2.8 2.8 5.4-5.6"/>'),
    info: SV('<circle cx="12" cy="12" r="9"/><path d="M12 11v6"/><path d="M12 7.6v.1"/>'),
    rest: SV('<rect x="4.5" y="3.5" width="15" height="17" rx="3"/><path d="M10 17V8h3a2.5 2.5 0 0 1 0 5h-3"/>'),
    weigh: SV('<path d="M12 4.5V20M8 20h8M5 7.5h14"/><path d="M5 7.5L2.8 13h4.4zM19 7.5L16.8 13h4.4z"/>'), // (line 6 round 29) a weigh station: scales
    flag: SV('<path d="M5.5 21V4"/><path d="M5.5 4.5h12l-2.6 4 2.6 4h-12"/>'),
    ramp: SV('<path d="M15.5 21v-6c0-4-3.2-7-8.5-8"/><path d="M9.5 3.8L6.5 7l3.6 1.8"/>'),
    signal: SV('<rect x="8" y="2.5" width="8" height="16" rx="3"/><circle cx="12" cy="6.5" r="1.4"/><circle cx="12" cy="10.5" r="1.4"/><circle cx="12" cy="14.5" r="1.4"/><path d="M12 18.5v3"/>'),
    rail: SV('<path d="M4.5 4l15 11"/><path d="M19.5 4l-15 11"/><path d="M12 9.5v12"/>'), // (v4.11) the crossbuck of a level crossing
    curveL: SV('<path d="M16 21v-6a6 6 0 0 0-6-6H5"/><path d="M8.5 5.5L5 9l3.5 3.5"/>'),
    curveR: SV('<path d="M8 21v-6a6 6 0 0 1 6-6h5"/><path d="M15.5 5.5L19 9l-3.5 3.5"/>'),
    road: SV('<path d="M8 3l-3 18"/><path d="M16 3l3 18"/><path d="M12 5v2.5M12 11v2.5M12 17v2.5"/>'),
    off: SV('<circle cx="12" cy="10" r="3"/><path d="M12 21s-6.5-6.2-6.5-11a6.5 6.5 0 0 1 13 0c0 4.8-6.5 11-6.5 11z"/>'),
    sound: SV('<path d="M4 9.5h3.5L12 5.5v13l-4.5-4H4z"/><path d="M15.5 9a4 4 0 0 1 0 6"/><path d="M18 6.5a7.5 7.5 0 0 1 0 11"/>'),
    mute: SV('<path d="M4 9.5h3.5L12 5.5v13l-4.5-4H4z"/><path d="M16 9.5l5 5M21 9.5l-5 5"/>'),
    stop: SV('<rect x="6" y="6" width="12" height="12" rx="2"/>'),
    play: SV('<path d="M8 5.5v13l10.5-6.5z"/>'),
    list: SV('<path d="M9 6h11M9 12h11M9 18h11"/><path d="M4.5 6v.1M4.5 12v.1M4.5 18v.1"/>'),
    wrench: SV('<path d="M14.7 6.3a4 4 0 0 0-5.2 5.2L4 17v3h3l5.5-5.5a4 4 0 0 0 5.2-5.2l-2.4 2.4-2.5-.7-.7-2.5z"/>'),
    phone: SV('<path d="M6.6 3.5h3l1.5 4.2-2 1.3a11 11 0 0 0 5.9 5.9l1.3-2 4.2 1.5v3a2 2 0 0 1-2.2 2A16.5 16.5 0 0 1 4.6 5.7a2 2 0 0 1 2-2.2z"/>'),
    nav: SV('<path d="M4 11.5L20 4l-7.5 16-2-6.5z"/>'),
    share: SV('<circle cx="6" cy="12" r="2.5"/><circle cx="17.5" cy="5.5" r="2.5"/><circle cx="17.5" cy="18.5" r="2.5"/><path d="M8.2 10.8l7.1-4M8.2 13.2l7.1 4"/>'),
    copy: SV('<rect x="8.5" y="8.5" width="11" height="12" rx="2"/><path d="M15.5 8.5V5.5a2 2 0 0 0-2-2h-7a2 2 0 0 0-2 2v9a2 2 0 0 0 2 2h2"/>'),
    repeat: SV('<path d="M4 12a8 8 0 0 1 13.7-5.6L20 8.7"/><path d="M20 4v4.7h-4.7"/><path d="M20 12a8 8 0 0 1-13.7 5.6L4 15.3"/><path d="M4 20v-4.7h4.7"/>'),
    // (line 6 round 16) a road of the network leaving the route: off to the left, to the right, a U-turn (to the right: traffic keeps left)
    brL: SV('<path d="M15.5 21.5V12a3.5 3.5 0 0 0-3.5-3.5H5"/><path d="M8.8 4.7L5 8.5l3.8 3.8"/>'),
    brR: SV('<path d="M8.5 21.5V12a3.5 3.5 0 0 1 3.5-3.5H19"/><path d="M15.2 4.7L19 8.5l-3.8 3.8"/>'),
    brU: SV('<path d="M7 21.5V9.5a5 5 0 0 1 10 0V16"/><path d="M13.2 12.6L17 16.4l3.8-3.8"/>'),
    // (line 6 round 26, L6-230) the route's own way straight across a junction where its number changes (net.js turns "S")
    brS: SV('<path d="M12 21.5V4.5"/><path d="M8.2 8.3L12 4.5l3.8 3.8"/>')
  };

  const esc = v => String(v == null ? "" : v).replace(/[&<>"']/g, c => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]);
  let toastT = 0;
  function showToast(msg) { const t = $("toast"); t.textContent = msg; t.hidden = false; clearTimeout(toastT); toastT = setTimeout(() => { t.hidden = true; }, 3800); }

  // ---------- bottom sheet ----------
  function openSheet(html, bind) {
    // (v4.29, line 6 round 25 L6-221) a card that opens by itself while the map is open from the driving screen (parked at the place,
    // a rest): the map goes, so the card is not under it
    const mv = $("mapv"); if (mv && !mv.hidden) { const k = S.sheet; mapClose(true); S.sheet = k; }
    $("sheetBody").innerHTML = html; $("sheet").hidden = false; document.body.classList.add("sheet-open");
    if (bind) bind($("sheetBody"));
  }
  // (L6-221) closing the sheets closes the map: the truck moving off (setMoving, setHelpOk) left the map over the road view, the
  // warning panel under it and the map still taking taps
  function closeSheet() { if (S.sheet === "map") { mapClose(true); return; } $("sheet").hidden = true; document.body.classList.remove("sheet-open"); S.sheet = null; }
  $("sheet").addEventListener("click", e => { if (e.target.closest("[data-close]")) closeSheet(); });

  // ---------- fuel gauge (tap how many bars are left) ----------
  function gaugeHtml(blank) {
    const G = gaugeBars(), v = fracNow() * G, on = blank ? 0 : Math.round(v), lvl = fuelLevel(S.pos);
    let h = `<div class="gauge" role="group" aria-label="น้ำมันเหลือกี่ขีด" data-lvl="${lvl}">`;
    for (let i = 1; i <= G; i++) h += `<button type="button" class="gbar${i <= on ? " on" : ""}" data-bar="${i}" aria-label="${i} ขีด"></button>`;
    return h + `</div>` + (blank ? "" : `<span class="gtext"><b class="num">${on}</b>/${G} ขีด</span>`);
  }
  function rangeHtml() {
    const left = leftAt(S.pos), a = rangeKm(left, "full"), b = rangeKm(left, "empty"), lvl = fuelLevel(S.pos);
    // (L8-13) half a load: its own range, the empty one beside it
    return `<span class="rng ${lvl}">วิ่งได้อีก <b class="num">~${fmt0(r10(full() ? rangeKm(left) : b))}</b> กม.</span><span class="note">${full() ? "รถเปล่า ~" + fmt0(r10(b)) : "บรรทุก ~" + fmt0(r10(a))} กม.</span>`;
  }
  function bindGauge(root) {
    // (v4.17, line 8 rounds 1–2, L8-03) the litres put in, when typed: with "เติมเต็มถังแล้ว" the app learns this truck's own fuel; with a bar
    // tapped it is a part fill, added to the next full one. Nothing typed: as before
    const lit = () => { const f = root.querySelector("#fillL"); const x = f ? parseFloat(f.value) : NaN; return isFinite(x) && x > 0 ? x : null; };
    // (line 8 round 4, L8-26) a bar a whole bar or more above the level now with no litres typed is fuel put in that the next full fill will
    // not know of: the chain starts again there (learnFill's "not typed in" — the bars never reached it, and the next full fill read only
    // its own litres: 70 L for 120 used, a truck at 1.2 learnt at 0.7). Lower or about the level now: the level put right, as before
    // (v4.20: line 6 round 15 L6-142 drew the same rule at half a bar; the foreman took line 8's whole bar)
    // (line 6 round 15, L6-141) a part fill with its litres typed in said nothing and the box emptied: whether they were kept, and that they
    // count only with a full fill after a full one (no chain yet: they are not counted)
    // (line 6 round 19, L6-154; round 17) a bar a whole bar up with no litres typed while the app is counting: the next full fill will not
    // count (L8-26, "เติมครั้งก่อนไม่ได้ใส่ลิตร" came only then) — said once, at the tap
    root.querySelectorAll("[data-bar]").forEach(b => b.addEventListener("click", () => { const x = lit(), on = FK.ok, to = +b.dataset.bar / gaugeBars();
      let part = false;
      if (x !== null) learnFill(x, false); else if (to - fracNow() >= 1 / gaugeBars() - 1e-9) { learnFill(null, false); part = true; }
      setLevelNow(to); afterFuelChange();
      if (x !== null && x < 3000) showToast(on ? "จดไว้ " + fmt0(x) + " " + fu().u + " · นับรวมตอนเติมเต็มครั้งหน้า" : "ยังไม่นับ " + fmt0(x) + " " + fu().u + " · เริ่มนับเมื่อเติมเต็มถัง");
      else if (part && on) showToast("จดระดับแล้ว · ไม่ได้ใส่" + fu().unit + "\nเติมเต็มครั้งหน้ายังไม่นับ"); }));
    root.querySelectorAll("[data-full]").forEach(b => b.addEventListener("click", () => { const x = lit(), r = learnFill(x, true); setLevelNow(1); afterFuelChange();
      // (line 6 round 14, L6-134) what the driver can check against the odometer and the pump: the km the app counted and the litres put in
      // (line 6 round 15, L6-139) two lines broken where they should be (at 360 px the line broke inside "(เติม 1 | ครั้ง)" and "แอปจะ | เรียนรู้");
      // the third fill says the app now goes by this truck: the 5 % goes, and a loaded tractor moves off v4.16.1's count (L8-20), so
      // "วิ่งได้อีก" can move by a fifth at once (a tractor that burns 30 % over the line: 1,180 -> 950 km at a full tank, the test machine)
      const n3 = r && r.used && FK.n === 3;
      showToast(r && r.used ? "บันทึกแล้ว" + (n3 ? " · ครบ 3 ครั้ง คิดตามรถคันนี้แล้ว" : " (เติม " + FK.n + " ครั้ง)") + "\nนับได้ " + fmt0(r.km) + " กม. ใช้ " + fmt0(r.act) + " " + fu().u
        : r && r.ki !== undefined ? fu().word + "เต็มถังแล้ว · ครั้งนี้ไม่นับ ต่างจากปกติมาก" : r && r.why === "short" ? fu().word + "เต็มถังแล้ว · วิ่งน้อยไป ครั้งนี้ยังไม่นับ"
        : r && r.why === "gap" ? fu().word + "เต็มถังแล้ว · ครั้งนี้ไม่นับ\nGPS ขาดช่วงมาก" // (line 8 round 4, L8-23; two lines as L6-139)
        : r && r.why === "part" ? fu().word + "เต็มถังแล้ว · ครั้งนี้ไม่นับ\nเติมครั้งก่อนไม่ได้ใส่" + fu().unit // (L8-26)
        : r && r.why === "first" ? fu().word + "เต็มถังแล้ว · เริ่มนับจากตรงนี้\nเติมเต็มครั้งหน้า ใส่" + fu().unit + "อีกครั้ง" : fu().word + "เต็มถังแล้ว"); }));
    root.querySelectorAll("[data-load]").forEach(b => b.addEventListener("click", () => setLoad(b.dataset.load)));
    const fl = root.querySelector("#fillL"); if (fl) fl.addEventListener("keydown", e => { if (e.key === "Enter") fl.blur(); }); // (line 6 round 14, L6-131) the pad's ✓ puts it away
  }
  function renderTrip() {
    // which truck and load the plan is for, so a first-time driver sees it before pressing start
    // (line 6 round 20, L6-175; line 2 round 5 L2-35) the height the app warns by, on the truck's line: a tractor driver changes boxes
    // every trip (a container, a high cube) — "เปลี่ยน" opens รถของฉัน
    $("vehSum").innerHTML = `<span><i>${esc(vehName())}</i><span>${esc(loadText())} · <span class="nw">สูง ${fmtH(vehH())} ม.</span></span></span><b>เปลี่ยน</b>`;
    $("gaugeIdle").innerHTML = gaugeHtml(); $("rangeIdle").innerHTML = rangeHtml();
    // what this trip has (v4.4, line 6 L6-40: at most 4 lines, read before starting): steep descents by name, crash bends and lights
    // past a bend, steep climbs, fuel
    const tf = tripFacts(); $("tripFacts").hidden = !tf.length;
    $("tripFacts").innerHTML = tf.map(f => `<li data-k="${f.k}"><span class="sg" data-k="${{ danger: "danger", warn: "hazard", ok: "end" }[f.k]}">${ICON[f.i] || ICON.info}</span><span><b>${esc(f.t)}</b>${f.s ? `<small>${esc(f.s)}</small>` : ""}</span></li>`).join("");
    // festival truck bans and gaur at dawn on this route (v4.2): only when they apply
    const tn = tripNotes(); $("tripNotes").hidden = !tn.length;
    $("tripNotes").innerHTML = tn.map(n => `<p class="tnote" data-k="${n.k}"><b>${esc(n.h)}</b><span>${esc(n.t)}</span></p>`).join("");
    // where the trip ends (v3.0): Kabin Buri or on to Si Racha going south; Pak Thong Chai or Kabin Buri going north
    const opts = destOptions(), dd = destD();
    $("destRow").hidden = opts.length < 2;
    const pp = destPoi();
    $("destSeg").innerHTML = opts.map(w => `<button type="button" data-dest="${w.d}" aria-pressed="${!pp && Math.abs(w.d - dd) < 0.01}">${esc(w.n)}</button>`).join("");
    // places to deliver to by the route (v4.1): the chosen one with its way in, or the button to pick one
    const nAhead = POIS.filter(p => poiAhead(p, 0.2)).length;
    $("poiRow").hidden = !nAhead && !pp;
    $("poiBtn").innerHTML = pp ? `<span>${nwName(pp.s)}<small>${esc(poiWayIn(pp))}</small></span><b>เปลี่ยน</b>` : `<span>ที่ไปส่ง<small>ห้าง ตลาด โรงงาน คลัง ปั๊ม · ${nAhead} แห่งข้างหน้า</small></span><b>เลือก</b>`;
    $("routeTitle").textContent = goText();
    // a trip worked out from "ไปไหน" (v4.6, line 6 L6-53): no "เส้น" and "ไปถึง" rows (they showed the whole first road and places behind
    // the truck); the regular routes are at the foot of the "ไปไหน" sheet
    document.body.classList.toggle("plantrip", !!(COR.route && COR.route.plan));
    renderRoute();
    document.querySelectorAll("[data-load]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.load === S.load)));
    renderVt();
    bindGauge($("gaugeIdle"));
    if (S.sheet === "fuel") fuelSheet();
  }
  function tripFacts() {
    const a = S.pos, b = endT(), out = [], on = x => x.at <= b && (x.until !== undefined ? x.until : x.at) >= a;
    RUNS.filter(r => r.tier === "steep" && r.sign < 0 && r.t1 >= a && r.t0 <= b).forEach(r => out.push({ i: "down", k: "danger", t: "ลงเขาชัน" + (r.zone && r.zone.short ? " " + r.zone.short : "") + " " + fmt(r.t1 - r.t0, 1) + " กม.",
      s: (r.split ? "แวะจุดลงเวลาก่อนลง · " : "") + kmLabel(r.t0) }));
    const hs = ALERTS.filter(x => /^(hs|dz|hot)/.test(x.id) && on(x)).length, sg = ALERTS.filter(x => /^sg/.test(x.id) && on(x)).length;
    if (hs || sg) out.push({ i: "warn", k: "danger", t: [hs ? "โค้ง/จุดอันตราย " + hs + " ช่วง" : "", sg ? "ไฟแดงหลังโค้ง " + sg + " จุด" : ""].filter(Boolean).join(" · ") });
    const up = RUNS.filter(r => r.tier === "steep" && r.sign > 0 && r.t1 >= a && r.t0 <= b).length;
    if (up) out.push({ i: "up", k: "warn", t: "ขึ้นเขาชัน " + up + " ช่วง" });
    // (line 6 round 20, L6-174) a bridge on the trip lower than the truck: first, read before starting (a tractor cannot back away from it;
    // v4.24 draft said it only 1.5 km before the bridge)
    // (v4.68) a stretch closed to trucks on the trip (no other way): first on the card
    const ntN = ALERTS.filter(x => /^notruck\d/.test(x.id) && on(x)).length;
    if (ntN) out.unshift({ i: "warn", k: "danger", t: "ห้ามรถบรรทุก " + ntN + " ช่วง", s: "ดูป้ายก่อนเข้า หาทางอื่นถ้าทำได้" });
    // (v4.69) Bangkok: the overpasses closed to 10 wheels and up, and the time-ban zone with this truck's hours (TZE: buildAlerts)
    const flN = ALERTS.filter(x => /^fly\d/.test(x.id) && on(x)).length;
    if (flN) out.unshift({ i: "warn", k: "danger", t: "สะพานข้ามแยกห้าม 10 ล้อ " + flN + " จุด", s: "ใช้ทางล่าง" });
    if (TZE && TZE.t <= b && TZE.t1 >= a) out.unshift({ i: "warn", k: TZE.now ? "danger" : "warn", t: "เข้าเขตห้ามเวลา กทม. " + TZE.h.txt, s: (TZE.now ? "ตอนนี้อยู่ในเวลาห้าม · " : "") + "วันหยุดราชการไม่ห้าม · ดูป้ายจริง" });
    const lo = ALERTS.filter(x => /^clr/.test(x.id) && on(x)), lout = lo.filter(x => x.prio === 2), l0 = lout[0] || lo[0];
    if (l0) out.unshift({ i: "warn", k: lout.length ? "danger" : "warn", t: (lout.length ? "สะพานเตี้ยกว่ารถ " + lout.length : "สะพานเตี้ย เฉียดหลังคา " + lo.length) + " จุด", s: kmLabel(l0.target) + " · สูง " + fmt(l0.h, 1) + " ม. รถ " + fmtH(vehH()) + " ม." });
    const p = fuelPlan(a), o = p.pick || p.late[0];
    if (!NOFUEL) // (v4.74) no fuel line
    out.push(o ? { i: "fuel", k: p.late.length ? "danger" : "warn", t: "เติม" + fu().word + "ที่ " + shortName(o.s), s: "อีก " + distText(Math.max(0, o.t - a)) + " " + sideText(o.s) }
      : p.out !== null && p.out < b ? { i: "fuel", k: "danger", t: fu().word + "ไม่พอถึง", s: "ไม่มีปั๊ม " + fu().name + " ก่อนหมด" } : { i: "fuel", k: "ok", t: fu().word + "พอถึง ไม่ต้องแวะ" });
    return out.slice(0, 5);
  }

  // ---------- the route (v4): a list of roads around Korat; v4.4: changed in place (no reload), or worked out from "ไปไหน" ----------
  // (line 6 round 18, L6-158) a name on the trip card wraps only at its spaces: Thai has none between words and the browser broke a town
  // in two on a 360 px phone ("Night Market ประโคน / ชัย", "ตลาดสดเทศบาล 2 วา / ริน")
  // (line 6 round 20, L6-180) a part in brackets is not broken: the new truck stops read "จุดจอดพักรถบรรทุก ร้อยเอ็ด (ขา | ออก)" in the
  // list of pumps and stops at 360 and 390 px
  const nwParen = s => String(s).replace(/\([^()<>]*\)/g, m => `<span class="nw">${m}</span>`);
  function nwName(n) { return `<em class="nm">${String(n || "").split(" ").map(w => `<i>${esc(w)}</i>`).join(" ")}</em>`; }
  function renderRoute() {
    const r = COR.route || { n: "", roads: "" };
    $("routeBtn").innerHTML = `<span>${nwName(r.n)}<small>ทล.${esc(r.roads)} · ${fmt(L, 0)} กม.</small></span><b>เลือก</b>`;
    const left = Math.max(0, endT() - S.pos);
    const ra = roadsAhead();
    // (v4.74) the stops of the trip still ahead (picked in "ไปไหน", a loaded truck's weigh stations): a row under "ไปไหน", a tap edits them there
    // (v4.76) and those taken off ("ข้าม"): the row stays while any is ahead, a tap opens "จุดแวะ"
    const tsa = tripStops(true).filter(x => x.t >= S.pos - 0.02), tst = tsa.filter(x => !x.off), nOff = tsa.length - tst.length, nW = tst.filter(x => x.wg).length; $("stopRow").hidden = !tsa.length;
    if (tsa.length) $("stopBtn").innerHTML = `<span>${nwName(tst.length ? tst.slice(0, 3).map(x => x.n).join(" → ") + (tst.length > 3 ? " …" : "") : "ไม่แวะที่ไหน")}<small>${[tst.length ? "จุดแวะ " + tst.length + " จุด" : "", nW ? "รถหนักแวะด่านชั่ง " + nW + " ด่าน" : "", nOff ? "ข้าม " + nOff + " จุด" : ""].filter(Boolean).join(" · ")}</small></span><b>ดู/แก้</b>`;
    $("whereBtn").innerHTML = `<span>${nwName(endName())}<small>${/^\d/.test(ra) ? "ทางหลวง " : ""}${esc(ra)} · อีก ${fmt(left, left < 10 ? 1 : 0)} กม.</small></span><b>เปลี่ยน</b>`;
  }
  // the roads from here to the end of the trip, in order (ทล.304 · 24)
  const roadsAhead = () => { const a = Math.min(S.pos, endT()), b = Math.max(S.pos, endT()), out = [];
    COR.roads.forEach(r => { const x0 = Math.min(td(r.d0), td(r.d1)), x1 = Math.max(td(r.d0), td(r.d1)); if (x1 >= a - 1e-6 && x0 <= b + 1e-6) out.push({ ref: r.ref, t: x0 }); });
    const lab = r => isNum(r) ? r : "ถ." + r; // (v4.11) a town road by its name (v4.66: a rural road by its number)
    return [...new Set(out.sort((p, q) => p.t - q.t).map(o => lab(o.ref)))].join(" · ") || lab(roadAt(sd(S.pos))); };
  // (v4.13, line 6 L6-86) the list of routes, the ones passing nearest the truck's last GPS fix first: in 2 km steps, the same step
  // keeping the list's order; no fix (or older than 30 min, off every route by 50 km) the list's order. In v4.12 (29 routes) the three
  // from the PTG depot in Surin were 24th-26th and the three to Nong Khai 27th-29th (3.1 screens down at 360 x 800)
  const NEAR = {};
  function routesNear(list) {
    const f = G.ll && G.fixAt && Date.now() - G.fixAt < 1800000 ? G.ll : null; if (!f || typeof RT_NET === "undefined") return list;
    const px = f[1] * NET.kx - NET.o[0], py = f[0] * 110574 - NET.o[1];
    const dE = id => { if (NEAR[id] === undefined) NEAR[id] = RT_NET.decode(id); let m = Infinity; NEAR[id].forEach(p => { const d = Math.hypot(p[1] - px, p[2] - py); if (d < m) m = d; }); return m; };
    const o = list.map((r, i) => ({ r, i, d: Math.min.apply(null, r.path.map(s => dE(s[0]))) }));
    if (Math.min.apply(null, o.map(x => x.d)) > 50000) return list;
    return o.sort((a, b) => (Math.floor(a.d / 2000) - Math.floor(b.d / 2000)) || a.i - b.i).map(x => x.r);
  }
  function routeSheet(again) {
    // (v4.14, line 6 L6-104) not driving and no fix in 30 min: ask the phone once, as "ไปไหน" does, and sort again when it answers (L6-86
    // sorted only after a fix from driving or "ไปไหน": opened at the depot the list kept its order). The button's click passes an Event
    const fresh = G.ll && G.fixAt && Date.now() - G.fixAt < 1800000;
    if (again !== true && !fresh && !G.mode && !PREVIEW && window.isSecureContext && "geolocation" in navigator) {
      try { navigator.geolocation.getCurrentPosition(p => { if (G.mode) return; G.ll = [p.coords.latitude, p.coords.longitude]; G.fixAt = Date.now(); G.acc = p.coords.accuracy; if (S.sheet === "route") routeSheet(true); },
        () => { /* no GPS: the list's order */ }, { enableHighAccuracy: true, maximumAge: 60000, timeout: 8000 }); } catch (e) { /* no GPS */ }
    }
    const cur = (COR.route || {}).id, list = typeof NET !== "undefined" ? routesNear(NET.routes) : [];
    S.sheet = "route";
    openSheet(`<h2>เลือกเส้นทาง</h2><p class="sh-line">เริ่มตรงไหนของเส้นก็ได้ แอปหาตำแหน่งจาก GPS เอง</p><div class="routes">${list.map(r => `<button type="button" class="wiz-btn" data-route="${esc(r.id)}" aria-pressed="${r.id === cur}"><b>${esc(r.n)}</b><small>ทางหลวง ${esc(r.roads)}</small></button>`).join("")}</div>`,
      root => root.querySelectorAll("[data-route]").forEach(b => b.addEventListener("click", () => setRoute(b.dataset.route))));
  }
  function setRoute(id) {
    if (id === (COR.route || {}).id) { closeSheet(); return; }
    const R = NET.routes.find(r => r.id === id); if (!R) return;
    G.goal = ""; store.set("goal", ""); setGoalLeft(0, 0);
    closeSheet(); applyRoute(R, { t: 0 }); // the fuel stays as it is now; the new route starts at its first km
  }
  $("routeBtn").addEventListener("click", routeSheet);

  // ---------- ไปไหน (v4.4, line 6 L6-39; user 17 Oct 2026 23:49 "1. where to?") ----------
  // Pick where to go; the way there is worked out on the road network from where the truck is — any town, depot or place the app has,
  // not only the 12 routes. From: the GPS position (within 1 km of a road the app has), else where the road view is now
  const eLen = id => NET.edges[id].L;
  const TOWN_AKA = { "นครราชสีมา": "โคราช korat nakhonratchasima", "ขอนแก่น": "khonkaen", "บุรีรัมย์": "buriram", "สระบุรี": "saraburi", "ศรีราชา": "sriracha",
    "ปักธงชัย": "pakthongchai", "ร้อยเอ็ด": "roiet", "มหาสารคาม": "สารคาม mahasarakham", "ชัยภูมิ": "chaiyaphum", "นางรอง": "nangrong", "กบินทร์บุรี": "กบินทร์ kabinburi",
    "สีคิ้ว": "sikhio", "โชคชัย": "chokchai", "บ้านไผ่": "banphai",  /* (v4.21: "TPN" finds Ban Phai — line 6 round 18: by TOWN_DEPOT, the town row only) */ "ปากช่อง": "pakchong", "อุดรธานี": "udon udonthani", "น้ำพอง": "namphong", "หนองคาย": "nongkhai nong khai สะพานมิตรภาพ ลาว ด่านหนองคาย ด่านศุลกากร ด่านพรมแดน",
    // v4.9: Hwy 226 Korat – Buriram
    "ท่าช้าง": "thachang", "จักราช": "chakkarat chakkarach", "หินดาด": "hindat", "ห้วยแถลง": "huaithalaeng", "ลำปลายมาศ": "lamplaimat",
    // v4.10: Hwy 226 on to Surin
    "สุรินทร์": "surin",
    // v4.19: Hwy 206 and 2226
    "พิมาย": "phimai", "รังกาใหญ่": "rangkayai", "ชุมพวง": "chumphuang",
    // v4.21: Hwy 226 Surin – Si Sa Ket – the Ubon ring road
    "เมืองที": "muangthi", "ศีขรภูมิ": "sikhoraphum", "สำโรงทาบ": "samrongthap", "อุทุมพรพิสัย": "uthumphon", "ศรีสะเกษ": "sisaket ศรีษะเกษ", "กันทรารมย์": "kanthararom",
    "ห้วยขะยุง": "huaikhayung", "อุบลฯ (แยกคำน้ำแซบ)": "อุบล อุบลราชธานี ubon วาริน วารินชำราบ warin คำน้ำแซบ วงแหวนอุบล",
    // v4.22: Hwy 24 Nang Rong – Det Udom – Ubon (สี่แยกลือคำหาญ)
    "ประโคนชัย": "prakhonchai", "ปราสาท": "prasat กังแอน", "สังขะ": "sangkha", "เดชอุดม": "detudom เมืองเดช",
    "อุบลฯ (แยกลือคำหาญ)": "อุบล อุบลราชธานี ubon วาริน วารินชำราบ warin ลือคำหาญ วงแหวนอุบล ม.อุบล",
    // v4.23: Hwy 23 Roi Et – Yasothon – Ubon (วงเวียนดงอู่ผึ้ง)
    "ธวัชบุรี": "thawatburi ธวัช", "เสลภูมิ": "selaphum", "ยโสธร": "yasothon ยโส", "คำเขื่อนแก้ว": "khamkhuean kaeo ลุมพุก", "เขื่องใน": "khueangnai",
    "อุบลฯ (วงเวียนดงอู่ผึ้ง)": "อุบล อุบลราชธานี ubon ดงอู่ผึ้ง วงเวียน แจ้งสนิท วงแหวนอุบล",
    // (line 6 round 23, L6-206) v4.27: Hwy 12 Khon Kaen – Kalasin – Mukdahan ("kalasin" and "mukdahan" found no town; Mukdahan from v4.25)
    "กาฬสินธุ์": "kalasin", "เชียงยืน": "chiangyuen", "ยางตลาด": "yangtalat", "คำชะอี": "khamchai", "โคกศรี": "khoksi", "มุกดาหาร": "mukdahan",
    // (line 6 round 24, L6-216) v4.28: Hwy 212 Nakhon Phanom – Bueng Kan – Nong Khai ("buengkan" found the market and the checkpoint, not the
    // town; "phon phisai" found Lotus's อุทุมพรพิสัย only)
    "นครพนม": "nakhonphanom", "ท่าอุเทน": "thauthen", "บ้านแพง": "banphaeng", "บึงกาฬ": "buengkan bungkan", "ปากคาด": "pakkhat", "โพนพิสัย": "phonphisai" };
  // (line 6 round 18, L6-151) words that find a town's row only — a depot there whose way in is not known (v4.21, user 21:30 answer 2
  // "ไม่รู้"; line 7 round 20: Ban Phai's TPN pipeline depot): "TPN" also listed the 19 pumps and shops in Ban Phai and no row said why;
  // the town's row found by them says it
  const TOWN_DEPOT = { "บ้านไผ่": { w: "คลัง TPN ทีพีเอ็น ไทยไปป์ไลน์ thai pipeline คลังน้ำมันบ้านไผ่", note: "คลัง TPN ยังไม่รู้ทางเข้า" } };
  const pathLen = p => p.reduce((s, x) => s + eLen(x[0]), 0);
  let PLACES = null;
  const TOWN_ZONE = { "เมืองปัก": "ปักธงชัย", "เจ้าพระยาสุรศักดิ์": "ศรีราชา", "อรัญญประเทศ": "อรัญประเทศ" }; // (line 6 round 31: the municipality's spelling, the town's)
  // the town at the end of a pump's row (v4.8, line 6 round 5, L6-68: a station had no town, so "ปตท ขอนแก่น" found nothing and every row
  // read the same): the municipal zone it is in (± 0.3 km: เขตเทศบาลเมืองบ้านไผ่ → บ้านไผ่, เมืองปัก → ปักธงชัย); else the nearest town along the roads within
  // 10 km. v4.10 (line 6 round 6, L6-78): a zone's edge counts as a town as well as a node or a town point, and the walk goes on to the
  // sections beyond the ends of the pump's own (31 pumps had none: at the ends of sections by Ban Phai, Saraburi and Korat, and in Si
  // Racha, whose zone is "เจ้าพระยาสุรศักดิ์")
  let TOWN_NAMES = null, PT_ADJ = null;   // (v4.70) the sections at each node (canon), in NET.edges' order: pumpTown's walk
  function zoneTown(z) { const n = z.name.replace(/^เขตเทศบาล(นคร|เมือง|ตำบล)?/, ""); if (TOWN_ZONE[n]) return TOWN_ZONE[n]; if (TOWN_NAMES.has(n)) return n; if (/^เมือง/.test(n) && TOWN_NAMES.has(n.slice(5))) return n.slice(5); return ""; }
  function pumpTown(id, d) {
    if (!TOWN_NAMES) TOWN_NAMES = new Set(Object.values(NET.nodes).map(x => x.n).concat(Object.values(NET.edges).flatMap(f => (f.wps || []).map(w => w.n))));
    const e0 = NET.edges[id], z0 = (e0.towns || []).find(z => d >= z.d0 - 0.3 && d <= z.d1 + 0.3), t0 = z0 && zoneTown(z0); if (t0) return t0;
    let best = null; const take = (km, n) => { if (n && !/^แยก/.test(n) && !/^[\d]|\((สุดทาง |\S+ กม\. )/.test(n) && km <= 10 && (!best || km < best[0])) best = [km, n]; }; // (v4.67) not a dead end's name nor a road's own join
    const ndN = id => { const x = NET.nodes[id]; return x && !x.quiet ? x.n : ""; }; // (line 6 round 30) not a quiet node (D's cut at Kabin Buri)
    // what a section has, in km from where the walk comes into it (its from end going forward, its to end going backward)
    const scan = (eid, base, fromStart) => { const f = NET.edges[eid], at = x => base + (fromStart ? x : f.L - x);
      (f.wps || []).forEach(w => take(at(w.d), w.n)); (f.towns || []).forEach(z => take(Math.min(at(z.d0), at(z.d1)), zoneTown(z)));
      take(at(0), ndN(f.from)); take(at(f.L), ndN(f.to)); };
    (e0.wps || []).forEach(w => take(Math.abs(w.d - d), w.n)); (e0.towns || []).forEach(z => take(Math.min(Math.abs(z.d0 - d), Math.abs(z.d1 - d)), zoneTown(z)));
    take(d, ndN(e0.from)); take(e0.L - d, ndN(e0.to));
    const canon = n => (NET.alias && NET.alias[n]) || n, seen = new Set([id]), q = [[canon(e0.from), d], [canon(e0.to), e0.L - d]];
    if (!PT_ADJ) { PT_ADJ = Object.create(null); Object.keys(NET.edges).forEach(k => { const f = NET.edges[k], a = canon(f.from), b = canon(f.to);
      (PT_ADJ[a] = PT_ADJ[a] || []).push([k, true]); if (b !== a) (PT_ADJ[b] = PT_ADJ[b] || []).push([k, false]); }); }
    while (q.length) { q.sort((a, b) => a[1] - b[1]); const [nd, km] = q.shift(); if (km > 10) continue;
      (PT_ADJ[nd] || []).forEach(([k, fwd]) => { if (seen.has(k)) return; const f = NET.edges[k];
        seen.add(k); scan(k, km, fwd); q.push([canon(fwd ? f.to : f.from), km + f.L]); }); }
    return best ? best[1] : "";
  }
  function netPlaces() { // towns and depots (one row per name: นครราชสีมา is a node on 304 and one on Hwy 2) and the places to deliver to
    if (PLACES) return PLACES;
    const town = {}, out = [], seen = new Set();
    // (v4.6, line 6 L6-52: the names drivers use, so "โคราช" finds the town, and the Latin names)
    const addT = (n, tg) => { if (!town[n]) { town[n] = { key: "t:" + n, kind: "town", n, tg: [], hay: normQ(n + " " + (TOWN_AKA[n] || "") + " " + ((TOWN_DEPOT[n] || {}).w || "")) }; out.push(town[n]); } town[n].tg.push(tg); };
    Object.keys(NET.nodes).forEach(id => { const x = NET.nodes[id]; if (x.dest === false || /^แยก/.test(x.n)) return; addT(x.n, { node: id }); });
    Object.keys(NET.edges).forEach(id => (NET.edges[id].wps || []).forEach(w => { if (w.dest) addT(w.n, { id, d: w.d, dirs: [1, -1] }); }));
    // (v4.9: a place on two pieces of a cut edge, each with its own way in — Korat, the markets reached from the 224 fork — is one row
    // with both ways in)
    const byId = {};
    Object.keys(NET.edges).forEach(id => (NET.edges[id].dests || []).concat(RT_NET.pumps(id)).forEach(x => {
      const dirs = [x.F ? 1 : 0, x.B ? -1 : 0].filter(Boolean), tgs = dirs.map(dd => ({ id, d: (dd > 0 ? x.F : x.B).d, dirs: [dd], poi: x.id }));
      if (seen.has(x.id)) { const o = byId[x.id]; if (o) tgs.forEach(t => { if (!o.tg.some(u => u.id === t.id && u.dirs[0] === t.dirs[0])) o.tg.push(t); }); return; }
      seen.add(x.id);
      const tw = x.town || (x.k === "G" ? pumpTown(id, (x.F || x.B).d) : "");
      out.push(byId[x.id] = { key: "p:" + x.id, kind: "poi", n: x.br || x.ds ? x.s : x.n, k: x.k, poi: x.id, town: tw, tg: tgs, nv: x.nv || 0,
        hay: normQ([x.n, x.s, x.sy, x.al, tw, TOWN_AKA[tw] || "", x.prov].join(" ")) }); }));
    // (v4.12, line 6 round 8, L6-91) a depot that is a node of the network and a place to deliver to (คลัง PTG สุรินทร์) is one row, the
    // place's: it sets the place and the side of its way in; the node's name finds it too. "พีทีจี" finds PTG
    out.forEach(p => { if (p.kind === "poi" && p.hay.includes("ptg")) p.hay += normQ("พีทีจี"); });
    // (line 6 round 22, L6-196) and a border checkpoint that ends a section (ด่านสะพานมิตรภาพ 3, R4's end) and is a place (k "P"): "ด่าน" and
    // "สะพาน 3" showed two rows "ด่านสะพานมิตรภาพ 3" with the same roads and km. The checkpoint keeps the town's key ("tk") for the signs'
    // tap (brGo: "240 ด่านสะพานมิตรภาพ 3") and the route's end, and its rank ("th"); the PTG depot's row is as before
    for (let i = out.length - 1; i >= 0; i--) { const t = out[i]; if (t.kind !== "town" || !/^(คลัง|ด่าน)/.test(t.n) || !t.tg.every(g => g.node)) continue;
      const kk = /^คลัง/.test(t.n) ? "D" : "P", nodes = t.tg.map(g => g.node), hit = out.find(p => p.kind === "poi" && p.k === kk && p.tg.some(g => { const e = NET.edges[g.id];
        return e && ((nodes.includes(e.to) && e.L - g.d <= 0.15) || (nodes.includes(e.from) && g.d <= 0.15)); }));
      if (hit) { hit.hay += t.hay; if (kk === "P") { hit.tk = t.key; hit.th = t.hay; } out.splice(i, 1); } }
    // (line 6 round 24, L6-218) a checkpoint that is a place only (ด่านสะพานมิตรภาพ 5 and 2: no node of the network) ranks as the others, by
    // its name: near Bueng Kan "ด่าน" listed the 5th bridge (17 km) 4th, after Nong Khai, the 3rd bridge (447 km) and Dan Khun Thot (593 km)
    out.forEach(p => { if (p.kind === "poi" && p.k === "P" && !p.th && /^ด่าน/.test(p.n)) p.th = normQ(p.n); });
    return (PLACES = out);
  }
  // where the trip starts: the GPS fix (fresh, on a road the app has), else the road view's position on this route
  function origin() {
    if (START && !G.mode) return START;
    const fresh = G.ll && G.fixAt && Date.now() - G.fixAt < 120000;
    if (fresh) { const ot = outAt(G.ll); if (ot) return ot; } // (v4.75) at a place with a way out (the loading point at Map Ta Phut): from where it ends
    if (fresh) { const w = RT_NET.where(G.ll[0], G.ll[1], 1000); if (w) return { id: w.id, d: w.d, dirs: G.mode === "gps" && G.moving && typeof G.hdg === "number" ? [angDiff(G.hdg, w.brg) < 90 ? 1 : -1] : [1, -1], gps: true, ll: G.ll }; }
    const x = sd(S.pos), sg = NET_ROUTE.segs.find(s => x >= s.off - 1e-6 && x <= s.end + 1e-6) || NET_ROUTE.segs[0], e = NET.edges[sg.id];
    const u = Math.max(0, Math.min(e.L, x - sg.off)), d = sg.fwd ? u : e.L - u;
    return { id: sg.id, d, dirs: [1, -1], gps: false };
  }
  // the shortest way from o to one of the place's targets: { path, len, at (km from the path's start where the truck is), tg }
  // (v4.37) a truck of 10 wheels or more: the planner keeps off Saraburi's ban where there is another way (NET.ban10)
  // (v4.68) and every truck keeps off the stretches closed to trucks (NET.noTruck, OSM hgv=no) where there is another way
  let BANC = null;
  const ban10 = () => { if (!vtTruck()) return null; /* (v4.74) a car or a motorcycle: no truck bans */ const b = (vCls() !== "6w" && NET.ban10) || null, n = NET.noTruck && Object.keys(NET.noTruck).length ? NET.noTruck : null;
    if (!n) return b; if (!b) return n; if (!BANC || BANC.b !== b) BANC = { b, v: Object.assign({}, b, n) }; return BANC.v; };
  // (v4.59, user 12 Nov 2026 14:01 "สามารถเลือกจุดเริ่มได้ ตอนนี้เลือกได้แค่จุดหมาย") the start picked in "ไปไหน" before the trip — a town, a
  // place or a point of a road on the map: the way is worked out from there, not from the GPS fix or the road view. Every section that
  // leaves it is a way out (o.cands: a town at a junction has several; a place or a point of a road goes either way along its section).
  // Let go when a way is taken from it or by "ใช้ตำแหน่งตอนนี้"; not used while driving (the truck is where it is)
  let START = null;
  // (v4.74, user 29 Nov 2026 13:44) the stops picked in "ไปไหน" for the next way (places of netPlaces, at most 5, in order); "ไปไหน" opened
  // again starts from the trip's own stops still ahead
  let VIA = [];
  const viaAhead = () => { const all = netPlaces(); return planStops().filter(x => x.t > S.pos + 0.05).map(x => all.find(p => p.key === x.key)).filter(Boolean); };
  function addVia(pl) { if (!pl) return; if (VIA.length >= 5) { showToast("จุดแวะได้ไม่เกิน 5 จุด"); return; } if (pl.k === "X") { showToast("จุดแวะ: เลือกที่มีชื่อ เช่น เมือง ปั๊ม คลัง"); return; } VIA.push(pl);
    if (STOPS_ADD) { STOPS_ADD = false; stopsReplan(VIA); stopsSheet(); return; } // (v4.76) from "จุดแวะ": the same end, the way planned again
    whereSheet(true); }
  // (v4.76, user 5 Dec 2026 18:47 "จุดแวะตามภาพ 3 ก็กดดูไม่ได้ … แบบนี้จะรู้ได้ว่าถูกหรือผิด แก้ไขเพิ่มหรอลดก็ไม่ได้") "จุดแวะ": every stop of
  // the trip still ahead, in order — a loaded truck's weigh stations, the fuel stop, the stops picked in "ไปไหน" — how far and which side.
  // A weigh station or the fuel stop: "แวะ" / "ไม่แวะ" (stopOffSet: kept for every trip until put back); a stop picked: × takes it out and the
  // way to the same end is planned again; "＋ เพิ่มจุดแวะ" a place to stop at, the same end (a trip of "ไปไหน"; a route of the list: as before,
  // the stop then the end in "ไปไหน")
  let STOPS_ADD = false;
  function stopsReplan(via) {
    const P_ = COR.route && COR.route.plan, pl = P_ && netPlaces().find(p => p.key === P_.to), o = pl && origin(), w = o && wayVia(o, via, pl);
    if (!w) { showToast("วางเส้นทางใหม่ไม่ได้"); return false; }
    goWay(w, pl, o); return true;
  }
  function stopsSheet() {
    S.sheet = "stops"; const here = S.pos, plan = !!(COR.route && COR.route.plan && COR.route.plan.to);
    const L_ = tripStops(true).filter(x => x.t >= here - 0.02), left = Math.max(0, endT() - here);
    const sideOf = x => x.uf ? (x.side === "L" ? "อยู่ซ้ายมือ" : "อยู่ฝั่งตรงข้าม") : x.wg ? (x.nc ? "ดูป้ายหน้าด่าน" : "อยู่ซ้ายมือ") : "จุดแวะที่เลือกไว้";
    const row = x => { const k = Math.max(0, x.t - here), sw = x.wg || x.uf;
      const b = sw ? `<button type="button" class="stp-t${x.off ? "" : " on"}" data-stoff="${esc(x.id)}" aria-pressed="${!x.off}">${x.off ? "ไม่แวะ" : "แวะ"}</button>`
        : `<button type="button" class="te-x" data-stx="${esc(x.key || "")}" aria-label="ไม่แวะ ${esc(x.n)}">×</button>`;
      return `<div class="stp-row${x.off ? " off" : ""}"><span class="sg" data-k="${x.wg || x.uf ? "service" : "end"}">${ICON[x.wg ? "weigh" : x.uf ? "fuel" : "flag"]}</span>`
        + `<span class="stp-n"><b>${esc(x.n)}</b><small>อีก ${fmt(k, k < 10 ? 1 : 0)} กม. · ${x.off ? "ข้ามไว้" : sideOf(x)}${x.wg ? " · ด่านชั่งน้ำหนัก" : x.uf ? " · แวะทุกครั้งที่ผ่าน" : ""}</small></span>${b}</div>`; };
    const nOff = L_.filter(x => x.off).length;
    openSheet(`<h2>จุดแวะ</h2>
      <p class="note">ไป${esc(endName())} อีก ${fmt(left, left < 10 ? 1 : 0)} กม.${vtTruck() ? " · " + loadWord() + (full() ? " แวะด่านชั่งทุกด่านที่ผ่าน" : "") : ""}</p>
      <div class="stp-list" id="stpList">${L_.length ? L_.map(row).join("") : `<p class="note">ไม่มีจุดแวะ</p>`}</div>
      ${L_.some(x => x.wg || x.uf) ? `<p class="note">ไม่แวะ: แอปจะไม่บอกให้แวะจุดนั้นทุกเที่ยว จนกว่าจะกดแวะอีกครั้ง${nOff ? " · ข้ามไว้ " + nOff + " จุด" : ""}</p>` : ""}
      ${planStops().length < 5 ? `<button type="button" class="btn wide wbtn-via" id="stpAdd">＋ เพิ่มจุดแวะ</button>` : ""}
      <button type="button" class="btn wide" id="stpTo">เปลี่ยนปลายทาง</button>`, root => {
      root.querySelectorAll("[data-stoff]").forEach(b => b.addEventListener("click", () => {
        const x = L_.find(y => y.id === b.dataset.stoff); if (!x) return; stopOffSet(x.id, !x.off);
        ALERTS = buildAlerts(); afterFuelChange(); try { buildPOIs(); drawView(); } catch (e) { /* the road picture as it was */ } stopsSheet(); }));
      root.querySelectorAll("[data-stx]").forEach(b => b.addEventListener("click", () => {
        if (!plan) return; const via = viaAhead().filter(p => p.key !== b.dataset.stx); if (stopsReplan(via)) stopsSheet(); }));
      const ad = root.querySelector("#stpAdd"); if (ad) ad.addEventListener("click", () => { VIA = viaAhead(); STOPS_ADD = plan; viaSheet(); });
      root.querySelector("#stpTo").addEventListener("click", () => whereSheet());
    });
  }
  function startOf(pl) {
    const C = [], add = (id, d, dirs) => { const c = C.find(x => x.id === id && Math.abs(x.d - d) < 0.05); if (c) dirs.forEach(z => c.dirs.includes(z) || c.dirs.push(z)); else C.push({ id, d, dirs: dirs.slice() }); };
    (pl.tg || []).forEach(g => {
      if (g.node) Object.keys(NET.edges).forEach(id => { const e = NET.edges[id]; if (RT_NET.same(e.from, g.node)) add(id, 0, [1]); if (RT_NET.same(e.to, g.node)) add(id, e.L, [-1]); });
      else if (NET.edges[g.id]) add(g.id, g.d, [1, -1]);
    });
    return C.length ? Object.assign({}, C[0], { cands: C, gps: false, name: pl.n, key: pl.key }) : null;
  }
  function setStart(pl) {
    const s = pl && startOf(pl); if (!s) { showToast("เริ่มจากที่นี่ไม่ได้"); return; }
    START = s;
    if (pl.k !== "X") { const l = (readJSON("startH", { l: [] }).l || []).filter(x => x.key !== pl.key); l.unshift({ key: pl.key, n: pl.n, at: Date.now() }); store.set("startH", JSON.stringify({ l: l.slice(0, 4) })); }
    whereSheet(true);
  }
  function wayTo(o, pl) {
    if (o.key && pl.key === o.key) return null;   // (v4.59) the start itself
    if (o.cands && o.cands.length > 1) { let b = null; o.cands.forEach(c => { const w = wayTo1(Object.assign({}, o, c, { cands: null }), pl); if (w && (!b || w.len < b.len)) b = w; }); return b; }
    return wayTo1(o, pl);
  }
  function wayTo1(o, pl) {
    let best = null; const take = c => { if (!best || c.len < best.len) best = c; };
    o.dirs.forEach(dir => {
      const e = NET.edges[o.id], lead = dir > 0 ? e.L - o.d : o.d, end = dir > 0 ? e.to : e.from, at = dir > 0 ? o.d : e.L - o.d;
      pl.tg.forEach(tg => {
        // (v4.6: two nodes can be one junction, RT_NET.same: the end of 304 and Hwy 2 at Korat; the joints' own length is counted, jointsLen)
        if (tg.node) {
          if (RT_NET.same(end, tg.node)) take({ path: [[o.id, dir]], len: lead, at, tg });
          else { const p = RT_NET.plan(o.id, dir, tg.node, ban10()); if (p) take({ path: p, len: lead + pathLen(p.slice(1)) + RT_NET.jointsLen(p), at, tg }); }
          return;
        }
        tg.dirs.forEach(td2 => {
          const f = NET.edges[tg.id], into = td2 > 0 ? tg.d : f.L - tg.d;
          if (tg.id === o.id) { if (td2 === dir && (dir > 0 ? tg.d - o.d : o.d - tg.d) > 0.05) take({ path: [[o.id, dir]], len: dir > 0 ? tg.d - o.d : o.d - tg.d, at, tg, td: td2 }); return; }
          const entry = td2 > 0 ? f.from : f.to, p = RT_NET.same(end, entry) ? [[o.id, dir]] : RT_NET.plan(o.id, dir, entry, ban10());
          if (!p || p.some(x => x[0] === tg.id)) return;
          // a place on the part of the section before the joint joins it is not on the way (Korat: the road beside Hwy 2 joins it 1.55 km on)
          const pp = p.concat([[tg.id, td2]]), ji = RT_NET.joinAt(p[p.length - 1], [tg.id, td2]);
          if (RT_NET.banned && RT_NET.banned(p[p.length - 1], [tg.id, td2])) return;   // (v4.41) a turn with no joint at a new junction (NET.tban)
          if (ji !== null && (td2 > 0 ? tg.d < ji : tg.d > ji)) {
            // (v4.10, line 6 round 6 L6-67: unless the place is reached from the joint's own line — Makro and Lotus's at Korat from 304)
            const X = p[p.length - 1], key = X[0] + "." + (X[1] > 0 ? "t" : "f") + ">" + tg.id + "." + (td2 > 0 ? "f" : "t"), q = tg.poi && RT_NET.jointDests ? RT_NET.jointDests(key).find(z => z.id === tg.poi && z.part === "Y") : null;
            if (!q) return; const J = NET.joints[key], skip = X[1] > 0 ? eLen(X[0]) - J.o : J.o;
            take({ path: pp, len: lead + pathLen(p.slice(1)) + RT_NET.jointsLen(p) - skip + q.s, at, tg, td: td2, onJoint: key }); return;
          }
          take({ path: pp, len: lead + pathLen(p.slice(1)) + into + RT_NET.jointsLen(pp), at, tg, td: td2 });
        });
      });
    });
    // standing at the end of the first section (a junction or a depot at the end of a road): the trip starts on the next one (v4.8: and
    // the row is as long as that trip — the joint or straight piece between the two is not driven, L6-72)
    if (best && best.path.length > 1 && eLen(best.path[0][0]) - best.at < 0.05)
      best = Object.assign({}, best, { path: best.path.slice(1), at: 0, len: best.len - (eLen(best.path[0][0]) - best.at) - RT_NET.jointsLen(best.path.slice(0, 2)) });
    return best;
  }
  // (v4.74) the way through the stops: o -> stop 1 -> ... -> pl, each leg as wayTo, one path: a leg after a stop starts on its first section
  // where the stop is ([id, dir, lo, hi]: src/net.js build), a leg to a stop ends there; the same section the same way on both sides of a
  // stop is one element (a U-turn at a stop: the section up to it, then back from it). stops: where each leg ends (k: the path's element,
  // d: the section's km there, null at a town's node), for core.js planStops
  function wayVia(o, via, pl) {
    if (!via || !via.length) return wayTo(o, pl);
    const all_ = via.concat([pl]), seq = [], legs = []; let cur = o;
    for (let i = 0; i < all_.length; i++) {
      const w = wayTo(cur, all_[i]); if (!w) return null;
      if (i < all_.length - 1 && w.len < 0.05) continue; // a stop where the truck already is: no leg (and not a stop)
      legs.push(w); seq.push(all_[i]);
      if (i < all_.length - 1) { cur = startOf(all_[i]); if (!cur) return null; }
    }
    const path = [], stops = []; let len = 0;
    const lh = x => { const e = NET.edges[x[0]]; return x.length > 3 ? [x[2], x[3]] : [0, e.L]; };
    legs.forEach((w, i) => {
      const P_ = w.path.map(x => x.slice());
      if (i > 0 && P_.length) { const x = P_[0], e = NET.edges[x[0]], at = w.at || 0; P_[0] = x[1] > 0 ? [x[0], 1, Math.min(at, e.L), e.L] : [x[0], -1, 0, Math.max(0, e.L - at)]; }
      let sd = null;
      if (i < legs.length - 1 && w.tg && !w.tg.node && P_.length && w.tg.id === P_[P_.length - 1][0] && !w.onJoint) {
        const x = P_[P_.length - 1], r = lh(x); P_[P_.length - 1] = x[1] > 0 ? [x[0], 1, r[0], Math.max(r[0], w.tg.d)] : [x[0], -1, Math.min(r[1], w.tg.d), r[1]]; sd = w.tg.d; }
      if (path.length && P_.length) { const a = path[path.length - 1], b = P_[0];
        if (a[0] === b[0] && a[1] === b[1]) { const ra = lh(a), rb = lh(b); path[path.length - 1] = [a[0], a[1], Math.min(ra[0], rb[0]), Math.max(ra[1], rb[1])]; P_.shift(); } }
      P_.forEach(x => path.push(x));
      if (i < legs.length - 1) stops.push({ key: seq[i].key, n: seq[i].n, k: path.length - 1, d: sd });
      len += w.len;
    });
    const last = legs[legs.length - 1];
    return Object.assign({}, last, { path, len, at: legs[0].at, stops });
  }
  // the roads of the way: only the part driven of the first and the last section (v4.6, line 6 L6-52: every row from the depot had "331")
  // (seq: in the order driven, each time it is on it — line 6 round 18)
  const wayRoads = (w, seq) => { const refs = [], n = w.path.length;
    w.path.forEach((x, k) => { const e = NET.edges[x[0]], fw = x[1] > 0; let lo = 0, hi = e.L;
      if (k === 0 && w.at !== undefined) { if (fw) lo = w.at; else hi = e.L - w.at; }
      if (k === n - 1 && w.tg && w.tg.id === x[0] && w.tg.d !== undefined) { if (fw) hi = Math.min(hi, w.tg.d); else lo = Math.max(lo, w.tg.d); }
      const rs = (e.roads || []).slice().sort((a, b) => fw ? a.d0 - b.d0 : b.d0 - a.d0);
      rs.forEach(r => { if (r.d1 >= lo - 0.05 && r.d0 <= hi + 0.05 && (seq ? refs[refs.length - 1] !== r.ref : !refs.includes(r.ref))) refs.push(r.ref); }); });
    return refs; };
  // (line 6 round 18, L6-152) a row of "ไปไหน": a town's streets the same highway goes through are left out — Korat to Ubon read "ทล.2 · 224
  // · 226 · ถ.หลักเมือง · ถ.กสิกรรม · ถ.อุบล · 231 · 350 กม." on two lines at 360 px, and what tells the two Ubon rows apart ("231") was lost
  // in it; streets where the way leaves for another road stay (the PTG Surin depot: "ทล.224 · 226 · ถ.หลักเมือง · 2077")
  const rowRefs = w => { const q = wayRoads(w, true), keep = q.filter((r, i) => { if (isRural(r)) return i === 0 || i === q.length - 1; if (isNum(r)) return true; let a = i - 1, b = i + 1;
      while (a >= 0 && !isNum(q[a])) a--; while (b < q.length && !isNum(q[b])) b++; return !(a >= 0 && b < q.length && q[a] === q[b]); });
    return keep.filter((r, i) => keep.indexOf(r) === i); };
  const rowRoads = refs => (isHwy(refs[0]) ? "ทล." : "") + refs.map(r => isNum(r) ? r : "ถ." + r).join(" · ");
  // (line 6 round 19, L6-162) a pump's town is the node's name, "อุบลฯ (แยกคำน้ำแซบ)": the small line went to two lines at 360 px; the
  // part in brackets goes there (the km and the roads tell the rows apart)
  const rowTown = p => p.kind === "poi" && p.town ? " · " + esc(String(p.town).replace(/\s*\([^)]*\)\s*$/, "")) : "";
  // apply a way: the route is the path's whole edges; the truck at its place on the first one; the trip ends at the place
  // the place the trip goes to now (a place to deliver to, or a town on the route), as a row of netPlaces
  const goalPlace = () => { const k = G.goal || store.get("goal", ""); return k ? netPlaces().find(p => p.key === k || p.tk === k) || null : null; };
  function currentPlace() {
    const pp = destPoi(), all = netPlaces();
    if (pp) return all.find(p => p.key === "p:" + pp.id) || null;
    return all.find(p => p.key === "t:" + endName() || p.tk === "t:" + endName()) || null;
  }
  function goWay(w, pl, o, quiet) {
    // the place the driver picked is kept through quiet switches (v4.6, line 6 L6-51): after a switch to "ตามถนน" the next one can find
    // the way there again
    if (!quiet && pl.k !== "X") mapPtClear(); // (v4.28) another place: the point picked on the map before is let go
    if (!quiet) { G.goal = pl.key; store.set("goal", pl.key); setGoalLeft(0, 0); START = null; }
    const R = { id: "plan", n: fromName(o) + " – " + pl.n, roads: wayRoads(w).join(" · "), path: w.path, dest: "end", plan: Object.assign({ to: pl.key, n: pl.n }, w.stops && w.stops.length ? { stops: w.stops } : {}) };
    if (!quiet) VIA = []; // (v4.74) the stops are the trip's now
    applyRoute(R, { t: w.at, ll: o.gps ? o.ll : null });
    // where it ends on the new line: a town at the far end (the route's end), a town or place on the last edge at its own spot
    if (pl.kind === "poi") setDestPoi(pl.poi);
    else if (!w.tg.node) { const sg = NET_ROUTE.segs[NET_ROUTE.segs.length - 1], dd = sg.off + (sg.fwd ? w.tg.d : eLen(sg.id) - w.tg.d), wp = COR.wps.filter(x => x.dest).sort((a, b) => Math.abs(a.d - dd) - Math.abs(b.d - dd))[0]; if (wp) setDest(wp.d); }
    afterDest(); renderRoute();
    if (quiet || pl.k === "X") return; // (v4.28) a point picked on the map is not a row of "ไปบ่อย"
    const H = readJSON("whereH", { l: [] }), l = (H.l || []).filter(x => x.key !== pl.key); l.unshift({ key: pl.key, n: pl.n, at: Date.now() }); store.set("whereH", JSON.stringify({ l: l.slice(0, 6) }));
  }
  // the start's name: the town or depot when the truck is at the end of a road (within 300 m), else the road and its km post
  const fromName = o => { if (o.name) return o.name; const e = NET.edges[o.id], nd = o.d < 0.3 ? e.from : e.L - o.d < 0.3 ? e.to : null; if (nd && !(NET.nodes[nd] || {}).quiet) return (NET.nodes[nd] || { n: nd }).n; // (line 6 round 30: not a quiet node)
    const wp = (e.wps || []).find(w => Math.abs(w.d - o.d) < 0.3); if (wp) return wp.n;
    const rs = e.roads || [], r = rs.find(x => o.d >= x.d0 - 1e-6 && o.d <= x.d1 + 1e-6) || rs[0], m = (e.km || []).find(x => o.d >= x.d0 - 1e-6 && o.d <= x.d1 + 1e-6);
    const k = m && typeof m.k0 === "number" ? m.k0 + (m.k1 - m.k0) * (o.d - m.d0) / ((m.d1 - m.d0) || 1) : null;
    return (r ? rdName(r.ref) : "ทล.") + (k === null ? "" : " กม. " + fmt0(k)); };
  // (v4.71, user 26 Nov 2026 05:38 "ไม่ต้องแจกพวกนี้มันเยอะเกิน จุดเริ่มต้นให้ปักหมุดจากแผนที่ ,พิมพ์เอง หรือใช้ อิงจากตำแหน่งปัจจุบัน จุดปลายทางก็ปักหมุด
  // หรือพิมพ์ชื่อเอา") "ไปไหน" is two fields: the start (where the truck is, or a start picked: its button opens "จุดเริ่ม") and where to go (a
  // name typed, or a pin on the map). No list until a word is typed: the nearest towns, the provinces' buttons, "เลือกจากเส้นประจำ" (the
  // route button at the top has it) and the note of the road numbers are gone; the last 3 places gone to stay under the field
  function whereSheet(again) {
    S.sheet = "where"; let q = "";
    if (!again) VIA = viaAhead(); // (v4.74) the trip's own stops still ahead
    // not driving yet: ask the phone once where it is (the tap opens the sheet, so a first-time permission question can show)
    const fresh = G.ll && G.fixAt && Date.now() - G.fixAt < 120000;
    if (!again && !fresh && !G.mode && !PREVIEW && window.isSecureContext && "geolocation" in navigator) {
      try { navigator.geolocation.getCurrentPosition(p => { if (G.mode) return; G.ll = [p.coords.latitude, p.coords.longitude]; G.fixAt = Date.now(); G.acc = p.coords.accuracy; if (S.sheet === "where") whereSheet(true); },
        () => { /* no GPS: the road view's place */ }, { enableHighAccuracy: true, maximumAge: 60000, timeout: 8000 }); } catch (e) { /* no GPS */ }
    }
    const o = origin(), all = netPlaces(), H = (readJSON("whereH", { l: [] }).l || []).map(h => all.find(p => p.key === h.key)).filter(Boolean);
    const rowH = (x, words) => {
      const D = x.p.kind === "town" && TOWN_DEPOT[x.p.n], dn = D && words.length && words.every(w => normQ(D.w).includes(w)) && !words.every(w => normQ(x.p.n + " " + (TOWN_AKA[x.p.n] || "")).includes(w)) ? " · " + D.note : "";
      return `<button type="button" class="wiz-btn" data-where="${esc(x.p.key)}"><b>${esc(x.p.n)}${H.includes(x.p) ? ` <i class="tag">ไปบ่อย</i>` : ""}</b><small>${esc(rowRoads(rowRefs(x.w)))} · ${fmt(x.w.len, x.w.len < 10 ? 1 : 0)} กม.${rowTown(x.p)}${esc(dn)}</small></button>`; };
    const rows = () => {
      const words = q.split(/\s+/).map(normQ).filter(Boolean);
      // no word: the last places gone to (3 at most), nothing else
      if (!words.length) { const l = H.filter(p => !o.key || p.key !== o.key).map(p => ({ p, w: wayVia(o, VIA, p) })).filter(x => x.w && x.w.len > 0.3).slice(0, 3);
        return l.length ? `<p class="sh-line te-last">ล่าสุด</p>` + l.map(x => rowH(x, words)).join("") : ""; }
      let list = all.filter(p => words.every(w => p.hay.includes(w)));
      if (o.key) list = list.filter(p => p.key !== o.key);
      const named = list.length;
      list = list.map(p => ({ p, w: wayVia(o, VIA, p) }));
      // (line 6 round 19, L6-153; round 17) a place the word names whose way in is where the truck is: a row that says it is here
      const here = list.filter(x => x.p.kind === "poi" && x.p.k !== "G" && (!x.w || x.w.len <= 0.3) && (x.p.tg || []).some(g => g.id === o.id && Math.abs(g.d - o.d) <= 0.3));
      list = list.filter(x => x.w && x.w.len > 0.3);
      const hereRows = here.slice(0, 3).map(x => `<button type="button" class="wiz-btn" data-here="${esc(x.p.key)}"><b>${esc(x.p.n)}</b><small>ใกล้ตรงนี้${x.p.nv ? " · ทางเข้ายังไม่ได้ตรวจ ไม่อยู่ในแอป" : ""}</small></button>`).join("");
      if (!list.length && hereRows) return hereRows;
      // (v4.6, line 6 L6-52: a town the word names, then names that start with it, then by distance)
      const deadEnd = p => p.kind === "town" && (/^สุดทาง /.test(p.n) || / \([^()]*(สุดทาง|กม\.)[^()]*\)$/.test(p.n));
      // (v4.71, the suite on the draft: "ศรี" listed พระนครศรีอยุธยา (reached now, 228 km) before ศรีราชา (258 km), L6-52: a town whose name, or
      // another name of it, starts with the word comes before one that only has the word inside)
      const wst = p => p.kind === "town" && [p.n, ...String(TOWN_AKA[p.n] || "").split(/\s+/)].some(s_ => normQ(s_).startsWith(words[0]));
      const rk = x => (x.p.kind === "town" ? x.p.hay : x.p.th || "").includes(words[0]) ? (deadEnd(x.p) ? 2 : wst(x.p) ? 4 : 3) : normQ(x.p.n).startsWith(words[0]) ? 2 : 0;
      list.sort((a, b) => rk(b) - rk(a) || a.w.len - b.w.len);
      if (!list.length) return !named ? `<p class="note">ไม่พบชื่อนี้ ลองพิมพ์ยี่ห้อกับชื่อเมือง เช่น ปตท ขอนแก่น หรือปักหมุดบนแผนที่</p>` : `<p class="note">ไม่พบที่ที่ไปถึงได้จากตรงนี้ ลองพิมพ์ชื่ออื่น</p>`;
      const more = list.length - 30;
      return list.slice(0, 30).map(x => rowH(x, words)).join("") + hereRows + (more > 0 ? `<p class="note" id="whereMore">ไกลกว่านี้อีก ${more} แห่ง พิมพ์ชื่อให้ยาวขึ้น</p>` : "");
    };
    const what = o.gps ? "ตำแหน่งตอนนี้" : o.key ? "จุดเริ่มที่เลือก" : "จุดบนภาพถนน";
    openSheet(`<h2>ไปไหน</h2>
      <div class="te">
        <button type="button" class="te-row te-from" id="whereFrom"${G.mode ? " disabled" : ""}><i class="te-dot te-a" aria-hidden="true"></i><span class="te-t"><small>จุดเริ่ม · ${what}</small><b id="whereFromN">จาก ${esc(fromName(o))}${o.gps ? " (ตำแหน่งตอนนี้)" : o.key ? " (จุดเริ่มที่เลือก)" : ""}</b></span>${G.mode ? "" : `<span class="te-chg">เปลี่ยน</span>`}</button>
${VIA.map((p, i) => `<div class="te-row te-via"><i class="te-dot te-v" aria-hidden="true"></i><span class="te-t"><small>จุดแวะ ${i + 1}</small><b>${esc(p.n)}</b></span><button type="button" class="te-x" data-unvia="${i}" aria-label="ไม่แวะ ${esc(p.n)}">×</button></div>`).join("")}
        <div class="te-row te-to"><i class="te-dot te-b" aria-hidden="true"></i><input class="poi-q te-q" id="whereQ" type="search" placeholder="พิมพ์ชื่อปลายทาง เช่น โคราช โลตัส" aria-label="ค้นหาปลายทาง" autocomplete="off"></div>
      </div>
      ${VIA.length < 5 ? `<button type="button" class="btn wide wbtn-via" id="whereVia">＋ เพิ่มจุดแวะ${VIA.length ? "" : " (แวะก่อนถึงปลายทาง)"}</button>` : ""}
      <button type="button" class="btn wide wbtn-map" id="whereMap">${PIN_SVG}ปักหมุดปลายทางบนแผนที่</button>
      <div class="routes" id="whereList">${rows()}</div>`, root => {
      const wf = root.querySelector("#whereFrom");
      if (wf && !G.mode) wf.addEventListener("click", () => startSheet());
      root.querySelector("#whereMap").addEventListener("click", () => mapOpen());
      const list = root.querySelector("#whereList");
      root.querySelector("#whereQ").addEventListener("input", e => { q = e.target.value; list.innerHTML = rows(); });
      list.addEventListener("click", e => { const h_ = e.target.closest("[data-here]"); if (h_) { const pl = all.find(p => p.key === h_.dataset.here); closeSheet(); showToast((pl ? pl.n + " " : "") + "อยู่ใกล้ตรงนี้แล้ว" + (pl && pl.nv ? "\nทางเข้ายังไม่ได้ตรวจ ดูป้ายจริง" : "")); return; }
        const b = e.target.closest("[data-where]"); if (!b) return; const pl = all.find(p => p.key === b.dataset.where), w = pl && wayVia(o, VIA, pl); if (!w) return; closeSheet(); goWay(w, pl, o); });
      root.querySelectorAll("[data-unvia]").forEach(b => b.addEventListener("click", () => { VIA.splice(+b.dataset.unvia, 1); whereSheet(true); }));
      const wv = root.querySelector("#whereVia"); if (wv) wv.addEventListener("click", () => viaSheet());
    });
  }
  // (v4.74) "จุดแวะ": a place to stop at on the way — a name typed or a pin on the map (a place with a name); back to "ไปไหน"
  function viaSheet() {
    S.sheet = "via"; let q = ""; const all = netPlaces(), TP_ = NET.pv || {};
    const what = p => p.kind === "town" ? "เมือง" + (TP_[p.n] ? " · จ." + TP_[p.n] : "") : (p.k === "G" ? "ปั๊ม" : "ที่ส่งของ") + (p.town ? " · " + String(p.town).replace(/\s*\([^)]*\)\s*$/, "") : "");
    const rows = () => {
      const words = q.split(/\s+/).map(normQ).filter(Boolean); if (!words.length) return "";
      // (as ไปไหน's: a town whose name starts with the word first, a junction named "(… กม. …)" or "สุดทาง" after the towns)
      const deadEnd = p => p.kind === "town" && (/^สุดทาง /.test(p.n) || / \([^()]*(สุดทาง|กม\.)[^()]*\)$/.test(p.n));
      const wst = p => p.kind === "town" && [p.n, ...String(TOWN_AKA[p.n] || "").split(/\s+/)].some(s_ => normQ(s_).startsWith(words[0]));
      const rk = p => (p.kind === "town" ? p.hay : p.th || "").includes(words[0]) ? (deadEnd(p) ? 2 : wst(p) ? 4 : 3) : normQ(p.n).startsWith(words[0]) ? 2 : 0;
      const list = all.filter(p => words.every(w => p.hay.includes(w)) && !VIA.includes(p)).map((p, i) => ({ p, i, r: rk(p) })).sort((a, b) => b.r - a.r || a.i - b.i).map(x => x.p);
      if (!list.length) return `<p class="note">ไม่พบชื่อนี้ ลองพิมพ์ชื่อเมือง หรือปักหมุดบนแผนที่</p>`;
      return list.slice(0, 30).map(p => `<button type="button" class="wiz-btn" data-via="${esc(p.key)}"><b>${esc(p.n)}</b><small>${esc(what(p))}</small></button>`).join("") + (list.length > 30 ? `<p class="note">อีก ${list.length - 30} แห่ง พิมพ์ชื่อให้ยาวขึ้น</p>` : "");
    };
    openSheet(`<h2>จุดแวะ ${VIA.length + 1}</h2>
      <input class="poi-q" id="viaQ" type="search" placeholder="พิมพ์ชื่อจุดแวะ เช่น ปั๊ม เมือง คลัง" aria-label="ค้นหาจุดแวะ" autocomplete="off">
      <button type="button" class="btn wide wbtn-map" id="viaMap">${PIN_SVG}ปักหมุดจุดแวะบนแผนที่</button>
      <div class="routes" id="viaList">${rows()}</div>
      <button type="button" class="btn" id="viaBack">‹ กลับ</button>`, root => {
      const list = root.querySelector("#viaList");
      root.querySelector("#viaQ").addEventListener("input", e => { q = e.target.value; list.innerHTML = rows(); });
      root.querySelector("#viaMap").addEventListener("click", () => mapOpen("via"));
      root.querySelector("#viaBack").addEventListener("click", () => { if (STOPS_ADD) { STOPS_ADD = false; stopsSheet(); } else whereSheet(true); }); // (v4.76: back to "จุดแวะ")
      list.addEventListener("click", e => { const b = e.target.closest("[data-via]"); if (!b) return; addVia(all.find(p => p.key === b.dataset.via)); });
    });
  }
  // (v4.71) "จุดเริ่ม": where the truck is now, a name typed, or a pin on the map — no list until a word is typed (the starts used before:
  // 3 at most)
  function startSheet() {
    S.sheet = "start"; let q = ""; const TP_ = NET.pv || {}, provOf = p => p.kind === "town" ? (TP_[p.n] || "") : (p.prov || TP_[p.town] || "");
    const all = netPlaces(), SH = (readJSON("startH", { l: [] }).l || []).map(h => all.find(p => p.key === h.key)).filter(Boolean).slice(0, 3);
    const what = p => p.kind === "town" ? "เมือง" + (TP_[p.n] ? " · จ." + TP_[p.n] : "") : (p.k === "G" ? "ปั๊ม" : "ที่ส่งของ") + (p.town ? " · " + String(p.town).replace(/\s*\([^)]*\)\s*$/, "") : "") + (provOf(p) && provOf(p) !== p.town ? " · จ." + provOf(p) : "");
    const row = p => `<button type="button" class="wiz-btn" data-start="${esc(p.key)}"><b>${esc(p.n)}${SH.includes(p) ? ` <i class="tag">เคยใช้</i>` : ""}</b><small>${esc(what(p))}</small></button>`;
    const rows = () => {
      const words = q.split(/\s+/).map(normQ).filter(Boolean);
      if (!words.length) return SH.length ? `<p class="sh-line te-last">เคยใช้</p>` + SH.map(row).join("") : "";
      const wst = p => p.kind === "town" && [p.n, ...String(TOWN_AKA[p.n] || "").split(/\s+/)].some(s_ => normQ(s_).startsWith(words[0]));   // (as ไปไหน's)
      const rk = p => (p.kind === "town" ? p.hay : p.th || "").includes(words[0]) ? (wst(p) ? 4 : 3) : normQ(p.n).startsWith(words[0]) ? 2 : 0;
      const list = all.filter(p => words.every(w => p.hay.includes(w))).map((p, i) => ({ p, i, r: rk(p) })).sort((a, b) => b.r - a.r || a.i - b.i).map(x => x.p);
      if (!list.length) return `<p class="note">ไม่พบชื่อนี้ ลองพิมพ์ชื่อเมือง หรือปักหมุดบนแผนที่</p>`;
      return list.slice(0, 30).map(row).join("") + (list.length > 30 ? `<p class="note">อีก ${list.length - 30} แห่ง พิมพ์ชื่อให้ยาวขึ้น</p>` : "");
    };
    const gpsOk = !PREVIEW && window.isSecureContext && "geolocation" in navigator;
    openSheet(`<h2>จุดเริ่ม</h2>
      <button type="button" class="btn wide wbtn-map" id="startGps">${ME_SVG}ใช้ตำแหน่งตอนนี้</button>
      <input class="poi-q" id="startQ" type="search" placeholder="พิมพ์ชื่อจุดเริ่ม เช่น โคราช มีโชค ท่าเรือ" aria-label="ค้นหาจุดเริ่ม" autocomplete="off">
      <button type="button" class="btn wide wbtn-map" id="startMap">${PIN_SVG}ปักหมุดจุดเริ่มบนแผนที่</button>
      <div class="routes" id="startList">${rows()}</div>
      <button type="button" class="btn" id="startBack">‹ กลับ</button>`, root => {
      const list = root.querySelector("#startList");
      root.querySelector("#startQ").addEventListener("input", e => { q = e.target.value; list.innerHTML = rows(); });
      root.querySelector("#startMap").addEventListener("click", () => mapOpen("start"));
      root.querySelector("#startBack").addEventListener("click", () => whereSheet(true));
      // where the truck is: the start picked is let go; the phone is asked once (no fix in 2 min); no fix: the road view's place, said so
      root.querySelector("#startGps").addEventListener("click", () => { START = null;
        const fresh = G.ll && G.fixAt && Date.now() - G.fixAt < 120000;
        if (fresh || !gpsOk) { if (!fresh) showToast("ยังไม่มีตำแหน่ง GPS ใช้จุดบนภาพถนนไปก่อน"); whereSheet(true); return; }
        try { navigator.geolocation.getCurrentPosition(p => { G.ll = [p.coords.latitude, p.coords.longitude]; G.fixAt = Date.now(); G.acc = p.coords.accuracy; if (S.sheet === "where" || S.sheet === "start") whereSheet(true); },
          () => { showToast("ยังหาตำแหน่งไม่ได้ ใช้จุดบนภาพถนนไปก่อน"); if (S.sheet === "start") whereSheet(true); }, { enableHighAccuracy: true, maximumAge: 60000, timeout: 8000 }); } catch (e) { whereSheet(true); } });
      list.addEventListener("click", e => { const b = e.target.closest("[data-start]"); if (!b) return; setStart(all.find(p => p.key === b.dataset.start)); });
    });
  }
  const PIN_SVG = `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M12 22s-7-6.2-7-12a7 7 0 0 1 14 0c0 5.8-7 12-7 12z"/><circle cx="12" cy="10" r="2.6"/></svg>`;
  const ME_SVG = `<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="7"/><circle cx="12" cy="12" r="2.5" fill="currentColor"/><path d="M12 2v3M12 19v3M2 12h3M19 12h3"/></svg>`;
  $("whereBtn").addEventListener("click", () => whereSheet());
  // the roads the network has, in number order (the note in "ไปไหน")
  const netRefs = () => [...new Set(Object.values(NET.edges).flatMap(e => (e.roads || []).map(r => r.ref)))].sort((a, b) => (+a || 0) - (+b || 0));
  // the blue destination sign on the road view opens "ไปไหน" before the trip (v4.6, line 6 L6-58: the row was off the screen on a small
  // phone and in landscape; the sign is always in view)
  $("guide").addEventListener("click", () => { if (!document.body.classList.contains("driving")) { if (nextTripStop(S.pos)) stopsSheet(); else whereSheet(); } }); // (v4.76: the sign shows a stop: "จุดแวะ")

  // ---------- places to deliver to (v4.1; line 6 L6-45: at most 3 taps, no network: category buttons, search by name, brand or district) ----------
  // v4.3 (user 17 Oct 23:49): markets with the shops, rice mills and silos together, ports with the depots
  const POI_CAT = { ahead: null, shop: "SM", fac: "WE", farm: "RO", depot: "LDP", pump: "G" }; // v4.4: fuel stations (not in "ข้างหน้า": too many)
  const normQ = s => (s || "").toLowerCase().replace(/[\u0E47-\u0E4C\s'’.\-()ฯ]/g, "");
  // the search index of the places, made again when the route changes (v4.4)
  let POI_HAY = null;
  const poiHay = () => POI_HAY || (POI_HAY = new Map(POIS.map(p => [p.id, normQ([p.n, p.s, p.sy, p.al, p.town, p.prov].join(" "))])));
  ROUTE_HOOKS.push(() => { POI_HAY = null; });
  function poiSideText(i) { return i.st ? "ตรงไปที่ไฟ (ไม่เลี้ยวตามเส้น)" : i.side === "C" ? "บนถนน" : i.side === "L" ? "ซ้ายมือ" : i.u ? "ขวามือ ต้องกลับรถ" : "ขวามือ"; } // (v4.15, user 22:56 answer 1 "ก": Udon city from Nong Khai, straight on at the north ring light)
  // (line 6 round 20, L6-178) the U-turn under the road past the way in: a trip note (core.js tripNotes), not this line (v4.24 draft: 3-5
  // lines at 360-390 px under the place's name)
  function poiWayIn(p) { const i = p[S.dir]; if (p.k === "X") return "จุดที่เลือกบนแผนที่"; return "ทางเข้า" + poiSideText(i) + (i.off >= 300 ? " · เข้าไป " + distText(i.off / 1000) : ""); } // (v4.17, user answer 4 "ข")
  function poiList(cat, q) {
    const words = (q || "").split(/\s+/).map(normQ).filter(Boolean), keep = POI_CAT[cat];
    return POIS.filter(p => poiAhead(p, 0.2) && (keep ? keep.includes(p.k) : p.k !== "G" || words.length) && words.every(w => poiHay().get(p.id).includes(w)))
      .map(p => ({ p, t: td(p[S.dir].d) }))
      .sort((a, b) => (words.length ? (normQ(b.p.s).startsWith(words[0]) - normQ(a.p.s).startsWith(words[0])) : 0) || a.t - b.t).slice(0, 40);
  }
  function poiRows(list) {
    if (!list.length) return `<p class="note">ไม่พบที่ข้างหน้าบนเส้นนี้ ลองเปลี่ยนคำค้นหรือหมวด</p>`;
    return list.map(o => { const i = o.p[S.dir], k = kmAt(o.t);
      return `<button type="button" class="wiz-btn" data-poi="${esc(o.p.id)}" aria-pressed="${destPoi() === o.p}"><b>${esc(o.p.br || o.p.ds ? o.p.s : o.p.n)}</b><small>${poiSideText(i)} · อีก ${distText(Math.max(0, o.t - S.pos))}${i.off >= 300 ? " · ห่างถนน " + distText(i.off / 1000) : ""}${k === null ? "" : " · กม. " + fmt0(k)}</small></button>`; }).join("");
  }
  function poiSheet() {
    S.sheet = "poi"; let cat = "ahead", q = "";
    const chips = () => Object.entries({ ahead: "ข้างหน้า", shop: "ห้าง ตลาด", fac: "โรงงาน", farm: "โรงสี ไซโล", depot: "คลัง ท่าเรือ", pump: "ปั๊ม" }).map(([k, v]) => `<button type="button" data-cat="${k}" aria-pressed="${k === cat}">${v}</button>`).join("");
    openSheet(`<h2>ไปส่งที่ไหน</h2><input class="poi-q" id="poiQ" type="search" placeholder="พิมพ์ชื่อ เช่น โลตัส ปากช่อง" aria-label="ค้นหาที่ไปส่ง" autocomplete="off">
      <div class="seg2 seg5 poi-cats" role="group" aria-label="หมวด">${chips()}</div><div class="routes poi-list" id="poiList">${poiRows(poiList(cat, q))}</div>
      ${destPoi() ? `<button type="button" class="btn" id="poiClear">ไม่ไปส่ง ไปตามเมืองปลายทาง</button>` : ""}
      <p class="note">ข้อมูลสถานที่ © ผู้ร่วมสร้าง OpenStreetMap (ODbL) · ทางเข้าคิดจากถนนใน OpenStreetMap แอปไม่เตือนช่วงที่ออกจากทางหลวงแล้ว</p>`, root => {
      const list = root.querySelector("#poiList"), redo = () => { list.innerHTML = poiRows(poiList(cat, q)); };
      root.querySelector("#poiQ").addEventListener("input", e => { q = e.target.value; redo(); });
      root.querySelector(".poi-cats").addEventListener("click", e => { const b = e.target.closest("[data-cat]"); if (!b) return; cat = b.dataset.cat; root.querySelectorAll("[data-cat]").forEach(x => x.setAttribute("aria-pressed", String(x.dataset.cat === cat))); redo(); });
      list.addEventListener("click", e => { const b = e.target.closest("[data-poi]"); if (!b) return; setDestPoi(b.dataset.poi); pickedNow(); afterDest(); closeSheet(); });
      const c = root.querySelector("#poiClear"); if (c) c.addEventListener("click", () => { setDestPoi(""); pickedNow(); afterDest(); closeSheet(); });
    });
  }
  // v4.8 (line 6 round 5, L6-65): on a trip from "ไปไหน" the place to deliver to, once tapped, is the place picked (the town picked in
  // "ไปไหน" was kept instead, and the shop was lost 119 of 120 runs after the truck left the route); none: where the trip goes now
  function pickedNow() { if (!(COR.route && COR.route.plan)) return; const cp = currentPlace(); if (cp) { G.goal = cp.key; store.set("goal", cp.key); setGoalLeft(0, 0); } }
  function afterDest() { G.arrived = false; buildTime(); buildPOIs(); renderTrip(); renderHud(); renderUpcoming(); renderStations(); drawView(); }
  $("poiBtn").addEventListener("click", poiSheet);
  $("stopBtn").addEventListener("click", () => stopsSheet()); // (v4.74; v4.76: "จุดแวะ")

  function fuelSheet() {
    S.sheet = "fuel";
    openSheet(`<h2>${fu().word}เหลือกี่ขีด</h2><div class="gaugewrap">${gaugeHtml()}</div><div class="rangebox">${rangeHtml()}</div>
      <div class="seg2 seg3" role="group" aria-label="น้ำหนักรถ">${LOADS.map(([k, w]) => `<button type="button" data-load="${k}" aria-pressed="${S.load === k}">${w}</button>`).join("")}</div>
      <div class="fillrow"><label class="field fill"><span>เติมกี่${fu().unit} (ถ้ารู้)</span><input id="fillL" type="number" inputmode="decimal" enterkeyhint="done" min="1" max="3000"></label>
      <button type="button" class="btn big" data-full>เติมเต็มถังแล้ว</button></div>${nextFuelHtml()}`, bindGauge);
  }
  function nextFuelHtml() {
    const p = fuelPlan(S.pos), o = p.pick || p.late[0];
    if (!o) return p.resAt === null ? `<p class="nextfuel">${ICON.fuel}<span>${fu().word}พอถึง${endName()} ไม่ต้องแวะเติม</span></p>` : "";
    const last = p.pick && p.pick === p.stops[p.stops.length - 1];
    return `<p class="nextfuel ${p.pick && !last ? "" : "danger"}">${ICON.fuel}<span>${!p.pick ? "ปั๊มถัดไป" : last ? "ปั๊มสุดท้ายก่อนใกล้หมด" : "ควรเติมที่"} <b>${stName(o.s)}</b> อีก ${distText(Math.max(0, o.t - S.pos))} ${sideText(o.s)}</span></p>`;
  }
  function afterFuelChange() { renderTrip(); renderHud(); renderUpcoming(); renderStations(); renderCar(); if (S.sheet === "fuel") fuelSheet(); }
  function setLoad(l) { if (l === S.load) return; const left = leftAt(S.pos), f0 = full(); S.load = l; store.set("load", l === "empty" ? "empty" : "full"); store.set("half", l === "half" ? "1" : ""); if (full() !== f0) buildRuns(); /* (P57 needed it; the gate is not called since v4.18 and the runs do not depend on the load — kept so the gate can come back as it was, line 3 round 16 P70) */ buildFuelUse(); FS.lv = (left + useBetween(0, S.pos)) / tankSize(); saveFS(); ALERTS = buildAlerts(); buildTime(); afterFuelChange(); }

  // which truck, and what the plan is for (trip card, first-run summary)
  const vehName = () => { if (VT_NAME[S.vt]) return VT_NAME[S.vt]; /* (v4.74) the vehicle as the driver picks it */ const v = curVeh(); return v ? v.brand + " " + v.model : (S.brand ? S.brand + " " : "") + "รถ" + (/^\d/.test(CLS[vCls()].name) ? " " : "") + CLS[vCls()].name + (S.fuel !== "diesel" ? " " + fu().name : ""); };
  // (v4.17, L8-13 · user 22 Oct 2026 09:49 "9.ข") three loads: half a load counts its fuel between the two, and is driven as loaded
  const LOADS = [["full", "รถหนัก"], ["empty", "รถเปล่า"]]; // (v4.74, user 29 Nov 2026 13:44 "รถเปล่าและรถหนัก")
  const loadWord = () => (LOADS.find(x => x[0] === S.load) || LOADS[0])[1];
  const loadText = () => vtTruck() ? loadWord() : ""; // (v4.74)

  // ---------- heads-up display on the road view ----------
  function recSpeed() { const d = S.plan; return d ? (d.kind === "tier" ? d.hi : d.v) : null; }
  const clock = h => { const d = new Date(Date.now() + h * 3600e3); return d.getHours() + ":" + String(d.getMinutes()).padStart(2, "0"); };
  const dur = h => { const m = Math.max(1, Math.round(h * 60)); return m < 60 ? m + " นาที" : Math.floor(m / 60) + " ชม." + (m % 60 ? " " + (m % 60) + " นาที" : ""); };
  // (line 6 round 19, L6-161) the blue sign's name, where it does not fit: v4.23 cut the three ends in Ubon to "อุบลฯ (วงเวี…" "อุบลฯ (แยกคำ…"
  // and 8 of the 17 new places ("HomePro อุบลรา…"). First the word "แยก"/"วงเวียน" in brackets goes ("อุบลฯ (ดงอู่ผึ้ง)": the title bar and
  // the trip card keep the whole name), then the letters get smaller down to 15 px; still too long: two lines of 14 px broken at a space
  // ("Global House" / "ร้อยเอ็ด": the row is as tall as the number beside it). Done again only when the name, the room for it (the number
  // beside it), driving/not or the fonts change
  let gpKey = "";
  function fitPlace(n) {
    const el = $("gPlace"), cw = el.clientWidth, key = n + "#" + cw + "#" + document.body.classList.contains("driving") + "#" + (document.fonts ? document.fonts.status : "");
    if (key === gpKey) return;
    el.classList.remove("two"); el.style.fontSize = ""; el.textContent = n; gpKey = cw ? key : ""; // not laid out (a sheet over it, loading): again next time
    if (!cw || el.scrollWidth <= cw + 1) return;
    const n2 = n.replace(/\((?:สี่แยก|สามแยก|แยก|วงเวียน|ทางต่างระดับ)\s*/, "("); el.textContent = n2; // (line 6 round 31: "หินกอง (ทล.1–33)")
    for (let f = Math.round(parseFloat(getComputedStyle(el).fontSize)) - 1; f >= 15; f--) { el.style.fontSize = f + "px"; if (el.scrollWidth <= cw + 1) return; }
    el.style.fontSize = ""; el.classList.add("two"); el.innerHTML = n2.split(" ").map(w => `<i>${esc(w)}</i>`).join(" ");
    // (line 6 round 21, L6-188) a word wider than the line was clipped mid-word: "ด่านสะพานมิตรภ…" / "2 ›" (the Friendship Bridge checkpoint
    // before the trip at 360 px), "กิตติสุขสันต์พลาสติก", and 15 older names at 360 px. That word may break where Thai words meet (the browser's
    // word breaks), still two lines at most; the other words keep whole
    const er = el.getBoundingClientRect();
    el.querySelectorAll("i").forEach(i => { const r = i.getBoundingClientRect(); if (r.width > cw || r.right > er.right + 0.5) i.classList.add("brk"); });
  }
  function renderHud() {
    const t = S.pos, on = !!G.mode; S.plan = planAt(t);
    // GPS: age of the last fix; lost = no fix for 10 s after having one (position and speed stand still while the truck rolls on)
    const age = G.mode === "gps" && G.fixAt ? (Date.now() - G.fixAt) / 1000 : null, lost = age !== null && age > 10;
    // the panel shows only dangerous road, fuel and the 4-hour rest reminders; a normal road, off the route, arrived: no panel
    // (user, 17 Oct: "ทางปกติหรืออย่างอื่นไม่ต้องแจ้งเตือน เตือนเฉพาะทางอันตราย และน้ำมัน"). Off the route shows on the km post and the GPS tag
    let cur = on && (G.off || G.pending || t >= endT() - 0.3) ? null : currentAlert(t);
    // (v4.12, line 6 round 8, L6-89) stopped before a level crossing (every vehicle stops there when it has no light or barrier): a
    // position drifting past the end of the crossing's banner keeps the banner, so the next warning (the red light past the bend at Hin
    // Dat) is not shown or said while the truck waits and the driver listens for a train; a truck moving off lets it go as before
    if (on && G.rxHold && !(cur && /^rx/.test(cur.a.id) && cur.ahead === 0)) { const h = ALERTS.find(a => a.id === G.rxHold);
      if (h && t > h.until && t <= h.until + 0.25 && (G.speed === null || G.speed < (G.spdPos ? 15 : 5)) && !G.off && !G.pending) cur = { a: h, ahead: 0 }; else G.rxHold = null; }
    if (cur && /^rx/.test(cur.a.id) && cur.ahead === 0) G.rxHold = cur.a.id;
    S.cur = cur;
    const bn = $("banner");
    bn.hidden = !cur; $("stage").classList.toggle("noban", !cur);
    if (cur) {
      bn.dataset.level = cur.ahead > 0 && cur.a.level === "danger" ? "warn" : cur.a.level;
      bn.classList.toggle("tappable", !!(cur.a.steps && cur.a.steps.length));
      $("bIcon").innerHTML = ICON[cur.a.icon] || ICON.info;
      // the panel shows the short word (L6-04); the full title is in the steps sheet and in the spoken sentence
      // GPS lost: no distance, it would stand still while the truck rolls on (L6-22)
      const wt = lost ? "" : (whenText(cur, t) || "").replace(/^เหลืออีก /, "เหลือ ");
      // fitted for the widest distance this warning can show ("เหลือ" once inside a stretch, else "อีก"), so the size holds from the first
      // "อีก 2.5 กม." to the last "ตอนนี้" (L6-25)
      setBanner(cur.a.head || cur.a.title, wt, cur.a.bline || cur.a.line || "", cur.a.id, !wt ? "" : cur.a.end !== undefined ? "เหลือ 88.8 กม." : "อีก 88.8 กม.");
    } else { banKey = ""; banFit = ""; $("bTitle").textContent = ""; $("bWhen").innerHTML = ""; $("bLine").textContent = ""; $("stage").style.setProperty("--ban-b", "0px"); }
    // km post and the grade here
    // "~" on the km post: GPS lost, the position is an estimate (L6-37)
    // off the route (v4.6, line 6 L6-57): no km post, speed sign or graph of the route left behind (the km of 304 showed on Hwy 24)
    $("stage").classList.toggle("offroute", !!(on && G.off));
    const kmv = kmAt(t); $("kmNum").textContent = kmv === null || (on && G.off) ? "–" : (G.dr ? "~" : "") + fmt(kmv, 0); const rdT = roadAt(sd(t)); $("kmRoad").textContent = on && G.off ? (G.lastMile ? "ทางเข้าจุดส่ง" : "นอกเส้นทาง") : rdLong(rdT);
    { const am = on && G.off ? "" : ampAt(sd(t)), ka = $("kmAmp"); if (ka.textContent !== am) ka.textContent = am; ka.hidden = !am; } // (v4.58) the district
    $("shield").textContent = rdT; $("shield").hidden = !isHwy(rdT); // (v4.11) no number on a town road
    // grade chip only on the steep stretches, showing that stretch's steepest grade, so it never disagrees with the warning above it
    const gr = RUNS.find(r => r.tier === "steep" && t >= r.t0 && t <= r.t1), gc = $("gradeChip");
    gc.hidden = !gr; if (gr) { gc.textContent = (gr.sign < 0 ? "ลง " : "ขึ้น ") + fmt(gr.p90, 0) + "%"; gc.classList.add("steep"); }
    // fuel
    // the escape-ramp sign stays all the way down, even when fuel is low: no pump and no stopping on the descent; the fuel chip comes
    // back after the last ramp (v3.1, line 6 L6-21; v2.6 let low fuel win). GPS lost: the ramp's km post, not a distance standing still (L6-22)
    const fl = fuelLevel(t), ra = rampAhead(t), fc = $("fuelChip");
    if (ra) {
      const kr = kmAt(ra.t);
      fc.dataset.lvl = "ramp"; fc.setAttribute("aria-label", "ทางหนีภัยข้างหน้า ฝั่งซ้าย");
      fc.innerHTML = `${ICON.ramp}<span class="rc"><small>ทางหนีภัย ซ้าย</small><span class="rcd">${lost ? (kr === null ? "" : `<small>กม.</small><b class="num">${fmt0(kr)}</b>`) : ra.dist < 0.05 ? "<b>ตอนนี้</b>" : whenHtml("อีก " + distText(ra.dist))}</span></span>`;
    } else {
      fc.dataset.lvl = fl; fc.setAttribute("aria-label", "น้ำมันและระยะวิ่ง");
      fc.innerHTML = `${ICON.fuel}<span>${fmt0(r10(rangeKm(leftAt(t))))} กม.</span>`;
    }
    // speeds
    // no fix yet, or none for 10 s: the speed is unknown, not the last value. Lost: the speed box turns red and says so (L6-22: the
    // floating tag covered the escape-ramp sign and the sound button)
    const noFix = G.mode === "gps" && (age === null || lost);
    // (off the route the speed is still the GPS's own, with nothing to compare it to: L6-57)
    const rec = recSpeed(), v = on && !noFix && G.speed !== null ? G.speed : null, d = S.plan;
    $("spdBox").hidden = !on;
    $("spdNow").textContent = v === null ? "–" : fmt0(v); $("spdUnit").textContent = lost ? "ไม่มี GPS" : "กม./ชม.";
    const tol = d.ramp || d.ease || d.fresh ? 10 : 5, cap = capV(), atCap = !!cap && !!rec && rec >= cap && !(d.ramp || d.ease || d.fresh);
    // (v4.58) where the sign is at the driver's own top speed: yellow from it (reached), red over it by more than 3
    $("spdBox").dataset.state = lost ? "lost" : v === null ? "idle" : G.off ? "ok" : atCap ? (v > cap + CAP_TOL ? "over" : v >= cap ? "near" : "ok") :
      rec && v > rec + tol ? "over" : rec && v > rec ? "near" : "ok";
    $("recNum").textContent = d.kind === "tier" ? d.lo + "–" + d.hi : String(rec);
    $("recSign").classList.toggle("range", d.kind === "tier"); $("recSign").classList.toggle("long", d.kind === "tier" && (d.lo + "–" + d.hi).length >= 5);
    // gear plate: the number is what the driver reads at a glance, so it is big and the word small (line 6, L6-13)
    const pl = d.plate || "", gm = /^เกียร์\s?(.+)$/.exec(pl), gb = $("gearBadge");
    gb.hidden = !pl; gb.innerHTML = gm ? `<span>เกียร์</span><b>${esc(gm[1])}</b>` : esc(pl); gb.classList.toggle("word", !!pl && !gm);
    // distance sign
    const left = Math.max(0, endT() - t), hrs = timeLeft(t);
    $("gDist").textContent = fmt(left, left < 10 ? 1 : 0);
    $("gEta").textContent = on ? "ถึงราว " + clock(hrs) + " น." : "ใช้เวลาราว " + dur(hrs) + " ไม่รวมพัก";
    // a place off the highway (v4.1, line 6 L6-46): near the way in the bottom line says where to turn off — no banner, no sound
    const pp = destPoi(), pi = pp && pp[S.dir];
    if (pi && on && G.lastMile && TRK.rp && TRK.rp.builtin) { // (v4.50) the way in to the port: what is left of it
      const dl = Math.max(0, TRK.rp.cum[TRK.rp.cum.length - 1] - TRK.rp.s) / 1000; $("gDist").textContent = fmt(dl, dl < 10 ? 1 : 0); $("gEta").textContent = "ตามทางเข้าท่าเรือ";
    } else if (pi && on && G.lastMile && G.ll && isFinite(pp.lat)) { // off the highway to the place (v4.3, L6-47): how far it is in a straight line
      const dl = hav(G.ll, [pp.lat, pp.lon]) / 1000; $("gDist").textContent = fmt(dl, dl < 10 ? 1 : 0); $("gEta").textContent = "ระยะเส้นตรงถึงที่ส่ง";
    } else if (pi && on) {
      if (left <= 0.05) { if (pi.off >= 300) $("gEta").textContent = "เข้าไปอีก " + distText(pi.off / 1000); }
      else if (left <= (pi.side === "R" && pi.u ? 2 : 1)) $("gEta").textContent = pi.st ? "↑ ตรงไปที่ไฟ" : pi.side === "C" ? "จุดที่เลือกบนแผนที่" : pi.side === "L" ? "↰ แยกซ้าย" : pi.u ? "อยู่ขวามือ ต้องกลับรถ" : "↱ แยกขวา";
    }
    // (v4.74) the next stop ahead (one picked in "ไปไหน", a loaded truck's weigh station): the blue sign is its name and distance, the end's below
    const nst = nextTripStop(t);
    if (nst && !(pi && on && G.lastMile)) { const ls = Math.max(0, nst.t - t); $("gDist").textContent = fmt(ls, ls < 10 ? 1 : 0); $("gEta").textContent = "จุดแวะ · ถึง" + endName() + " อีก " + fmt(left, left < 10 ? 1 : 0) + " กม."; fitPlace(nst.n); }
    else fitPlace(endName());
    // gps status under the km post, only when it matters: searching, weak (worse than ±30 m), off the route. Lost is in the speed box
    // off the route (v4.3, L6-42, user 17 Oct 23:49 "5.yes"): a road with no data must not look safe — a dashed tag says the app has no
    // warnings here; on another road of the network, which one. Left the highway at the way in to the place chosen: a small grey tag (L6-47)
    let gt = "", st = "", gh = "";
    if (G.mode === "demo") { gt = "จำลอง เร็วกว่าจริง " + DEMO_X + " เท่า"; st = "demo"; }
    else if (G.mode === "gps" && G.off && G.lastMile) { gt = "ทางเข้าจุดส่ง · ไม่มีข้อมูลเตือน"; st = "last"; }
    else if (G.mode === "gps" && G.off) {
      st = "nodata"; const far = distText(G.offDist / 1000);
      if (G.offRoad) { gt = "ไม่มีคำเตือน " + rdName(G.offRoad) + " · ไม่ใช่เส้นที่เลือก ห่าง " + far; gh = `<b>ไม่มีคำเตือน ${esc(rdName(G.offRoad))}</b><small>ไม่ใช่เส้นที่เลือก · ห่าง ${far}</small>`; }
      else { const nr = offNear(); // (v4.53, the user 7 Nov 22:24: "ถ้าคนขับตั้งใจออกนอกทางเองละ") the nearest road of the app, how far and which side
        const tail = nr && nr.dist >= 150 ? " · ถนนในแอปใกล้สุด " + nr.name + " " + distText(nr.dist / 1000) + " " + nr.side : " · ห่างเส้นทาง " + far;
        gt = "ยังไม่มีข้อมูลเส้นนี้" + tail; gh = `<b>ยังไม่มีข้อมูลเส้นนี้</b><small>${esc(tail.slice(3))}</small>`; }
    }
    else if (G.mode === "gps") {
      if (age === null) { gt = G.err || "กำลังหา GPS…"; st = "wait"; }
      else if (!lost && (G.acc || 99) > 30) { gt = "GPS ไม่แม่น ±" + fmt0(G.acc || 0) + " ม."; st = "fair"; }
    }
    $("gpsTag").dataset.st = st; if (gh) $("gpsTag").innerHTML = gh; else $("gpsTag").textContent = gt; $("gpsTag").hidden = !gt;
    renderBranch(t, on && (G.off || G.pending || G.lastMile || t >= endT() - 0.3), !!gt);
    V.pickTs = fuelPlan(t).stops.map(o => o.t);
  }
  // (v4.53) off every road of the app: the nearest one (RT_NET.where over all the edges, within 30 km), its name there, how far, and which
  // side of the way the truck goes (ข้างหน้า ทางขวา ทางซ้าย ข้างหลัง; parked with no heading: the compass). Worked out again after 50 m
  let OFFN = null;
  function offNear() {
    if (!G.ll) return null;
    if (OFFN && hav(OFFN.ll, G.ll) < 50) return OFFN.r;
    let r = null;
    try { const w = RT_NET.where(G.ll[0], G.ll[1], 30000);
      if (w) { const P = RT_NET.decode(w.id); let k = 1; while (k < P.length - 1 && P[k][0] < w.d) k++; const a = P[k - 1], b = P[k], f = Math.max(0, Math.min(1, (w.d - a[0]) / ((b[0] - a[0]) || 1)));
        const x = a[1] + (b[1] - a[1]) * f, y = a[2] + (b[2] - a[2]) * f, ll = [(y + NET.o[1]) / 110574, (x + NET.o[0]) / NET.kx], bg = brgOf(G.ll, ll), hd = myHeading();
        const e = NET.edges[w.id], rr = (e.roads || []).find(q => w.d >= q.d0 - 1e-6 && w.d <= q.d1 + 1e-6), ref = rr ? rr.ref : e.road;
        let side; if (hd === null) side = "ทาง" + ["เหนือ", "ตะวันออกเฉียงเหนือ", "ตะวันออก", "ตะวันออกเฉียงใต้", "ใต้", "ตะวันตกเฉียงใต้", "ตะวันตก", "ตะวันตกเฉียงเหนือ"][Math.round(bg / 45) % 8];
        else { const rel = (bg - hd + 540) % 360 - 180; side = Math.abs(rel) <= 45 ? "ข้างหน้า" : Math.abs(rel) >= 135 ? "ข้างหลัง" : rel > 0 ? "ทางขวา" : "ทางซ้าย"; }
        r = { id: w.id, dist: hav(G.ll, ll), name: rdName(ref), side, ll }; } } catch (e) { r = null; }
    OFFN = { ll: G.ll.slice(), r }; return r;
  }
  // ---------- (v4.21 draft, line 6 round 16) a road of the network leaves the route here: which way, its number, where it goes ----------
  // User, 22 Oct 2026 21:59 "เชื่อมทุกเส้นทีมีข้อมูลแล้วหากัน แบบว่าเวลาขับผ่านจะเห็นว่า มีทางให้เลี้ยวไปได้": a green sign under the fuel chip
  // from 1.5 km before the junction until 100 m past it (COR.br, net.js) — no voice, no banner, no sound (user rule 1), never over the
  // warning panel or the fuel chip (it sits under them; with no room left above the speed sign or the speed box it is not shown). One
  // junction at a time, up to two roads, the one leaving on the left first. Not at a junction where the route turns itself (net.js).
  // Standing still (the buttons are back, 30 s), a tap and a second tap within 5 s go that way (goWay: the route on to its far town)
  const BR = { ahead: 1.5, past: 0.1, ask: 5000 };
  let brKey = "", brAsk = null, brNowL = [];
  const brOrder = { L: 0, S: 1, U: 2, R: 3 };
  function brAt(t) {
    const A = ((COR.br || {})[S.dir] || []).map(b => Object.assign({ t: td(b.d) }, b)).filter(b => t >= b.t - BR.ahead && t <= b.t + BR.past);
    if (!A.length) return [];
    const t0 = Math.min(...A.map(b => b.t));
    return A.filter(b => b.t - t0 < 0.3).sort((a, b) => brOrder[a.side] - brOrder[b.side] || a.t - b.t).slice(0, 2);
  }
  // (v4.22 draft, line 6 round 17, L6-147 · user 23 Oct 2026 01:05 "1 ก") where the route turns itself (COR.tn, net.js turns): the same
  // sign with a yellow edge, the way the route goes — "↱ 23 มหาสารคาม · ร้อยเอ็ด 800 ม." — from 1.5 km before where it leaves until 100 m
  // past it (or past the corner of the ramp / parallel road it takes, net.js e). On the screen only: no voice, no banner, no tap.
  // The route's own way comes first: a road of the network that leaves at the same junction (within 300 m) or after it is not shown
  // until the truck is past (one sign, one arrow to follow: Ban Phai going to Roi Et has "↱ 23" only, not the Hwy 2 on to Khon Kaen as
  // well); a junction before it shows first. Names on both signs without the part in brackets ("อุบลฯ (แยกคำน้ำแซบ)" -> "อุบลฯ")
  let tnKey = "";
  function tnAt(t) {
    const T = ((COR.tn || {})[S.dir] || []).map(b => Object.assign({ t: td(b.d), te: td(b.e == null ? b.d : b.e) }, b)).filter(b => t >= b.t - BR.ahead && t <= Math.max(b.t + BR.past, b.te));
    return T.sort((a, b) => a.t - b.t)[0] || null;
  }
  // (line 6 round 18, L6-157) a name whose town is the junction's own — both ends of Ubon's ring road are "อุบลฯ (…)": at แยกลือคำหาญ the
  // sign to the other end read "231 อุบลฯ" — is its part in brackets: "↰ 231 แยกคำน้ำแซบ"
  const sgnName = (n, here) => { const s = String(n || ""), m = /^(.*?)\s*\(([^)]*)\)\s*$/.exec(s); return !m ? s : here && m[1] === here ? m[2] : m[1]; };
  const hereOf = b => { const x = b.node && NET.nodes[b.node]; return x ? sgnName(x.n) : ""; };
  // (line 6 round 27, L6-234) where a tap goes: the name the branch's walk reached (net.js "go": "พล" on "พล · ขอนแก่น", as v4.30 went)
  const brGoName = b => b.go !== undefined ? b.go : b.to[b.to.length - 1];
  // (v4.64 · user 13 Nov 2026 19:10 "ทางมี 4 เลน จะแสดงเลนที่ต้องอยู่ ช่วงที่ผ่านแยกแบบนี้", 22:48 "ทำในรุ่นถัดไปได้เลย") the lanes before
  // the junction where the route turns (net.js turns "ln", OSM's lane arrows): a row under the route's own sign, one arrow box a lane, left to
  // right, the arrows the route takes yellow in the lanes to be in, the rest dim. Until the truck is where it leaves the road it is on; on
  // the screen only (no voice, no beep, user rule). Where the sign with the row would lie over something, the sign without it (as before)
  const LNP = {
    through: '<path d="M12 21.5V4.5"/><path d="M8.2 8.3L12 4.5l3.8 3.8"/>',
    left: '<path d="M12 21.5V12a3.5 3.5 0 0 0-3.5-3.5H4.5"/><path d="M8.3 4.7L4.5 8.5l3.8 3.8"/>',
    right: '<path d="M12 21.5V12a3.5 3.5 0 0 1 3.5-3.5h4"/><path d="M15.7 4.7l3.8 3.8-3.8 3.8"/>',
    slight_left: '<path d="M12 21.5V14L6 8"/><path d="M6 13V8h5"/>',
    slight_right: '<path d="M12 21.5V14l6-6"/><path d="M18 13V8h-5"/>',
    sharp_left: '<path d="M12 21.5V10l-6 6"/><path d="M6 11v5h5"/>',
    sharp_right: '<path d="M12 21.5V10l6 6"/><path d="M18 11v5h-5"/>',
    reverse: '<path d="M12 21.5V9a3.5 3.5 0 0 1 7 0v7"/><path d="M15.5 12.5l3.5 3.5 3.5-3.5"/>'
  };
  const lnArrow = x => LNP[x] || LNP.through; // (none, merge_to_left / _right: an arrow on)
  function lanesHtml(ln) {
    const n = ln.a.length, on = ln.ok.map((v, i) => v ? i + 1 : 0).filter(Boolean);
    const lab = "ช่องจราจร " + n + " ช่อง ใช้ช่องที่ " + on.join(" กับ ") + " จากซ้าย";
    return `<span class="ln" role="img" aria-label="${esc(lab)}">` + ln.a.map((s, i) => { const xs = s.split(";"), lit = !!ln.ok[i];
      return `<i class="${lit ? "on" : ""}"><svg viewBox="0 0 24 24" aria-hidden="true">` + xs.map(x => `<g${lit && ln.w.indexOf(x) >= 0 ? ' class="w"' : ""}>${lnArrow(x)}</g>`)
        .sort((a, b) => (a.indexOf('class="w"') >= 0) - (b.indexOf('class="w"') >= 0)).join("") + "</svg></i>"; }).join("") + "</span>";
  }
  function renderBranch(t, away, gpsOn) {
    const el = $("brChip"), tn = $("tnChip"), own = away ? null : tnAt(t), A0 = away ? [] : brAt(t);
    const A0r = own ? A0.filter(b => !(isRural(b.ref) && b.t > own.t - BR.ahead)) : A0; // (v4.66) a rural road before the route's own turn: not shown
    const A = own && (!A0r.length || Math.min(...A0r.map(b => b.t)) > own.t - 0.3) ? [] : A0r, O = A.length ? null : own;
    if (brAsk && Date.now() > brAsk.until) brAsk = null;
    // (L6-149: the buttons coming back when the truck stands — รถเสีย after 3 s, the rest after 30 s — fit the signs again: in landscape
    // the sign lay over the top of "รถเสีย", checked only while the buttons were hidden)
    const bc = document.body.classList, base = "#" + gpsOn + "#" + ($("stage").style.getPropertyValue("--ban-b") || "") + "#" + $("stage").clientWidth + "#" + bc.contains("moving") + bc.contains("helpok") + "#" + (V.tbox ? V.tbox.map(v => Math.round(v / 8)).join(",") : ""); // (L6-227: and where the truck arrow is)
    const dist = A.length ? Math.min(...A.map(b => b.t)) - t : O ? O.t - t : 0, dT = dist > 0.05 ? distText(dist) : "";
    const key = A.map(b => b.side + b.ref + b.to.join("|") + (brAsk && brAsk.k === b.side + b.ref + b.t ? "?" : "")).join("/") + "#" + (A.length ? dT : "") + base;
    if (O) O.lnOn = !!(O.ln && t < O.t); // (v4.64) its lanes, until where it leaves
    const okey = O ? O.side + O.ref + O.to.join("|") + "#" + dT + (O.lnOn ? "#ln" + O.d : "") + base : "";
    brNowL = A;
    if (key !== brKey) { brKey = key; el.classList.toggle("gpson", gpsOn); if (!A.length) { el.hidden = true; el.innerHTML = ""; } else fitSign(el, A, dT, gpsOn, false); }
    if (okey !== tnKey) { tnKey = okey; tn.classList.toggle("gpson", gpsOn); if (!O) { tn.hidden = true; tn.innerHTML = ""; } else fitSign(tn, [O], dT, gpsOn, true); }
  }
  function fitSign(el, A, dT, gpsOn, own) {
    const word = b => b.kind === "atg" ? "ชิดซ้าย " : b.side === "L" ? "เลี้ยวซ้าย " : b.side === "R" ? "เลี้ยวขวา " : b.side === "U" ? "กลับรถ " : "ตรงไป ";
    // (v4.24) the surface road beside a tunnel (net.js "atg"): its words, not a road number
    const rdOf = b => b.lab || rdName(b.ref);
    const item = (b, i, names, r2) => { const ask = !own && brAsk && brAsk.k === b.side + b.ref + b.t, hr = hereOf(b), to = b.to.map(n => sgnName(n, hr)), nm = names === 2 ? to.join(" · ") : names === 1 ? (to[to.length - 1] || "") : "";
      const tag = own ? "span" : "button", lab = own ? "ตามเส้น " + word(b) + rdOf(b) + (to.length ? (b.lab ? " " : " ไป ") + to.join(" ") : "")
        : (b.side === "L" ? "แยกซ้าย " : b.side === "R" ? "แยกขวา " : b.side === "U" ? "กลับรถ " : "ตรงไป ") + rdName(b.ref) + " ไป " + b.to.join(" ");
      return `<${tag}${own ? "" : ' type="button"'} class="br-it${ask ? " ask" : ""}${r2 ? " r2" : ""}" data-i="${i}" ${own ? 'role="img" ' : ""}aria-label="${esc(lab)}">`
        + `<span class="br-a">${ICON[b.side === "L" ? "brL" : b.side === "R" ? "brR" : b.side === "U" ? "brU" : b.side === "S" ? "brS" : "up"]}</span>`
        + `<b class="br-r${isHwy(b.ref) ? "" : " town"}">${esc(isHwy(b.ref) ? b.ref : rdOf(b))}</b>`
        + (ask ? `<span class="br-n">แตะอีกครั้ง ไป${esc(sgnName(brGoName(b), hr) || rdName(b.ref))}</span>` : nm ? `<span class="br-n">${esc(nm)}</span>` : "") + `</${tag}>`; };
    // the widest that fits beside the km post (and the GPS tag under it, when it shows): two names (one road) or one each (two roads),
    // then one name, then the number only. The route's own turn keeps the distance before a second name (where to turn comes first)
    el.style.right = "";
    const st = $("stage"), land = getComputedStyle(el).right !== "12px", room = land ? Math.min(330, Math.round(st.clientWidth * 0.5))
      : st.clientWidth - 24 - Math.max($("kmChip").offsetWidth || 92, gpsOn ? $("gpsTag").offsetWidth : 0) - 8;
    el.hidden = false;
    // (v4.24) the surface road beside a tunnel: how far before its words "ไม่ลงอุโมงค์" (where to keep left comes first; at 360 px the three
    // did not fit and the distance went)
    const steps = own && A[0].kind === "atg" ? [[1, true], [0, true], [1, false], [0, false]] : own ? [[2, true], [1, true], [2, false], [1, false], [0, true], [0, false]] : [].concat(...[A.length > 1 ? 1 : 2, 1, 0].map(n => [[n, true], [n, false]]));
    // (v4.64) the lanes: a row under the sign (the sign's own row as before, its width what has to fit)
    const lnH = own && A[0].lnOn && A[0].ln ? lanesHtml(A[0].ln) : "", wrap = h => lnH ? `<span class="br-row">${h}</span>${lnH}` : h;
    el.classList.toggle("lanes", !!lnH);
    const tryAll = (w, list) => { for (const [names, withD] of list) {
      el.innerHTML = wrap(A.map((b, i) => item(b, i, names)).join("") + (withD && dT ? `<span class="br-d">${whenHtml(dT)}</span>` : ""));
      if (el.scrollWidth <= w + 1) return names; } return -1; };
    // (line 6 round 19, L6-164) before the names go, the smaller letters a 360 px screen has ("tight"): at 390 px Sikhio's two roads read
    // "↰ 24 ↰ 201 600 ม." (numbers only) where 360 px had "↰ 24 นางรอง ↰ 201 ชัยภูมิ"
    // (line 6 round 27, L6-234) two roads whose names do not fit side by side even so (Sida on Hwy 2 at 360 / 390 px read "↰ 202 ↱ 202 500 ม.",
    // and with "พล · ขอนแก่น" the 2 x 2 at 390 / 412 px would): one row each, the distance on the right of both — two names a row, else one
    // (the far one, as side by side) — before the numbers alone side by side. Not where the two rows would lie over anything (below: one row)
    const rows2 = !own && A.length > 1 ? [[2, true], [2, false], [1, true], [1, false]] : null;
    const tryRows = (w, list) => { el.classList.add("two"); for (const [names, withD] of list) {
      el.innerHTML = item(A[0], 0, names) + (withD && dT ? `<span class="br-d">${whenHtml(dT)}</span>` : "") + item(A[1], 1, names, true);
      if (el.scrollWidth <= w + 1) return names; } el.classList.remove("two"); return -1; };
    const fitIn = (w, flat) => { el.style.maxWidth = w + "px"; el.classList.remove("tight", "two"); const got = tryAll(w, steps), named = steps.filter(x => x[0] > 0 && !(own && A[0].kind === "atg" && !x[1]));
      if (got > 0 || !named.length) return;
      el.classList.add("tight"); if (tryAll(w, named) > 0) return;
      el.classList.remove("tight");
      if (rows2 && !flat) { if (tryRows(w, rows2) > 0) return; el.classList.add("tight"); if (tryRows(w, rows2) > 0) return; el.classList.remove("tight"); }
      tryAll(w, steps); };
    // no room between the panels above and the speed sign / speed box / buttons below: not shown (the warning panel comes first)
    const hits = () => { const r = el.getBoundingClientRect(); return ["recSign", "spdBox", "btnHelp", "btnMute", "btnMap", "btnList", "gpsTag", "kmChip", "fuelChip", "banner"].filter(id => { const o = $(id); if (!o || o.hidden || !o.offsetWidth || getComputedStyle(o).visibility === "hidden") return false;
      const q = o.getBoundingClientRect(); return q.left < r.right - 1 && q.right > r.left + 1 && q.top < r.bottom - 1 && q.bottom > r.top + 1; }); };
    // (L6-227, below) the truck arrow before the trip
    const tk = G.mode ? null : truckBox(), over = () => { const r = el.getBoundingClientRect(); return !!tk && r.top < tk[3] - 1 && r.bottom > tk[1] + 10 && r.left < tk[2] - 1 && r.right > tk[0] + 1; }; // (its tip: 10 px of the box, the arrow's point)
    fitIn(room); let h = hits();
    if (el.classList.contains("two") && (h.length || over())) { fitIn(room, true); h = hits(); } // (L6-234: the two rows lie over something: one row, as v4.30)
    // (L6-149) only a round button in the way (standing, landscape: รถเสีย, 2D): the sign moves left of it, narrower, before it is left out
    if (h.length && h.every(id => /^(btnHelp|btnMute|btnMap|btnList)$/.test(id))) {
      const nr = Math.min(...h.map(id => $(id).getBoundingClientRect().left)) - 6, sh = Math.ceil(el.getBoundingClientRect().right - nr),
        lim = Math.max($("kmChip").getBoundingClientRect().right, gpsOn && !$("gpsTag").hidden ? $("gpsTag").getBoundingClientRect().right : 0) + 8, w2 = Math.min(room - sh, Math.floor(nr - lim));
      if (w2 >= 120) { el.style.right = (parseFloat(getComputedStyle(el).right) + sh) + "px"; fitIn(w2, true); h = hits(); }
    }
    // (line 6 round 26, L6-227) the truck arrow is not under the sign: before the trip on a short phone or in landscape the sign under the fuel
    // chip lay 28-39 px over it (375 × 667, 412 × 732, 800 × 360). Narrower from the right, clear of it (the names go first, as beside the km
    // post), else not shown. Its tip may go 10 px under the sign's foot (the box's top 10 px: the arrow's point, 375 × 812 under a 157 px panel:
    // 6 px, the sign whole "↰ 2 นาข่า · หนองคาย 500 ม.")
    // (before the trip only: on a trip the sign stays as v4.29 had it — test_l6r17 L6-149, landscape, left of รถเสีย)
    if (!h.length && tk) {
      if (over()) { const w3 = Math.floor(el.getBoundingClientRect().right - tk[2] - 8); if (w3 >= 90) { fitIn(Math.min(w3, parseFloat(el.style.maxWidth) || w3), true); h = hits(); } if (over()) h.push("truck"); } }
    if (h.length && lnH) return fitSign(el, [Object.assign({}, A[0], { lnOn: false })], dT, gpsOn, own); // (v4.64: the row in the way: without it)
    if (h.length) el.hidden = true;
  }
  const truckBox = () => { const b = V.tbox, cv = $("view"); if (!b || !cv || !cv.offsetWidth) return null; const q = cv.getBoundingClientRect(); return [q.left + b[0], q.top + b[1], q.left + b[2], q.top + b[3]]; };
  // a tap (standing still; while the truck moves the sign takes no taps): the first asks, a second within 5 s goes that way
  $("brChip").addEventListener("click", e => {
    const it = e.target.closest(".br-it"); if (!it || document.body.classList.contains("moving")) return;
    const b = brNowL[+it.dataset.i]; if (!b) return;
    const k = b.side + b.ref + b.t;
    if (!brAsk || brAsk.k !== k) { brAsk = { k, until: Date.now() + BR.ask }; brKey = ""; renderHud(); setTimeout(() => { if (brAsk && brAsk.k === k && Date.now() >= brAsk.until) { brAsk = null; brKey = ""; renderHud(); } }, BR.ask + 50); return; }
    brAsk = null; brKey = ""; brGo(b);
  });
  // the way: this route's sections from where the truck is to the junction, then the branch's, to its far town
  function brGo(b) {
    const P = NET_ROUTE.path || [], tr = S.dir === "S" ? P.map(x => [x[0], x[1]]) : P.slice().reverse().map(x => [x[0], -x[1]]);
    const here = RT_NET.toEdge(sd(S.pos)), ii = tr.findIndex(x => x[0] === b.path[0][0] && x[1] === b.path[0][1]);
    const ci = here ? tr.findIndex(x => x[0] === here.id) : -1;
    const tg = b.tg || (b.end ? { node: b.end } : null), gn = brGoName(b), pl = netPlaces().find(p => p.key === "t:" + gn || p.tk === "t:" + gn);
    if (ci < 0 || ii < ci || !tg || !pl) { showToast("เปลี่ยนเส้นไม่ได้ตรงนี้ · ขับเข้าทางนั้นแล้วแอปเปลี่ยนให้เอง"); return; }
    const e0 = NET.edges[here.id], dir = tr[ci][1], path = tr.slice(ci, ii + 1).concat(b.path.slice(1));
    const o = { id: here.id, d: here.x, dirs: [dir], gps: G.mode === "gps" && !!G.ll, ll: G.ll };
    goWay({ path, at: dir > 0 ? here.x : e0.L - here.x, tg }, pl, o);
    showToast("ไป" + pl.n + " ทาง " + rdName(b.ref));
  }
  $("banner").addEventListener("click", () => {
    const c = S.cur; if (!c || !c.a.steps || !c.a.steps.length) return;
    S.sheet = "alert";
    // (v4.11) a quiet banner (a level crossing) has no sentence, so no "ฟังอีกครั้ง" either
    openSheet(`<p class="sh-when">${whenText(c, S.pos)}</p><h2>${c.a.title}</h2><p class="sh-line">${c.a.line || ""}</p><ol class="steps">${c.a.steps.map(s => `<li>${s}</li>`).join("")}</ol>` + (c.a.quiet ? "" : `<button type="button" class="btn big" id="shSay">${ICON.sound}ฟังอีกครั้ง</button>`),
      root => { const b = root.querySelector("#shSay"); if (b) b.addEventListener("click", () => { unlockSound(); chime(c.a.level); speak(driveSpeech()); }); });
  });
  $("fuelChip").addEventListener("click", () => { if ($("fuelChip").dataset.lvl !== "ramp") fuelSheet(); });
  $("destSeg").addEventListener("click", e => {
    const b = e.target.closest("[data-dest]"); if (!b) return;
    setDest(+b.dataset.dest); afterDest();
  });

  // the warning panel: row 1 the sign icon, the big word and the distance; row 2 the instruction, wrapping, never scrolling (line 6 L6-04).
  // The big word takes the largest size that fits one line; on a narrow phone the icon goes first, then the distance moves under the word
  function whenHtml(w) {
    const m = /^(\S*?)\s*([\d.,]+)\s*(กม\.|ม\.)$/.exec(w || "");
    return m ? (m[1] ? `<small>${m[1]}</small>` : "") + `<b class="num">${m[2]}</b><small>${m[3]}</small>` : w ? `<b>${esc(w)}</b>` : "";
  }
  let banKey = "", banFit = "";
  function setBanner(head, when, line, id, wide) {
    // the "›" (tap for the steps) shows only while standing, so moving and standing are fitted separately (setMoving re-renders)
    const bn = $("banner"), ti = $("bTitle"), wh = $("bWhen"), ln = $("bLine"), tap = bn.classList.contains("tappable") && !document.body.classList.contains("moving");
    const key = [head, when, line, bn.clientWidth, tap].join("|");
    if (key === banKey) return;
    banKey = key;
    ti.textContent = head; ln.textContent = line; ln.hidden = !line;
    const show = () => { wh.innerHTML = whenHtml(when); wh.hidden = !when; };
    if (!bn.clientWidth) { banFit = ""; show(); return; } // hidden tab: fitted when shown
    // fitted with the widest digits ("88.8" in กม.): Chakra Petch digits differ in width (1: 13 px, 8: 21.7 px at 34 px), so a distance
    // counting down made the word jump in size and the icon blink (line 6 L6-25: 2,826 times in a scan). Once per warning and shape
    const shape = wide !== undefined ? wide : (when || "").replace(/[\d.,]+/g, "88.8").replace(/(^|\s)ม\.$/, "$1กม.");
    const fk = [id || head, head, shape, !!line, bn.clientWidth, tap].join("|");
    if (fk !== banFit) {
      banFit = fk;
      wh.innerHTML = whenHtml(shape); wh.hidden = !shape;
      const fits = () => ti.scrollWidth <= ti.clientWidth + 1;
      const tryFit = (cls, hi, lo) => {
        bn.classList.remove("noicon", "stack", "wrap"); cls.forEach(c => bn.classList.add(c));
        for (let fs = hi; fs >= lo; fs -= 2) { ti.style.fontSize = fs + "px"; if (fits()) return true; }
        return false;
      };
      // 34 px is the smallest size for the main word (≈ 15.5 arcmin at 70 cm on a 390 px phone); the icon gives way first, then the
      // distance moves under the word, then the word wraps (L6-25: no 32–28 px step any more)
      const hi = Math.max(34, Math.min(40, Math.round(bn.clientWidth * 0.11 / 2) * 2));
      if (!tryFit([], hi, 34) && !tryFit(["noicon"], hi, 34) && !tryFit(["stack"], hi, 34)) tryFit(["stack", "wrap"], 34, 34);
    }
    show();
    $("stage").style.setProperty("--ban-b", (bn.offsetTop + bn.offsetHeight) + "px");
  }
  function refitBanner() { banKey = ""; banFit = ""; renderHud(); }

  // the checklist at the check-in stop before the Pu Thon descent: opens by itself after 10 s parked there, closes when the truck rolls (L6-18)
  function checklistSheet() {
    const c = restChecklist(DRV.cont);
    S.sheet = "check";
    openSheet(`<p class="sh-when">จอดที่จุดลงเวลา กม. 214</p><h2>${c.title}</h2><p class="sh-line">${c.line}</p><ol class="steps">${c.steps.map(s => `<li>${s}</li>`).join("")}</ol>`);
  }
  // past the descent, parked within 10 km of its foot: the brake check opens by itself (line 3, round 2: the quiet banner is gone after
  // 1.5 km, and a driver who stops later could not open it)
  // (line 3 round 33, P125) r: the descent (drive.js afterRun) — its name if it has one ("เช็กเบรก หลังลงเขาช่องเขาขาด"), else "หลังลงเขา"
  function afterSheet(r) {
    const zp = r ? r.zone : ZONES.find(z => z.id === "putorn");
    S.sheet = "after";
    openSheet(`<p class="sh-when">พ้นทางลงเขาแล้ว</p><h2>เช็กเบรก${zp ? " หลังลงเขา" + (zp.short || "") : r ? " หลังลงเขา" : ""}</h2><p class="sh-line">จอดได้เมื่อไรให้เช็กเบรก</p><ol class="steps">${afterSteps().map(s => `<li>${s}</li>`).join("")}</ol>`);
  }

  // at the place to deliver to (v4.3, line 6 L6-47): the app leads to the way in; a map app can lead the last stretch off the highway
  function arriveSheet(pp) {
    S.sheet = "arrive";
    const url = pp.k !== "X" && isFinite(pp.lat) && isFinite(pp.lon) ? "https://www.google.com/maps/dir/?api=1&destination=" + pp.lat + "," + pp.lon + "&travelmode=driving" : "";
    openSheet(`<p class="sh-when">${pp.k === "X" ? "ถึงจุดที่เลือกแล้ว" : "ถึงทางเข้าแล้ว"}</p><h2>${esc(pp.s)}</h2>${pp.k === "X" ? "" : `<p class="sh-line">ช่วงนอกทางหลวง แอปไม่มีข้อมูลเตือน</p>`}
      <div class="arrive">${url ? `<a class="btn big go" href="${url}" target="_blank" rel="noopener">เปิดแผนที่นำทางต่อ</a>` : ""}<button type="button" class="btn big" id="shEnd">ถึงแล้ว จบเที่ยว</button></div>`,
      root => root.querySelector("#shEnd").addEventListener("click", () => { closeSheet(); stopDrive(false); showToast("จบเที่ยวแล้ว"); }));
  }

  // ---------- what's coming ----------
  // (v4.54 "ก.", the user 7 Nov 22:24: the trip before it starts) all = the whole way from here to the end, every row (the driving list keeps
  // its 7 and the weigh stations among them)
  function upcomingEvents(all) {
    const E = [], t = S.pos;
    RUNS.forEach(r => {
      const steep = r.tier === "steep";
      E.push({ t: r.t0, icon: r.sign < 0 ? "down" : "up", k: steep ? "danger" : "hazard", title: (r.sign < 0 ? (steep ? "ลงเขาชัน" : "ลงเขายาว") : (steep ? "ขึ้นเขาชัน" : "ขึ้นเนินยาว")) + (r.zone && r.zone.short ? " " + r.zone.short : ""), sub: "ยาว " + fmt(r.len) + " กม. ใช้ " + rangeText(rangeOf(r)) + " กม./ชม." + (plateOf(r) ? " " + gearLabel() : "") });
    });
    ALERTS.filter(a => ["hot", "udom", "tunnel"].includes(a.id) || /^(lane|hs|dz|sg|rx|clr|notruck\d|fly\d|tzone)/.test(a.id)).forEach(a => E.push({ t: a.target !== undefined ? a.target : a.at, icon: a.icon, k: a.level === "danger" ? "danger" : "hazard", title: a.title, sub: a.line }));
    STA.filter(s => s.kind === "rest" && onRoute(s)).forEach(s => E.push({ t: stT(s), icon: "rest", k: "service", title: stName(s), sub: sideText(s) }));
    // (v4.33 draft, line 6 round 29; user end of round 34 answer 1 "ก ใส่") the Department's weigh stations of the way the truck goes — a row
    // here only (no banner, no voice: user rule 1); a station whose way is not sure (its point not on the left of the way the Department's
    // word gives, or no km posts there) both ways, to be read off its sign. Added among the 7 rows, not in their place: a weigh station
    // does not push a bend, a descent, a pump or the end out of the list (in 1208 of 4741 places every 7 km of the 70 routes it did).
    // "ด่านชั่ง": one line at 360 px ("ด่านชั่งน้ำหนัก หนองบัวลำภู" took two)
    const WE = WGH.filter(w => w.d >= 0 && w.d <= L && (w.nc || w.leg === S.dir)).map(w => ({ t: td(w.d), icon: "weigh", k: "service", title: "ด่านชั่ง " + w.n, sub: w.nc ? "ยังไม่ยืนยันขา ดูป้ายหน้าด่าน" : "ฝั่งซ้าย · " + w.dir }));
    if (S.dir === "S" && RAMPS.length) E.push({ t: td(RAMPS[RAMPS.length - 1]), icon: "ramp", k: "service", title: "ทางหนีภัย " + RAMPS.length + " จุด", sub: "กม. " + RAMPS.map(r => fmt0(kmAt(td(r)))).join(" และ ") + " ฝั่งซ้าย" });
    const p = fuelPlan(t);
    p.ahead.forEach((o, i) => { const last = o === p.stops[p.stops.length - 1]; E.push({ t: o.t, icon: "fuel", k: last ? "danger" : "service", title: "เติม" + fu().word + " " + stName(o.s), sub: (last ? "ปั๊มสุดท้ายก่อนใกล้หมด " : "") + sideText(o.s) }); });
    if (p.late.length) p.late.forEach((o, i) => E.push({ t: o.t, icon: "fuel", k: "danger", title: "เติม" + fu().word + " " + stName(o.s), sub: (i === p.late.length - 1 ? "ปั๊มสุดท้ายก่อนหมด " : "") + sideText(o.s) + " · ต่ำกว่าระดับสำรองแล้ว" })); // (v4.16.1: the last two before it runs dry)
    else if (!p.stops.length && p.out !== null) E.push({ t: p.out, icon: "fuel", k: "danger", title: fu().word + "จะหมด", sub: "ไม่มีปั๊ม " + fu().name + " ก่อนถึงตรงนั้น" });
    planStops().forEach(x => E.push({ t: x.t, icon: "flag", k: "end", title: "จุดแวะ " + x.n, sub: "" })); // (v4.74)
    fuelStops().forEach(x => E.push({ t: x.t, icon: "fuel", k: "service", title: x.n, sub: x.side === "L" ? "ฝั่งซ้าย · แวะทุกครั้งที่ผ่าน" : "ฝั่งขวา ตรงข้าม · แวะทุกครั้งที่ผ่าน" })); // (v4.75)
    E.push({ t: endT(), icon: "flag", k: "end", title: "ถึง" + endName(), sub: "" });
    if (all) return E.concat(WE).filter(e => e.t >= t - 0.05 && e.t <= endT() + 0.05).sort((a, b) => a.t - b.t);
    const R = E.filter(e => e.t >= t - 0.05).sort((a, b) => a.t - b.t).slice(0, 7), last = R.length ? R[R.length - 1].t : Infinity;
    return R.concat(WE.filter(e => e.t >= t - 0.05 && e.t <= last)).sort((a, b) => a.t - b.t);
  }
  const upHtml = E => E.map(e => `<li><button type="button" class="uprow" data-t="${e.t}"><span class="sg" data-k="${e.k}">${ICON[e.icon] || ICON.info}</span><span class="updist"><b class="num">${e.t - S.pos <= 0.05 ? "ตอนนี้" : distText(e.t - S.pos)}</b><small>${kmLabel(e.t)}</small></span><span class="uptxt"><b>${nwParen(String(e.title).replace(/(กม\. ~?[\d,.]+(?:–[\d,.]+)?)/g, '<span class="nw">$1</span>'))}</b>${e.sub ? `<small>${e.sub}</small>` : ""}</span></button></li>`).join("");
  function renderUpcoming() { $("upList").innerHTML = upHtml(upcomingEvents()); }
  $("upList").addEventListener("click", e => { const b = e.target.closest(".uprow"); if (b) uiPos(Math.max(0, +b.dataset.t - 0.4)); });
  $("btnList").addEventListener("click", () => { S.sheet = "list"; openSheet(`<h2>ข้างหน้า</h2><ol class="uplist">${upHtml(upcomingEvents())}</ol>`); });
  // (v4.54 "ก.") before the trip: the whole way on one card — how far, the roads, how many dangers, pumps to stop at and low bridges, then
  // every row in order, and the way on the map. Only from the card before starting (not while moving)
  function preSheet() {
    const E = upcomingEvents(true), left = Math.max(0, endT() - S.pos), n = f => E.filter(f).length;
    const nd = n(e => e.k === "danger" && e.icon !== "fuel"), nf = n(e => e.icon === "fuel"), nl = n(e => /สะพาน|ลอด/.test(e.title || ""));
    S.sheet = "pre";
    openSheet(`<h2>ดูก่อนออก</h2><p class="presum"><b>${esc(endName())}</b> · อีก ${fmt(left, left < 10 ? 1 : 0)} กม. · ${esc(roadsAhead())}</p>`
      + `<p class="presum">อันตราย <b class="num">${nd}</b> · ปั๊มที่ควรแวะ <b class="num">${nf}</b> · สะพาน/ทางลอดต่ำ <b class="num">${nl}</b></p>`
      + `<ol class="uplist" id="preList">${upHtml(E)}</ol><div class="prebtns"><button type="button" class="btn" id="preMap">ดูเส้นทางบนแผนที่</button><button type="button" class="btn" data-close>ปิด</button></div>`,
      el => { el.querySelector("#preMap").addEventListener("click", () => { mapOpen("drive"); mapFitRoute(); mapReq(); }); });
  }
  $("btnPre").addEventListener("click", () => { if (!G.mode) preSheet(); });

  // ---------- broken down: where am I, and who can fix it ----------
  const MECHS = typeof MECH !== "undefined" ? MECH : [];
  const HOTS = typeof MECH_HOT !== "undefined" ? MECH_HOT : [];
  const MTYPE = { dealer: "ศูนย์บริการ", garage: "อู่รถใหญ่", tyre: "ร้านยาง", tow: "รถยก", car: "อู่รถเล็ก" };
  const hav2 = (a, b) => { const r = Math.PI / 180, dLa = (b[0] - a[0]) * r, dLo = (b[1] - a[1]) * r; const h = Math.sin(dLa / 2) ** 2 + Math.cos(a[0] * r) * Math.cos(b[0] * r) * Math.sin(dLo / 2) ** 2; return 2 * 6371 * Math.asin(Math.sqrt(h)); };
  const ll5 = v => v.toFixed(5);
  function hereNow() {
    const gps = G.mode === "gps" && G.lastFix && Date.now() - G.fixAt < 120000;
    const ll = gps ? G.lastFix.ll : posAt(sd(S.pos)).slice(0, 2);
    return { ll, gps, off: gps && G.off, offKm: G.offDist / 1000, km: kmAt(S.pos) };
  }
  function hereText(h) {
    const r0 = roadAt(sd(S.pos)), rd = rdLong(r0), kmT = h.km === null ? "" : ` กม. ${fmt0(h.km)}`;
    const where = h.off ? `ใกล้${rd} (ห่างถนน ~${fmt(h.offKm, 1)} กม.${kmT ? " แถว" + kmT : ""})` : `${rd}${kmT} ขาไป${endName()}`;
    return `รถบรรทุกจอดเสียที่ ${where}\nพิกัด ${ll5(h.ll[0])},${ll5(h.ll[1])}\nhttps://maps.google.com/?q=${ll5(h.ll[0])},${ll5(h.ll[1])}`;
  }
  function copyText(txt) {
    const done = () => showToast("คัดลอกตำแหน่งแล้ว ส่งต่อในไลน์ได้เลย");
    if (navigator.clipboard && navigator.clipboard.writeText) navigator.clipboard.writeText(txt).then(done, () => fallbackCopy(txt, done));
    else fallbackCopy(txt, done);
  }
  function fallbackCopy(txt, done) {
    const ta = document.createElement("textarea"); ta.value = txt; ta.setAttribute("readonly", ""); ta.style.position = "fixed"; ta.style.opacity = "0";
    document.body.appendChild(ta); ta.select();
    let ok = false; try { ok = document.execCommand("copy"); } catch (e) { ok = false; }
    ta.remove(); ok ? done() : showToast("คัดลอกไม่ได้ กดค้างที่พิกัดเพื่อคัดลอกเอง");
  }
  function mechNear(h) {
    return MECHS.map(m => {
      const km = hav2(h.ll, [m.lat, m.lon]), pr = project(m.lat, m.lon), t = td(pr.d);
      return { m, km, t, offRoad: pr.dist / 1000, ahead: t >= S.pos - 0.2 };
    }).filter(o => o.km <= 50).sort((a, b) => a.km - b.km);
  }
  function mechRow(o) {
    const m = o.m, tel = m.phone ? String(m.phone).split(/[,/]/)[0].replace(/[^0-9+]/g, "") : "";
    let amp = (String(m.addr || "").match(/อ\.\s?\S+/) || [""])[0];
    if (amp === "อ.เมือง") amp += (String(m.addr).match(/จ\.\s?(\S+)/) || ["", ""])[1];
    const kmo = kmAt(o.t), rdo = roadAt(sd(o.t));
    const pos = o.offRoad < 1.5 ? `ติดถนน ${rdo}${kmo === null ? "" : " กม. " + fmt0(kmo)} ${o.ahead ? "ข้างหน้า" : "ผ่านมาแล้ว"}` : `นอกถนน ${rdo}${amp ? " " + amp : ""}`;
    const tag = m.type === "dealer" && m.brand ? "ศูนย์ " + m.brand : MTYPE[m.type] || "อู่";
    return `<li class="mech"><span class="mt"><b><span class="mtype ${m.type}">${esc(tag)}</span>${esc(m.name)}</b>
      <small>ห่าง ~${fmt(o.km, o.km < 10 ? 1 : 0)} กม. · ${pos}</small>${m.hours || m.note ? `<small>${esc([m.hours, m.note].filter(Boolean).join(" · "))}</small>` : ""}</span>
      <span class="ma">${tel ? `<a class="call" href="tel:${tel}" aria-label="โทร ${esc(m.name)}">${ICON.phone}โทร</a>` : ""}<a href="https://www.google.com/maps/dir/?api=1&destination=${m.lat},${m.lon}" target="_blank" rel="noopener" aria-label="นำทางไป ${esc(m.name)}">${ICON.nav}</a></span></li>`;
  }
  function hotHtml() {
    const v = curVeh(), b = ((v && v.brand) || S.brand || "").toLowerCase();
    const h = HOTS.find(x => b && b.indexOf(x.brand.toLowerCase()) >= 0);
    return h ? `<a class="hotline" href="tel:${h.phone.replace(/[^0-9]/g, "")}">${ICON.phone}<span>สายด่วน ${esc(h.brand)} <b>${esc(h.phone)}</b> ${esc(h.note || "")}</span></a>` : "";
  }
  function helpSheet() {
    S.sheet = "help";
    const h = hereNow(), list = mechNear(h), big = list.filter(o => o.m.type !== "car"), small = list.filter(o => o.m.type === "car");
    const map = `https://maps.google.com/?q=${ll5(h.ll[0])},${ll5(h.ll[1])}`;
    openSheet(`<h2>รถเสีย</h2>
      <p class="safebar">${ICON.warn}<span>ไฟฉุกเฉิน วางกรวยหรือกิ่งไม้ไว้หลังรถ 50 เมตรขึ้นไป</span></p>
      <div class="loc-card"><span class="loc-km">${h.off ? "นอกเส้นทาง" : rdName(roadAt(sd(S.pos)), true) + (h.km === null ? "" : " กม. " + fmt0(h.km))}</span>
        <span>${h.off ? "ห่างถนน ~" + fmt(h.offKm, 1) + " กม." : "ขาไป" + endName()}</span>
        <span class="note">พิกัด ${ll5(h.ll[0])}, ${ll5(h.ll[1])} ${h.gps ? "(จาก GPS)" : "(จากตำแหน่งบนแผนที่ ยังไม่ได้เปิด GPS)"}</span>
        <div class="loc-actions"><button class="btn" type="button" id="hShare">${ICON.share}ส่งตำแหน่ง</button><button class="btn" type="button" id="hCopy">${ICON.copy}คัดลอก</button></div>
        <a class="note" href="${map}" target="_blank" rel="noopener" style="color:#fff">เปิดในแผนที่</a></div>
      <div class="sos"><a href="tel:1193"><b>1193</b>ตำรวจทางหลวง</a><a href="tel:1669"><b>1669</b>เจ็บป่วยฉุกเฉิน</a></div>
      ${hotHtml()}
      <h3>ช่างในรัศมี 50 กม.</h3>
      ${big.length ? `<ul class="mechlist">${big.map(mechRow).join("")}</ul>` : `<p class="note">ไม่พบศูนย์หรืออู่รถใหญ่ในรัศมี 50 กม. ลองโทร 1193 ให้ช่วยประสาน</p>`}
      ${small.length ? `<h3>อู่รถเล็ก อาจรับรถใหญ่ไม่ได้</h3><ul class="mechlist">${small.map(mechRow).join("")}</ul>` : ""}
      <p class="note">ข้อมูลจาก OpenStreetMap และเว็บไซต์ผู้ให้บริการ อาจไม่ครบหรือเปลี่ยนแปลง โทรถามก่อนเดินทาง</p>`,
    root => {
      const txt = hereText(h);
      root.querySelector("#hCopy").addEventListener("click", () => copyText(txt));
      root.querySelector("#hShare").addEventListener("click", () => {
        if (navigator.share) navigator.share({ title: "ตำแหน่งรถเสีย", text: txt }).catch(() => { /* cancelled */ });
        else copyText(txt);
      });
    });
  }
  $("btnHelp").addEventListener("click", helpSheet);

  // ---------- stations ----------
  function badges(s) {
    const b = [];
    if (s.kind === "rest") b.push("จุดพักรถ");
    if (s.diesel) b.push("ดีเซล"); if (s.ngv) b.push("NGV"); if (s.lpg) b.push("LPG");
    if (s.shower) b.push("อาบน้ำ"); if (s.sleep) b.push("จอดนอน"); if (s.h24) b.push("24 ชม.");
    return b.map(x => `<span class="bdg${/NGV|LPG/.test(x) ? " gas" : /อาบน้ำ|จอดนอน|จุดพัก/.test(x) ? " ok" : ""}">${x}</span>`).join("");
  }
  function renderStations() {
    const f = S.stFilter, p = fuelPlan(S.pos);
    document.querySelectorAll("[data-stf]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.stf === f)));
    const list = STA.map(s => ({ s, t: stT(s) })).filter(o => f === "all" || (f === "gas" ? (o.s.ngv || o.s.lpg) : (o.s.kind === "rest" || o.s.shower || o.s.sleep))).sort((a, b) => a.t - b.t);
    $("stCount").textContent = STA.length + " จุด";
    $("stList").innerHTML = list.map(o => {
      const pick = p.stops.some(x => x.s === o.s), src = (o.s.src || []).slice(0, 2).map((x, i) => /(^|\.)doh\.go\.th\//.test((x.u || "").replace(/^https?:\/\//, "")) || !x.u ? `<span>${x.n || "ที่มา " + (i + 1)}</span>` : `<a href="${x.u}" target="_blank" rel="noopener">${x.n || "ที่มา " + (i + 1)}</a>`).join(" · "); // (v4.14, line 4 round 10: the Department's website policy 4.2 — no links into its inner pages, the name only)
      return `<button type="button" class="strow${pick ? " pick" : ""}" data-t="${o.t}"><span class="km num">${kmAt(o.t) === null ? "–" : fmt(kmAt(o.t), 0)}<small>${onRoute(o.s) ? "" : "นอกเส้น"}</small></span><span class="main">${pick ? `<span class="warnline">${p.stops[p.stops.length - 1].s === o.s ? "ปั๊มสุดท้ายก่อนน้ำมันใกล้หมด" : "เติมได้ที่นี่"}</span>` : ""}<b>${nwParen(stName(o.s))}</b><span class="side ${stSide(o.s) || ""}">${sideText(o.s)}</span><span class="bdgs">${badges(o.s)}</span>${o.s.note ? `<small class="note">${o.s.note}</small>` : ""}${src ? `<small class="note">${src}</small>` : ""}</span></button>`;
    }).join("") || `<p class="note">ไม่มีจุดที่ตรงกับตัวกรองนี้</p>`;
  }
  document.querySelectorAll("[data-stf]").forEach(b => b.addEventListener("click", () => { S.stFilter = b.dataset.stf; renderStations(); }));
  $("stList").addEventListener("click", e => { if (e.target.closest("a")) return; const b = e.target.closest(".strow"); if (b) uiPos(Math.max(0, Math.min(L, +b.dataset.t - 0.3))); });

  // ---------- accident news ----------
  const srcLinks = list => (list || []).map(x => `<a href="${x.u}" target="_blank" rel="noopener">${x.n}</a>`).join(" · ");
  // km in the news list: older news used the old km count (from Kabin Buri), and some only name the place,
  // so approximate positions show today's km worked out from the position on the road, not the number printed in the news
  const incKm = i => { const k = hasD(i) ? kmOfD(i.d) : null; return i.kmApprox && k !== null ? "กม. ~" + fmt0(k) + " (ประมาณ)" : i.km ? "กม. " + i.km : k !== null ? "กม. ~" + fmt0(k) : ""; };
  function renderInc() {
    const f = S.incFilter;
    document.querySelectorAll("[data-incf]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.incf === f)));
    const list = f === "truck" ? INC.filter(isTruck) : f === "near" ? incNear(S.pos, 1.5) : INC;
    const dead = INC.reduce((s, i) => s + (i.deaths || 0), 0), years = INC.map(i => +i.iso.slice(0, 4));
    $("incCount").textContent = INC.length + " เหตุ";
    $("incStats").textContent = INC.length ? `ข่าวปี ${Math.min(...years) + 543}–${Math.max(...years) + 543} · เสียชีวิตรวม ${fmt0(dead)} ราย${ZONES.some(z => z.id === "putorn") ? " · ส่วนใหญ่อยู่ช่วงลงเขาศาลปู่โทน" : ""}` : "";
    const lim = S.incAll ? list.length : 10;
    $("incList").innerHTML = list.slice(0, lim).map(i => `<div class="incident"><small class="note">${[i.date, incKm(i)].filter(Boolean).join(" · ")}</small><b>${i.title}</b><span class="toll">${[i.deaths ? "เสียชีวิต " + i.deaths : "", i.injuries ? "บาดเจ็บ " + i.injuries : ""].filter(Boolean).join(" · ")}</span><small class="note">${srcLinks(i.src)}</small></div>`).join("") || `<p class="note">ไม่มีข่าวในช่วงนี้</p>`;
    $("incMore").hidden = list.length <= lim; $("incMore").textContent = "แสดงอีก " + (list.length - lim) + " เหตุ";
  }
  document.querySelectorAll("[data-incf]").forEach(b => b.addEventListener("click", () => { S.incFilter = b.dataset.incf; S.incAll = false; renderInc(); }));
  $("incMore").addEventListener("click", () => { S.incAll = true; renderInc(); });

  // ---------- my truck ----------
  const tankTag = x => x.tank_l ? " · ถัง " + fmt0(x.tank_l) + " ล." : x.gas_kg ? " · ถัง " + fmt0(x.gas_kg) + " กก." : "";
  function renderCar() {
    renderVt();
    const brands = [...new Set(DB.map(v => v.brand))], v = curVeh();
    const brand = v ? v.brand : brands.includes(S.brand) ? S.brand : "custom";
    $("vBrand").innerHTML = brands.map(b => `<option value="${b}">${b}</option>`).join("") + `<option value="custom">ยี่ห้ออื่น / ไม่มีในรายการ</option>`;
    $("vBrand").value = brand;
    if (brand !== "custom") {
      // a family that is one choice (same tank in every sub-model, v2.8) is a plain line; the others list their sub-models with the tank
      const fams = [...new Set(DB.filter(x => x.brand === brand).map(x => x.family))];
      $("vModel").innerHTML = fams.map(fm => { const ms = DB.filter(x => x.brand === brand && x.family === fm);
        return ms.length === 1 ? `<option value="${ms[0].id}">${esc(fm)}</option>` : `<optgroup label="${esc(fm)}">${ms.map(x => `<option value="${x.id}">${esc(x.model)}${tankTag(x)}</option>`).join("")}</optgroup>`; }).join("") + `<option value="custom">ไม่รู้รุ่น</option>`;
      $("vModel").value = v ? v.id : "custom";
    }
    $("modelField").hidden = brand === "custom"; $("clsField").hidden = !!v; $("vCls").value = vCls();
    document.querySelectorAll("[data-fuel]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.fuel === S.fuel)));
    document.querySelectorAll("[data-cargo]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.cargo === S.cargo)));
    document.querySelectorAll("[data-trailer]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.trailer === S.trailer)));
    $("trailerRow").hidden = vCls() !== "10w";
    // (v4.24) the truck's height for low bridges: the field shows the app's figure for the class when none is set
    // (line 6 round 20, L6-176) a dry load on a 10 ล้อ or a tractor: what it is in, one tap each (line 2 round 5 L2-35: ตู้ทึบ/คอก ·
    // ตู้คอนเทนเนอร์ · ตู้สูง HC, the figure under each for this class); a liquid load is a tank (no row). A figure typed in wins (no tab
    // pressed then). The note says the figure in use in one or two lines (v4.24 draft: four lines of small grey text at 360 px, and an
    // empty field whose grey "3.5" read as nothing set)
    const jr = $("vhJobRow"), jT = VH_JOB[vCls()]; jr.hidden = !(S.cargo === "dry" && jT);
    if (!jr.hidden) jr.querySelectorAll("[data-vhjob]").forEach(b => { const k = b.dataset.vhjob; b.querySelector("small").textContent = fmtH(k ? jT[k] : VH_DEF[vCls()].dry) + " ม.";
      b.setAttribute("aria-pressed", String(!vehHSet() && vhJob() === k)); });
    $("vhIn").placeholder = "ใส่เอง (เมตร)"; if (document.activeElement !== $("vhIn")) $("vhIn").value = vehHSet() ? String(vehHSet()) : "";
    // (the figure in bold; the phrases kept whole: at 360-390 px "จุด | สูงสุด" and "ดี | กว่า" broke)
    $("vhNote").innerHTML = "ใช้ <b>" + fmtH(vehH()) + " ม.</b> " + (vehHSet() ? 'ที่ใส่เอง · <span class="nw">ลบตัวเลขออก</span> <span class="nw">= ใช้ค่าประมาณ</span>'
      : "ค่าประมาณ" + (S.cargo === "dry" ? "" : "รถถังน้ำมัน") + ' · <span class="nw">วัดจากพื้นถึงจุดสูงสุด</span> <span class="nw">แล้วใส่เองดีกว่า</span>');
    const own = CFG.tank[tankKey()], mt = modelTank(), u = fu().unit;
    $("tankU").textContent = u; $("tankIn").placeholder = String(mt);
    if (document.activeElement !== $("tankIn")) $("tankIn").value = own ? String(own) : "";
    const known = v && (S.fuel === "diesel" ? v.tank_l : S.fuel === "ngv" ? v.gas_kg : null);
    $("tankReset").hidden = !own;
    $("tankNote").innerHTML = own ? `ใช้ขนาดที่ใส่เอง · ตามสเปกรุ่นนี้ ${fmt0(mt)} ${u}` :
      (known ? `ตามสเปกรุ่นนี้ ${fmt0(mt)} ${u}${v.tank_src && v.tank_src.length ? ` · <a href="${v.tank_src[0]}" target="_blank" rel="noopener">ที่มา</a>` : ""}` : `ยังไม่มีข้อมูลถังของรุ่นนี้ ใช้ค่าทั่วไปของรถ${CLS[vCls()].name} ${fmt0(mt)} ${u}`) + " · ถ้าเพิ่มถังเอง ใส่ขนาดใหม่ได้";
    $("barsN").textContent = gaugeBars();
    const cap = tankSize();
    // (line 6 round 14, L6-135) what the fills taught on a line of its own (it ran on in the same small note: 4-5 lines) and "ลบที่เรียนไว้"
    // a button below it, as wide as its second text: the 41 × 40 px link jumped to the next line on the first tap (390 px)
    $("rangeCard").innerHTML = `<span class="rc-top">เต็มถัง ${fmt0(cap)} ${u} ${fu().name !== "ดีเซล" ? fu().name + " " : ""}วิ่งได้ประมาณ</span>
      <div class="rc-grid"><div><span>รถเปล่า</span><b class="num">${fmt0(r10(cap * rateFor("empty") / fk()))}</b><small>กม.</small></div><div><span>บรรทุก${vCls() === "tractor" ? "เต็ม" : ""}</span><b class="num">${fmt0(r10(cap * rateFor("full") / fk()))}</b><small>กม.</small></div></div>
      <small class="note">คิดจาก ~${fmt(rateFor("empty") / fk())} และ ~${fmt(rateFor("full") / fk())} กม./${fu().u} ทางเรียบ ขึ้นเขากินเพิ่ม</small>
      ${FK.n ? `<small class="note">จากการเติมจริง ${FK.n} ครั้ง · รถคันนี้ใช้${fk() >= 1 ? "มากกว่า" : "น้อยกว่า"}ที่คิด ${fmt0(Math.abs(fk() - 1) * 100)}%${FK.n < 3 ? " · เผื่อ " + fmt0((fkMargin() - 1) * 100) + "% จนครบ 3 ครั้ง" : ""}</small>
      <button type="button" class="btn fkdel" id="fkReset">ลบที่เรียนไว้</button>` : `<small class="note">กดเติมเต็มถังแล้วพร้อมใส่${fu().unit}ที่เติม แอปจะเรียนรู้รถคันนี้</small>`}`;
    // (L8-03) "ลบ": back to the app's numbers; what was driven since the last full fill still counts for the next one. Two taps, as the
    // lights' log (L6-111): the fills of weeks are not lost to one touch
    const fr = $("fkReset"); let armed = 0;
    // (line 6 round 15, L6-138) back to "ลบที่เรียนไว้" after the 5 s, as the lights' log: a tap after that only asks again, and the button
    // still said "แตะอีกครั้งเพื่อลบ" (it took a third tap)
    if (fr) fr.addEventListener("click", () => { if (Date.now() - armed >= 5000) { armed = Date.now(); fr.textContent = "แตะอีกครั้งเพื่อลบ";
        setTimeout(() => { if (fr.isConnected && Date.now() - armed >= 5000) fr.textContent = "ลบที่เรียนไว้"; }, 5100); return; }
      const keep = fracNow(), was = oldUse(); Object.assign(FK, { k: 1, W: 0, n: 0, hist: [], rej: 0 }); saveFK(); if (was !== oldUse()) buildFuelUse(); setLevelNow(keep); afterFuelChange(); });
    $("vMaxIn").value = vMax();
    ["steepFull", "steepEmpty", "midFull", "midEmpty"].forEach(k => { $("t_" + k).value = rangeText(CFG.tiers[k]); });
    $("rateFull").placeholder = fmt(rateFor("full")); $("rateEmpty").placeholder = fmt(rateFor("empty"));
    $("rateFull").value = CFG.rate[S.fuel + ":full"] || ""; $("rateEmpty").value = CFG.rate[S.fuel + ":empty"] || "";
    document.querySelectorAll(".rateU").forEach(n => { n.textContent = "กม./" + fu().u; });
  }
  function onVehicleChange() {
    if (curVeh()) S.brand = curVeh().brand;
    store.set("vid", S.vid); store.set("cls", S.cls); store.set("fuelType", S.fuel); store.set("brand", S.brand || "");
    const keep = fracNow(); fkSel(); // (L8-21) this truck's own record of fills
    buildRuns(); buildFuelUse(); setLevelNow(keep); ALERTS = buildAlerts(); buildPOIs(); // (v4.17: the fuel follows the plan, the runs first)
    buildTime(); renderCar(); renderTrip(); renderHud(); renderUpcoming(); renderStations(); drawView();
  }
  $("vBrand").addEventListener("change", e => { const b = e.target.value; if (b === "custom") { S.vid = "custom"; S.brand = ""; } else { const f = DB.find(v => v.brand === b && v.tank_l) || DB.find(v => v.brand === b); S.vid = f.id; S.fuel = f.fuel || "diesel"; } onVehicleChange(); });
  $("vModel").addEventListener("change", e => { S.vid = e.target.value; const v = curVeh(); if (v && v.fuel) S.fuel = v.fuel; onVehicleChange(); });
  $("vCls").addEventListener("change", e => { S.cls = e.target.value; onVehicleChange(); });
  document.querySelectorAll("[data-fuel]").forEach(b => b.addEventListener("click", () => { S.fuel = b.dataset.fuel; onVehicleChange(); }));
  document.querySelectorAll("[data-cargo]").forEach(b => b.addEventListener("click", () => { S.cargo = b.dataset.cargo; store.set("cargo", S.cargo); onVehicleChange(); }));
  document.querySelectorAll("[data-vhjob]").forEach(b => b.addEventListener("click", () => { S.vhJob = b.dataset.vhjob; store.set("vhJob", S.vhJob); S.vh = ""; store.set("vh", ""); onVehicleChange(); }));
  $("vhIn").addEventListener("change", () => { const v = parseFloat($("vhIn").value); S.vh = v >= 1.5 && v <= 6 ? String(Math.round(v * 100) / 100) : ""; store.set("vh", S.vh); onVehicleChange(); });
  document.querySelectorAll("[data-trailer]").forEach(b => b.addEventListener("click", () => { S.trailer = b.dataset.trailer; store.set("trailer", S.trailer); onVehicleChange(); }));
  $("tankIn").addEventListener("change", () => {
    const x = parseFloat($("tankIn").value);
    if (isFinite(x) && x >= 20 && x <= 3000) CFG.tank[tankKey()] = x; else if (!$("tankIn").value) delete CFG.tank[tankKey()]; else { showToast("ใส่ขนาดถังระหว่าง 20 ถึง 3,000"); return; }
    saveCfg(); onVehicleChange();
  });
  $("tankReset").addEventListener("click", () => { delete CFG.tank[tankKey()]; saveCfg(); $("tankIn").value = ""; onVehicleChange(); });
  document.querySelectorAll("#tripIdle [data-load], #carLoad [data-load]").forEach(b => b.addEventListener("click", () => setLoad(b.dataset.load)));
  // (v4.74, user 29 Nov 2026 13:44) the vehicle: รถบรรทุก · รถยนต์ · จักรยานยนต์ (the trip card and รถของฉัน); a truck's load: รถหนัก · รถเปล่า
  function setVt(v) { if (!VT_NAME[v] || v === S.vt) { renderVt(); return; } S.vt = v; store.set("vt", v); onVehicleChange(); }
  function renderVt() {
    document.querySelectorAll("[data-vt]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.vt === S.vt)));
    $("loadRow").hidden = !vtTruck(); $("carLoad").hidden = !vtTruck();
    document.body.classList.toggle("vt-car", S.vt === "car"); document.body.classList.toggle("vt-moto", S.vt === "moto");
    $("vtNote").textContent = vtTruck() ? (full() ? "รถหนัก: แวะด่านชั่งน้ำหนักทุกด่านบนทาง" : "รถเปล่า: ด่านชั่งน้ำหนักบอกบนจอ") + " · เตือนทางชัน สะพานเตี้ย ห้ามรถบรรทุก"
      : VT_NAME[S.vt] + ": เตือนเกิน " + vMax() + " กม./ชม." + (S.vt === "car" ? " ในเขตเมือง 80" : "") + " · ไม่มีเตือนของรถบรรทุก";
  }
  document.querySelectorAll("[data-vt]").forEach(b => b.addEventListener("click", () => setVt(b.dataset.vt)));
  $("barsMinus").addEventListener("click", () => { CFG.bars = Math.max(2, gaugeBars() - 1); saveCfg(); afterFuelChange(); });
  $("barsPlus").addEventListener("click", () => { CFG.bars = Math.min(16, gaugeBars() + 1); saveCfg(); afterFuelChange(); });
  function readAdvanced() {
    const err = $("cfgErr"); err.hidden = true;
    const pr = id => { const m = $(id).value.match(/(\d+(?:\.\d+)?)\s*[-–]\s*(\d+(?:\.\d+)?)/); if (!m) return null; const a = +m[1], b = +m[2]; return a > 0 && b > a && b <= 90 ? [a, b] : null; };
    const tiers = {}; for (const k of ["steepFull", "steepEmpty", "midFull", "midEmpty"]) { tiers[k] = pr("t_" + k); if (!tiers[k]) { err.hidden = false; err.textContent = "ใส่ช่วงความเร็วแบบ 5-10"; return; } }
    const vm = parseFloat($("vMaxIn").value);
    if (!(vm >= 30 && vm <= 120)) { err.hidden = false; err.textContent = "ความเร็วสูงสุดต้องอยู่ระหว่าง 30–120"; return; }
    CFG.tiers = tiers; CFG.vMax = vm;
    [["rateFull", "full"], ["rateEmpty", "empty"]].forEach(([id, k]) => { const x = parseFloat($(id).value); if (isFinite(x) && x > 0.3 && x < 15) CFG.rate[S.fuel + ":" + k] = x; else delete CFG.rate[S.fuel + ":" + k]; });
    saveCfg(); onVehicleChange();
  }
  ["vMaxIn", "t_steepFull", "t_steepEmpty", "t_midFull", "t_midEmpty", "rateFull", "rateEmpty"].forEach(id => $(id).addEventListener("change", readAdvanced));
  $("cfgReset").addEventListener("click", () => { CFG.tiers = Object.assign({}, SUP.tiers); CFG.vMax = null; CFG.rate = {}; CFG.bars = null; saveCfg(); onVehicleChange(); });

  // ---------- day and night ----------
  S.themePref = store.get("theme", "auto");
  function resolvedTheme() { if (S.themePref === "light" || S.themePref === "dark") return S.themePref; const h = new Date().getHours(); return h >= 6 && h < 18 ? "light" : "dark"; }
  function applyTheme() {
    const th = resolvedTheme(), root = document.documentElement;
    if (root.dataset.theme !== th) {
      root.dataset.theme = th;
      const m = document.querySelector('meta[name="theme-color"]'); if (m) m.content = th === "light" ? "#eef0f2" : "#101418";
      setPalette(); drawView();
    }
    document.querySelectorAll("[data-themepref]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.themepref === S.themePref)));
  }
  document.querySelectorAll("[data-themepref]").forEach(b => b.addEventListener("click", () => { S.themePref = b.dataset.themepref; store.set("theme", S.themePref); applyTheme(); }));
  setInterval(applyTheme, 60000);

  // ---------- (v4.54 "ง.", the user 7 Nov 22:24) the battery: low (20 % or under) and not charging -> the road view drawn slower (4 a second
  // in place of 20, at 1x pixels: view.js V.save), a note on the screen once at 20 % and once at 10 % (no voice: the user's rule 1); "เปิด"
  // always, "ปิด" never. The phone's heat: not readable from a web page (nor from the APK's WebView without a bridge of its own) — not shown
  S.savePref = store.get("save", "auto"); const BAT = { level: null, charging: null, told: 0 };
  function applySave() {
    const low = BAT.level !== null && BAT.charging === false && BAT.level <= 0.2, on = S.savePref === "on" || (S.savePref === "auto" && low);
    if (!!V.save !== on) { V.save = on; try { sizeView(); } catch (e) {} }
    document.querySelectorAll("[data-savepref]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.savepref === S.savePref)));
    const n = $("saveNow"); if (n) n.textContent = (BAT.level === null ? "เครื่องนี้ไม่บอกระดับแบต" : "แบตตอนนี้ " + Math.round(BAT.level * 100) + "%" + (BAT.charging ? " กำลังชาร์จ" : "")) + (on ? " · ประหยัดอยู่" : "");
    if (low && BAT.level <= (BAT.told ? 0.1 : 0.2) && BAT.told < (BAT.level <= 0.1 ? 2 : 1)) { BAT.told = BAT.level <= 0.1 ? 2 : 1;
      showToast("แบตเหลือ " + Math.round(BAT.level * 100) + "% · เสียบสายชาร์จ" + (on ? " · ภาพถนนวาดช้าลงเพื่อประหยัดแบต" : "")); }
  }
  document.querySelectorAll("[data-savepref]").forEach(b => b.addEventListener("click", () => { S.savePref = b.dataset.savepref; store.set("save", S.savePref); applySave(); }));
  try { if (navigator.getBattery) navigator.getBattery().then(b => { const up = () => { BAT.level = b.level; BAT.charging = b.charging; applySave(); };
    b.addEventListener("levelchange", up); b.addEventListener("chargingchange", up); up(); }).catch(() => applySave()); else applySave(); } catch (e) { applySave(); }

  // ---------- first run: one question at a time with big buttons, about 6–7 taps, no scrolling (line 6 L6-08, user, round 1) ----------
  // Nothing is set silently: skipping keeps the defaults, and the trip card says which truck the plan is for
  const WZ = { step: null, hist: [], brand: null, fam: null };
  const wizList = (items, one) => `<div class="wiz-list${one ? " one" : ""}">${items.map(([k, label, sub]) => `<button type="button" class="wiz-btn" data-k="${esc(k)}"><b>${esc(label)}</b>${sub ? `<small>${esc(sub)}</small>` : ""}</button>`).join("")}</div>`;
  const famsOf = b => [...new Set(DB.filter(v => v.brand === b).map(v => v.family))];
  // no model known: the brand is kept for the hotline (L6-30), and the fuel is asked, so a gas truck does not get a diesel pump plan
  function wizVeh(v, cls, brand) {
    if (v) { S.vid = v.id; if (v.fuel) S.fuel = v.fuel; } else { S.vid = "custom"; S.cls = cls; S.brand = brand || ""; }
    onVehicleChange();
  }
  // a 10-wheeler is asked about a drawbar trailer: towing lowers the legal ceiling (65, 55 off a 2+2 divided road, 45 in a town zone; line 4) and the plan (L6-24)
  const wizAfterVeh = () => wizShow(vCls() === "10w" ? "trailer" : "cargo");
  function wizShow(step, back) {
    if (!back && WZ.step && WZ.step !== step) WZ.hist.push(WZ.step);
    WZ.step = step;
    let q = "", body = "", pick = () => {};
    // (v4.74, user 29 Nov 2026 13:44) the first run: which vehicle, and a truck's load — no model, no fuel
    if (step === "vt") {
      q = "ขับรถอะไร";
      body = wizList([["truck", "รถบรรทุก"], ["car", "รถยนต์"], ["moto", "จักรยานยนต์"]], true);
      pick = k => { setVt(k); wizShow(k === "truck" ? "load" : "done"); };
    } else if (step === "load") {
      q = "ตอนนี้รถหนักหรือรถเปล่า";
      body = wizList([["full", "รถหนัก", "บรรทุกของ แวะด่านชั่งทุกด่าน"], ["empty", "รถเปล่า"]], true);
      pick = k => { setLoad(k); renderVt(); wizShow("done"); };
    } else if (step === "brand") {
      q = "รถของคุณยี่ห้ออะไร";
      body = wizList([...new Set(DB.map(v => v.brand))].map(b => [b, b]).concat([["?", "ยี่ห้ออื่น / ไม่รู้"]]));
      pick = k => { if (k === "?") { WZ.brand = null; return wizShow("type"); } WZ.brand = k; const f = famsOf(k); if (f.length === 1) { WZ.fam = f[0]; wizShow("model"); } else wizShow("family"); };
    } else if (step === "family") {
      q = WZ.brand + " รุ่นไหน";
      // one choice per family when every sub-model has the same tank (user, 17 Oct): its tank shows under the name
      body = wizList(famsOf(WZ.brand).map(f => { const ms = DB.filter(v => v.brand === WZ.brand && v.family === f); return [f, f, ms.length === 1 ? tankTag(ms[0]).replace(/^ · /, "") : ""]; }).concat([["?", "ไม่รู้รุ่น"]]));
      pick = k => { if (k === "?") return wizShow("type"); WZ.fam = k; const ms = DB.filter(v => v.brand === WZ.brand && v.family === k); if (ms.length === 1) { wizVeh(ms[0]); wizAfterVeh(); } else wizShow("model"); };
    } else if (step === "model") {
      const ms = DB.filter(v => v.brand === WZ.brand && v.family === WZ.fam);
      q = WZ.fam + " แบบไหน";
      body = wizList(ms.map(v => [v.id, v.model, tankTag(v).replace(/^ · /, "")]).concat([["?", "ไม่แน่ใจ"]]), true);
      // not sure which one: no model, so no gear number that might be wrong ("เกียร์ต่ำ"); the fuel is asked only if the family has more than one
      pick = k => {
        if (k !== "?") { wizVeh(DB.find(v => v.id === k)); return wizAfterVeh(); }
        const fs = [...new Set(ms.map(v => v.fuel || "diesel"))];
        if (fs.length === 1) S.fuel = fs[0];
        wizVeh(null, ms[0].cls, WZ.brand); fs.length === 1 ? wizAfterVeh() : wizShow("fueltype");
      };
    } else if (step === "type") {
      q = "รถของคุณเป็นรถแบบไหน";
      body = wizList(Object.keys(CLS).map(k => [k, CLS[k].name]));
      pick = k => { wizVeh(null, k, WZ.brand); wizShow("fueltype"); };
    } else if (step === "fueltype") {
      q = "ใช้เชื้อเพลิงอะไร";
      body = wizList(Object.keys(FUELS).map(k => [k, FUELS[k].name]), true);
      pick = k => { S.fuel = k; onVehicleChange(); wizAfterVeh(); };
    } else if (step === "trailer") {
      q = "ลากหางพ่วงไหม";
      body = wizList([["0", "ไม่ลากหาง"], ["1", "ลากหางพ่วง"]], true);
      pick = k => { S.trailer = k; store.set("trailer", k); onVehicleChange(); wizShow("cargo"); };
    } else if (step === "cargo") {
      // "what is the truck carrying now"; the two empty choices say the whole thing in the big line (L6-30)
      q = "ตอนนี้บรรทุกอะไร";
      body = wizList([["dry:full", "บรรทุกของแห้ง"], ["liquid:full", "บรรทุกน้ำมัน / ของเหลว"], ["dry:empty", "รถเปล่า · ของแห้ง"], ["liquid:empty", "รถเปล่า · รถน้ำมัน"]], true);
      pick = k => { const [c, l] = k.split(":"); S.cargo = c; store.set("cargo", c); onVehicleChange(); setLoad(l); wizShow("fuel"); };
    } else if (step === "fuel") {
      q = fu().word + "เหลือกี่ขีด";
      body = `<div class="gaugewrap wiz-gauge">${gaugeHtml(true)}</div><p class="note">แตะขีดที่เกจในรถชี้อยู่</p>` + wizList([["full", "เต็มถัง"]]);
      pick = k => { if (k === "full") { setLevelNow(1); afterFuelChange(); } wizShow("done"); };
    } else {
      q = "พร้อมแล้ว";
      body = `<div class="card wiz-sum"><b>${esc(vehName())}</b>${vtTruck() ? `<span>${loadWord()}</span>` : ""}</div>
        <p class="note">แก้ได้ทุกเมื่อที่แท็บ รถของฉัน</p><button type="button" class="btn big wide wiz-go" data-k="go">ไปหน้าขับ</button>`;
      pick = () => wizClose();
    }
    $("wizQ").textContent = q; $("wizBody").innerHTML = body;
    $("wizBack").style.visibility = WZ.hist.length ? "visible" : "hidden";
    $("wizBody").querySelectorAll("[data-k]").forEach(b => b.addEventListener("click", () => pick(b.dataset.k)));
    $("wizBody").querySelectorAll("[data-bar]").forEach(b => b.addEventListener("click", () => { setLevelNow(+b.dataset.bar / gaugeBars()); afterFuelChange(); wizShow("done"); }));
  }
  function wizOpen() { WZ.step = null; WZ.hist = []; $("wiz").hidden = false; document.body.classList.add("wiz-open"); wizShow("vt"); }
  function wizClose() { $("wiz").hidden = true; document.body.classList.remove("wiz-open"); store.set("onboarded", "1"); showTab("drive"); refitBanner(); }
  $("wizBack").addEventListener("click", () => { if (WZ.hist.length) wizShow(WZ.hist.pop(), true); });
  $("wizSkip").addEventListener("click", wizClose);

  // ---------- tabs ----------
  function showTab(name) {
    S.tab = name === "car" ? "car" : "drive"; store.set("tab", S.tab);
    $("tab-drive").hidden = S.tab !== "drive"; $("tab-car").hidden = S.tab !== "car";
    $("tb-drive").setAttribute("aria-current", S.tab === "drive" ? "page" : "false"); $("tb-car").setAttribute("aria-current", S.tab === "car" ? "page" : "false");
    window.scrollTo(0, 0);
    if (S.tab === "drive") { sizeView(); wake(); try { refitBanner(); } catch (e) { /* first render comes later */ } }
  }
  $("tb-drive").addEventListener("click", () => showTab("drive"));
  $("vehSum").addEventListener("click", () => showTab("car"));
  $("tb-car").addEventListener("click", () => showTab("car"));
  // =====================================================================
  // driving: GPS, demo drive, voice, screen wake lock, install, offline
  // =====================================================================
  const G = { mode: null, watch: null, timer: null, fixAt: 0, acc: null, speed: null, off: false, pending: false, offN: 0, offDist: 0, dirN: 0, lastD: null, lastFix: null, overSince: 0, lastOver: 0, spoken: new Set(), spokenAt: {}, arrived: false, wake: null, mute: store.get("mute", "0") === "1", demoT: 0, demoLast: 0, err: null,
    goalLeft: +store.get("goalLeft", 0) || 0, goalT: +store.get("goalT", 0) || 0, goalLeftLive: 0 };
  const DEMO_X = 30; // the demo drive runs 30x faster than real time

  function setPos(t) {
    S.pos = Math.round(clampD(t) * 100) / 100;
    renderHud();
    if (!G.mode) V.t = S.pos;
    wake();
    if (Math.abs(S.pos - (S.lastList || -9)) >= 0.2) { S.lastList = S.pos; renderUpcoming(); renderTrip(); if (S.incFilter === "near") renderInc(); }
  }
  function uiPos(t) {
    if (G.mode) { showToast("ระหว่างนำทาง ภาพถนนเลื่อนตามรถเอง"); return; }
    setPos(t); drawView();
  }
  // turn around without losing the fuel already used
  function setDir(nd) {
    if (nd === S.dir) return;
    // (v4.13, P21) where the two ways drive different ramps the other way is a line of its own: built again, the truck at the same place of
    // its section (on a ramp: the nearest point of the new line); the fuel and the destinations stay (applyRoute)
    if (NET_ROUTE.legs) { const d = sd(S.pos), q = posAt(d); applyRoute(RT_NET.current(), { dir: nd, keepDest: true, edge: RT_NET.toEdge(d), ll: [q[0], q[1]] }); return; }
    const left = leftAt(S.pos);
    S.dir = nd; store.set("dir", nd);
    S.pos = Math.round(clampD(L - S.pos) * 100) / 100; V.t = S.pos; V.lastDraw = 0;
    routeStart(null);
    buildCurves(); buildRuns(); buildFuelUse(); FS.lv = (left + useBetween(0, S.pos)) / tankSize(); saveFS(); // (L8-01) the fuel follows this way's plan: its bends and grades first
    G.spoken.clear(); G.spokenAt = {}; G.arrived = false; G.lastD = null;
    rebuild();
  }
  $("flip").addEventListener("click", () => setDir(S.dir === "S" ? "N" : "S"));

  // ---------- road view interaction ----------
  (() => {
    const cv = $("view");
    cv.addEventListener("pointerdown", ev => { V.dragY = ev.clientY; try { cv.setPointerCapture(ev.pointerId); } catch (e) { /* ignore */ } });
    cv.addEventListener("pointermove", ev => {
      if (V.dragY === null || G.mode) return;
      const dy = ev.clientY - V.dragY; if (Math.abs(dy) < 2) return; V.dragY = ev.clientY;
      const k = (V.span || 1800) / (V.h * 0.7) / 1000; // (v4.50: the 2D scale follows the speed)
      setPos(S.pos + dy * k); V.t = S.pos; drawView();
    });
    ["pointerup", "pointercancel"].forEach(k => cv.addEventListener(k, () => { V.dragY = null; })); // while driving the road follows the truck; no message that invites pressing stop
  })();

  // ---------- display only while the truck moves ----------
  // the law allows no touching the phone while driving (พ.ร.บ.จราจรทางบก ม.43(9)), so while the truck moves the screen only shows:
  // no buttons and no taps. Standing still, the "รถเสีย" button comes back after 3 s and everything else after 30 s, because waiting at
  // a red light or in a queue still counts as driving (user, round 1; NHTSA/FMCSA — line 6). Not in the demo, which has no real truck.
  const MOVE = { help: 3000, all: 30000, rest: 10000, park: 30000 };
  function setMoving(on) {
    if (G.moving === on) return;
    G.moving = on; document.body.classList.toggle("moving", on);
    if (on && S.sheet) closeSheet();
    renderHud();
  }
  function setHelpOk(on) { if (G.helpOk === on) return; G.helpOk = on; document.body.classList.toggle("helpok", on); if (!on && G.moving && S.sheet) closeSheet(); }
  function updateMoving() {
    if (G.mode !== "gps") { setMoving(false); setHelpOk(false); return; }
    // a moving phone reports about every second; 5 s without a fix means standing still (or no GPS)
    const now = Date.now(), v = G.speed, quiet = !G.fixAt || now - G.fixAt > 5000;
    if (quiet && G.dr && now - G.dr.at < DR.s * 1000) { G.stillSince = 0; setMoving(true); setHelpOk(false); return; } // GPS lost, still rolling (L6-37)
    if (!quiet && v !== null && v >= 5 && (S.sheet === "check" || S.sheet === "after")) closeSheet(); // these go as soon as the truck rolls (L6-18)
    if (!quiet && v !== null && v >= 8) { G.stillSince = 0; setMoving(true); setHelpOk(false); return; }
    if (quiet || (v !== null && v < 5)) {
      if (!G.stillSince) G.stillSince = now;
      const still = now - G.stillSince;
      if (still >= MOVE.help) setHelpOk(true);
      if (still >= MOVE.all) setMoving(false);
      restStopSheet(still);
      arriveCard(still);
    }
  }
  // at the place to deliver to (v4.3, line 6 L6-47, user 17 Oct 23:49 "8.yes"): parked 30 s after leaving the highway at its way in, or at
  // the way in itself — a map app for the last stretch, or end the trip. Once per trip
  function arriveCard(still) {
    if (G.arriveShown || S.sheet || still < MOVE.park) return;
    // (v4.50) on the way in to the port (src/tails.js): a red light on the way is not the place
    if (TRK.rp && TRK.rp.builtin && !TRK.rp.done) return;
    const pp = destPoi();
    if (!pp || !(G.lastMile || (!G.off && endT() - S.pos <= 0.3))) return;
    G.arriveShown = true; arriveSheet(pp);
  }
  // parked at the check-in stop before the Pu Thon descent for 10 s: the checklist opens by itself and closes when the truck moves
  // (line 6 L6-18, user, round 1). Only there: at a red light or in a queue the driver is still driving.
  function restStopSheet(still) {
    const zp = ZONES.find(z => z.id === "putorn"), rest = zp && STA.find(x => x.kind === "rest" && x.d >= zp.from - 0.5 && x.d <= zp.to);
    if (!rest || S.dir !== "S") { afterStop(still); return; } // (line 3 round 33, P125) the brake check past every crawl, not Pu Thon's only
    const near = Math.abs(S.pos - td(rest.d)) <= 0.25;
    if (!near) { G.restShown = false; afterStop(still); return; }
    if (still >= MOVE.rest && !G.restShown && !S.sheet) { G.restShown = true; checklistSheet(); }
  }
  // (line 3 round 33, P125; user round 1 "พ้นทางลงแล้วเตือนเช็กเบรกแบบไม่มีเสียง") the descent whose brake check opens when the truck parks
  // at t: within 10 km past the foot of a crawl — a steep descent with no lane to move out to that is not open (loaded 5-10 with the gear
  // plate, empty 10-20: Hwy 12's Huai Tong and Phetchabun hills, ช่องเขาขาด, the Phu Phan descents where crashes are many), the foot where its
  // crawl ends (t1x: the crash stretch past it, the next crawl under 500 m on) — and not on a descent again. The latest foot passed. Up to
  // v4.34 only the Pu Thon descent going to Kabin Buri had it (its first steep run, the foot t1, as before)
  function afterRun(t) {
    const zp = ZONES.find(z => z.id === "putorn"), pu = zp && S.dir === "S" ? RUNS.find(x => x.sign < 0 && x.tier === "steep" && x.zone === zp) : null;
    const on = RUNS.some(x => x.sign < 0 && t > x.t0 && t < (x.t1x || x.t1));
    const c = (on ? [] : RUNS.filter(x => x.sign < 0 && x.tier === "steep" && !x.wide && !x.open && !(x.zone && x.zone.id === "putorn")).map(x => ({ r: x, f: x.t1x || x.t1 })))
      .concat(pu ? [{ r: pu, f: pu.t1 }] : []).filter(x => t >= x.f && t <= x.f + 10).sort((a, b) => b.f - a.f);
    return c.length ? c[0].r : null;
  }
  function afterStop(still) {
    if (S.sheet || still < MOVE.rest) return;
    const r = afterRun(S.pos), k = r && r.t0.toFixed(3);
    if (!r || (G.afterShown || []).indexOf(k) >= 0) return; // once for each descent (one descent on Pu Thon's way: once a trip, as before)
    G.afterShown = (G.afterShown || []).concat([k]); afterSheet(r);
  }

  // ---------- GPS ----------
  const angDiff = (a, b) => { const x = ((a - b) % 360 + 360) % 360; return x > 180 ? 360 - x : x; };
  // which road of the network a point is on (v4.3, L6-42): the app warns only on the chosen route, so the tag says which road this is
  let NETSEG = null;
  function netRoadAt(lat, lon, lim) {
    if (typeof NET === "undefined" || !NET.edges) return null;
    if (!NETSEG) {
      NETSEG = [];
      Object.keys(NET.edges).forEach(id => {
        const e = NET.edges[id], rs = e.roads || []; if (!e.hi || !e.hi.enc) return;
        const pd = typeof RT_NET !== "undefined" && RT_NET.padOf ? RT_NET.padOf(e) : []; // (v4.63: the other carriageway, src/net.js padDd)
        let j = 0, x = e.hi.x0, y = e.hi.y0;
        e.hi.enc.split(";").forEach((q, k) => {
          const a = q.split(","), x1 = x + +a[1], y1 = y + +a[2]; j += +a[0];
          const d = j * NET.bin, r = rs.find(o => d >= o.d0 - 0.05 && d <= o.d1 + 0.05) || rs[0];
          NETSEG.push([x, y, x1 - x, y1 - y, r ? r.ref : "", pd[k] || 0]); x = x1; y = y1;
        });
      });
    }
    const px = lon * KX - NET.o[0], py = lat * KY - NET.o[1]; let best = null;
    for (const s of NETSEG) {
      const l2 = s[2] * s[2] + s[3] * s[3] || 1, f = Math.max(0, Math.min(1, ((px - s[0]) * s[2] + (py - s[1]) * s[3]) / l2)), dd = s[5] ? RT_NET.padDd(s[0], s[1], s[2], s[3], s[5], px, py) : Math.hypot(px - s[0] - f * s[2], py - s[1] - f * s[3]);
      if (dd <= lim && (!best || dd < best.dd)) best = { dd, road: s[4] };
    }
    return best ? best.road : null;
  }
  const hav = (a, b) => { const r = Math.PI / 180, dLa = (b[0] - a[0]) * r, dLo = (b[1] - a[1]) * r; const h = Math.sin(dLa / 2) ** 2 + Math.cos(a[0] * r) * Math.cos(b[0] * r) * Math.sin(dLo / 2) ** 2; return 2 * 6371000 * Math.asin(Math.sqrt(h)); };
  // (v4.15, user 18 Oct 2026 22:56 answer 3 "ก"; line 3 round 10 / 11) record only: the time the truck reached each light, how long it
  // waited and when it passed, kept on the phone (localStorage "rt304_siglog", at most 2000 rows, nothing sent anywhere, nothing shown
  // yet — to see later whether a junction's cycle can be guessed; the user can clear it on the data page)
  // (v4.16, line 3 round 12 P45) + each stop [moment, move-off, metres to the light] (at most 4), the moment and speed at the light (x, xv),
  // the light's place (p) and the app's version (v), from the fix's own speed (the smoothed one started a stop ~2 s late); a light passed
  // while the next is already within 150 m is written first (Nang Rong, 139 m apart: the first row was dropped). Still on the phone only.
  const SL = { at: null, stop: null, k: null, s: [], x: null, xv: null, sm: 0, wait: 0 };
  function sigPut(now) {
    const q = posAt(sd(SL.k));
    const row = { r: COR.route && COR.route.id || "", d: S.dir, k: Math.round(SL.k * 1000) / 1000, t: now, a: SL.at, w: Math.round(SL.wait || 0),
      x: SL.x, xv: SL.xv, s: SL.s, p: [+q[0].toFixed(5), +q[1].toFixed(5)], v: APP_VERSION };
    let L0 = []; try { L0 = JSON.parse(store.get("siglog", "[]")) || []; } catch (e) { L0 = []; }
    L0.push(row); if (L0.length > 2000) L0 = L0.slice(-2000); store.set("siglog", JSON.stringify(L0));
    SL.k = null; SL.at = null; SL.stop = null; SL.wait = 0; SL.s = []; SL.x = null; SL.xv = null;
  }
  function sigLog(now, vr) {
    try {
      const sig = (COR.signals && COR.signals[S.dir]) || []; if (!sig.length) return;
      let k = null, best = 1e9; for (const x of sig) { const d = td(x) - S.pos; if (d > -0.03 && d < 0.15 && d < best) { best = d; k = td(x); } }
      const v = typeof vr === "number" && isFinite(vr) ? vr : G.speed;
      const endStop = () => { SL.wait += (now - SL.stop) / 1000; if (SL.s.length < 4) SL.s.push([SL.stop, now, SL.sm]); SL.stop = null; };
      if (SL.k !== null && k !== SL.k && SL.k - S.pos < -0.03) { if (SL.stop !== null) endStop(); sigPut(now); }
      if (k !== null && SL.k !== k) { SL.k = k; SL.at = now; SL.stop = null; SL.wait = 0; SL.s = []; SL.x = null; SL.xv = null; }
      if (SL.k === null) return;
      const left = SL.k - S.pos;
      if (left > -0.03 && left < 0.12 && v !== null && v < 3) { if (SL.stop === null) { SL.stop = now; SL.sm = Math.round(Math.max(0, left) * 1000); } }
      else if (SL.stop !== null) endStop();
      if (SL.x === null && left <= 0) { SL.x = now; SL.xv = v === null ? null : Math.round(v); }
      if (left < -0.03 || (k === null && left < 0)) sigPut(now);
    } catch (e) { /* the log is best-effort */ }
  }
  // (v4.17, line 8 rounds 1–2, L8-03) the formula's litres for what the truck drove since the last full fill (FK.pred, to learn this truck's
  // own fuel): along the route its fuel line between fixes (a step back by GPS jitter waits; a gap with no GPS counts when the fix comes back),
  // off it — a town road, a depot — the flat rate for the distance between fixes. GPS only (not the demo); kept on the phone, saved every 30 s
  // and when the trip stops
  const ODO = { key: null, t: null, at: 0, ts: 0 };
  function fuelOdo(moved, ll, tf) {
    if (G.mode !== "gps") return;
    const key = (COR.route && COR.route.id || "") + S.dir + L, now = tf || Date.now();
    let x = 0, km = 0;
    if (!G.off && !G.pending) {
      // (line 8 round 4, L8-23) a gap of 30 km or more along the route counts too when a truck could have driven it in the time between the
      // fixes (110 km/h at most): it was left out, and a fill learnt with 40 km of 150 missing read the truck 36 % thirstier than it is
      const dk = S.pos - ODO.t, hrs = (now - ODO.ts) / 3.6e6;
      if (ODO.key === key && ODO.t !== null && dk > 0 && (dk < 30 || (hrs > 0 && dk / hrs <= 110))) { x = useRaw(ODO.t, S.pos); km = dk; }
      if (ODO.key !== key || ODO.t === null || S.pos > ODO.t || ODO.t - S.pos > 0.5) { ODO.t = S.pos; ODO.ts = now; }
      ODO.key = key;
    } else if (G.off && moved > 5 && moved < 2000) { km = moved / 1000; x = km / rateFlat(); ODO.t = null; }
    // (L8-23) what the count still missed — the app closed or not started while the truck moved, a gap off the route — is the straight line
    // from the last fix the app saw (FK.at, kept with this truck's record) when a fix counts nothing: over 0.5 km, at 110 km/h at most.
    // learnFill gives it this chain's own litres per km, or leaves the fill out when it is over a quarter of the way. A stray fix (pending) is not looked at
    if (!G.pending && ll) {
      const a = FK.at;
      if (!(x > 0 || km > 0) && Array.isArray(a) && a.length === 3) { const d = hav([a[0], a[1]], ll) / 1000, h = (now - a[2]) / 3.6e6; if (d > 0.5 && h > 0 && d / h <= 110) { FK.gap = (+FK.gap || 0) + d;
        // (line 8 round 6, L8-28) both fixes on this route (150 m) and the route between them over 1.3 × the straight line: what the
        // straight line missed (FK.wind; learnFill leaves the fill out when it is over 2 % of the way). A fix matched to the wrong leg of a
        // loop only moves that between "not learnt" and the straight line as before — never a longer count
        if (!G.off && G.offDist <= 150) { const q = projectU(a[0], a[1], null), road = q && q.dist <= 150 ? Math.abs(q.d - sd(S.pos)) : 0; if (road > 1.3 * d) FK.wind = (+FK.wind || 0) + road - d; } } }
      FK.at = [ll[0], ll[1], now];
    }
    // (line 8 round 3) the km down a hill too, where the line has no fuel (the engine on the overrun): FK.km is the distance driven
    if (x > 0 || km > 0) { FK.pred += x; FK.km += km; if (Date.now() - ODO.at > 30000) { ODO.at = Date.now(); saveFK(); } }
  }
  // (v4.16, line 6 round 11, L6-111) its own line in the list, counted again each time the card opens; the first tap asks, the second
  // deletes (weeks of records); a button a finger can hit
  function sigLogLine() {
    const el = $("sigLogLine"); if (!el) return; let n = 0; try { n = (JSON.parse(store.get("siglog", "[]")) || []).length; } catch (e) { n = 0; }
    el.innerHTML = `เวลาผ่านไฟแต่ละแยก: จดไว้ในเครื่องนี้อย่างเดียว ไม่ส่งไปไหน ยังไม่ใช้เตือน · ${n} รายการ` + (n ? ` <button type="button" class="linkbtn" id="sigLogClear" style="min-height:40px;padding:0 12px">ลบ</button>` : "");
    const bt = $("sigLogClear"); if (!bt) return; let armed = 0;
    bt.addEventListener("click", () => { if (Date.now() - armed < 5000) { store.set("siglog", "[]"); sigLogLine(); return; } armed = Date.now(); bt.textContent = "แตะอีกครั้งเพื่อลบ"; setTimeout(() => { if (bt.isConnected && Date.now() - armed >= 5000) bt.textContent = "ลบ"; }, 5100); });
  }
  function onFix(pos) {
    const c = pos && pos.coords, now = Date.now();
    // (v4.13) the fix's own time for the speed from positions and the way it moved (fixes can come in a burst, after the screen was off,
    // or as fast as a test feeds them): the position's timestamp when it has one, else the time it arrives
    const tf = pos && typeof pos.timestamp === "number" && isFinite(pos.timestamp) && pos.timestamp > 0 ? pos.timestamp : now;
    if (!c || !isFinite(c.latitude) || !isFinite(c.longitude)) return;
    if (TRK.rp) { try { rpFix(pos); } catch (e) { /* (v4.49) the recorded way never stops the trip's own warnings */ } }
    G.err = null; G.dr = null; // a real fix takes over from the estimate (L6-37); warnings already spoken stay spoken
    // v4.9 (core.js project): on a stretch where the route comes back along itself (the U-turn onto 224 at Korat), the leg the truck is
    // on — by its heading when rolling (the device's; else the way it moved: from the latest of its last 12 fixes, 20 s, that is 50 m and
    // 4 times the accuracy away or more — a shorter move with GPS ±10-20 m can point anywhere), else by where it was
    const ll = [c.latitude, c.longitude], recent = G.ll && G.fixAt && now - G.fixAt < 10e3, moved = recent ? hav(G.ll, ll) : 0;
    G.trail = (G.trail || []).filter(p => tf - p.t < 20e3 && tf >= p.t).slice(-12);
    // v4.11 (line 6 round 7, L6-82, with L6-81 in core.js project): the way the truck moved is the median velocity over every pair of its
    // last 12 fixes (20 s) — one stray fix 50-150 m off no longer points it the wrong way for 20 s (and with it the leg of the U-turn loop
    // it is put on); robust, so trusted from max(30, 2 × accuracy) m of movement (at 20 km/h on the slip road with GPS ±20 m there was no
    // heading at 4 × the accuracy, and the position slid back along the wrong leg). Used only where the route comes back along itself
    let hdMove = null;
    { const T = G.trail.concat([{ ll, t: tf }]), kx = Math.cos(ll[0] * Math.PI / 180) * 111320, vx = [], vy = [];
      for (let i = 0; i < T.length; i++) for (let j = i + 1; j < T.length; j++) { const dt = (T[j].t - T[i].t) / 1000; if (dt < 0.5) continue; vx.push((T[j].ll[1] - T[i].ll[1]) * kx / dt); vy.push((T[j].ll[0] - T[i].ll[0]) * 110574 / dt); }
      if (vx.length >= 6) { const med = a => { a.sort((x, y) => x - y); return a[a.length >> 1]; }, mx = med(vx), my = med(vy);
        if (Math.hypot(mx, my) * (tf - T[0].t) / 1000 >= Math.max(30, 2 * (c.accuracy || 25))) hdMove = (Math.atan2(mx, my) * 180 / Math.PI + 360) % 360; } }
    G.trail.push({ ll, t: tf });
    const hdNow = typeof c.heading === "number" && isFinite(c.heading) && typeof c.speed === "number" && c.speed >= 2.8 ? c.heading : hdMove;
    const pr = project(c.latitude, c.longitude, { d: G.everOn ? sd(S.pos) : null, moved, hdg: hdNow, dir: S.dir, acc: c.accuracy, on: !G.off && !G.pending, recent: !!recent }); G.ll = ll;
    let v = typeof c.speed === "number" && isFinite(c.speed) && c.speed >= 0 ? c.speed * 3.6 : null;
    // (v4.12, line 6 round 8, L6-88) a phone that gives no speed: the speed from the positions of the last 8 s (the median of every pair 2 s
    // or more apart, each way), not from two fixes 1 s apart (a 3-5 m wobble is ±11-18 km/h: "ช้าลง" 17-37 times per 100 km for a driver
    // at the sign); "ช้าลง" from it needs 5 more over the sign for 6 s. A phone that gives its speed works as before
    const prevFix = G.lastFix; G.spdPos = v === null; G.lastFix = { ts: tf, ll };
    if (v === null) {
      // (line 1) a jump from the last fix (over 130, as before: GPS coming back after a gap) is no speed, and the window starts again at it
      const dtp = prevFix ? (tf - prevFix.ts) / 1000 : 0, vp = dtp >= 0.8 ? hav(prevFix.ll, ll) / dtp * 3.6 : null;
      const W = (G.sp8 || []).filter(p => tf - p.t <= 8000 && tf >= p.t), last = W[W.length - 1], dl = last ? (tf - last.t) / 1000 : 0,
        vl = last && dl >= 0.5 ? hav(last.ll, ll) / dl * 3.6 : null;
      if (vl !== null && vl > 130) {
        // (v4.13, line 6 L6-97 + line 1) a fix that means over 130 from the window's last one (a stray fix, or the GPS somewhere else now) is
        // no speed and stays out of the window: with 3 good fixes in it the speed stays as it was (no "–" for one stray fix; L6-97 took it
        // into the median, and a 5 km jump read 74 km/h), else "–"; a second such fix that agrees with the first starts the window from both
        const r = G.rej, dr = r ? (tf - r.t) / 1000 : 0;
        if (r && dr >= 0.5 && dr <= 8 && hav(r.ll, ll) / dr * 3.6 <= 130) { G.sp8 = [r, { ll, t: tf }]; G.rej = null; v = null; G.speed = null; }
        else { G.rej = { ll, t: tf }; G.sp8 = W; if (W.length >= 3 && G.speed !== null) v = G.speed; else { v = null; G.speed = null; } }
      } else {
        // (L6-97) the median of every pair 2 s or more apart in the last 8 s
        G.rej = null; G.sp8 = W.concat([{ ll, t: tf }]); const T = G.sp8, kx = Math.cos(ll[0] * Math.PI / 180) * 111320, vx = [], vy = [];
        for (let i = 0; i < T.length; i++) for (let j = i + 1; j < T.length; j++) { const dt = (T[j].t - T[i].t) / 1000; if (dt < 2) continue; vx.push((T[j].ll[1] - T[i].ll[1]) * kx / dt); vy.push((T[j].ll[0] - T[i].ll[0]) * 110574 / dt); }
        if (vx.length >= 3) { const med = a => { a.sort((x, y) => x - y); const n = a.length; return n % 2 ? a[n >> 1] : (a[n / 2 - 1] + a[n / 2]) / 2; }; v = Math.hypot(med(vx), med(vy)) * 3.6; }
        else if (vp !== null && vp > 130) { G.sp8 = [{ ll, t: tf }]; v = vp; }
        else if (T.length >= 2 && (tf - T[0].t) / 1000 >= 0.8) v = hav(T[0].ll, ll) / ((tf - T[0].t) / 1000) * 3.6;
        else if (T.length === 1 && vp !== null) v = vp; } } else { G.sp8 = []; G.rej = null; }
    // a truck cannot do 130+: that is the position jumping (GPS coming back), so show "–" until the next steady fix (and the speed from
    // positions starts again from this fix)
    if (v !== null && v > 130) { v = null; G.speed = null; if (G.spdPos) G.sp8 = G.sp8.slice(-1); }
    if (v !== null) G.speed = G.speed === null || G.spdPos ? v : G.speed * 0.3 + v * 0.7;
    G.sh = (G.sh || []).filter(x => now - x[0] <= 8000); if (G.speed !== null) G.sh.push([now, G.speed]); // (v4.11, P22: is the truck slowing)
    G.fixAt = now; G.acc = typeof c.accuracy === "number" && isFinite(c.accuracy) ? c.accuracy : null;
    if (typeof c.heading === "number" && isFinite(c.heading) && (G.speed || 0) >= 10) G.hdg = c.heading; // for "ไปไหน" while rolling (v4.4)
    // off the route: 3 fixes in a row too far away; back on when within 200 m
    const limit = 300 + Math.min(200, G.acc || 0);
    G.offN = pr.dist > limit ? G.offN + 1 : 0; G.offDist = pr.dist;
    const wasOff = G.off;
    if (G.off && pr.dist < 200) G.off = false; else if (!G.off && G.offN >= 3) G.off = true;
    G.pending = !G.off && G.offN > 0;
    // left the highway at the way in to the place chosen (v4.3, L6-47): the last stretch, not "off the route"
    if (G.off && !wasOff) G.lastMile = !!destPoi() && Math.abs(endT() - S.pos) <= 0.6;
    if (!G.off) G.lastMile = false;
    // off the route: on another road of the network, or one the app has no data for (v4.3, L6-42) — said on the tag only, no sound
    G.offRoad = G.off && !G.lastMile ? netRoadAt(c.latitude, c.longitude, Math.max(45, (G.acc || 0) + 15)) : null;
    // on another road of the network (v4.4, line 6 L6-41; user 17 Oct 23:49 "2.ข"): the route changes to it quietly — no voice, no banner,
    // no question when parked
    // (looked at once the truck is clearly off this route's line — 40 m or the accuracy + 25 — so a fork is caught 150–250 m after it)
    if (G.mode === "gps" && !G.lastMile && (G.off || G.pending || pr.dist > Math.max(40, (G.acc || 0) + 25))) { if (quietSwitch(c, pr)) { updateMoving(); return; } } else { G.swN = 0; G.swCand = null; }
    if (!G.off && !G.pending) { G.everOn = true; voteDir(c, pr); setPos(td(pr.d)); goalSeen(); } else renderHud();
    try { fuelOdo(moved, ll, tf); } catch (e) { /* (P49) the fuel count never stops the warnings below */ }
    if (!G.off && !G.pending && G.mode === "gps") sigLog(tf, v);
    // off the route and back: no voice (v2.8, user: alerts only for dangerous road and fuel); the km post and the GPS tag say "นอกเส้นทาง"
    if (G.off !== wasOff) (G.log = G.log || []).push(G.off ? (G.lastMile ? "lastmile" : "off") : "back");
    updateMoving();
    driveSpeak();
    try { coastCheck(); } catch (e) { /* (v4.49) the light advice never stops the warnings */ }
    try { ptCheck(); tailCheck(); outCheck(); } catch (e) { /* (v4.50) the marked spots and the way in to the port never stop the warnings */ }
  }
  // another road of the network (v4.4, L6-41): clearly nearer to it than to the route (by 30 m or the GPS accuracy), within 25 m (or the
  // accuracy) of it, going along it (heading within 35° at 15 km/h or more, or moving along it) for 5 fixes (±15 m) or 8 (±35 m); worse
  // than ±35 m: wait. The destination stays when the way there from here is at most 20 % or 15 km longer; else the trip follows this road
  // v4.8 (line 6 round 5, L6-66): a ramp the network has (NET.joints) from a section of the route counts as that road: the truck on the ramp
  // to Hwy 2 westbound at Korat was "no data for this road" for 1.6 km and the route changed 1.7-1.9 km on, too late for the crash
  // warning 1.4 km after the ramp in 10 of 40 runs with GPS ±20 m. Now the route changes on the ramp (5 or 8 fixes along it), the new one
  // runs along it, so the truck stays on its line. On the ramp of a turn the route makes itself (the return leg drives its outward ramps'
  // line, up to 170 m off, L6-71), the route is kept
  function quietSwitch(c, pr) {
    const acc = G.acc || 99;
    if (typeof RT_NET === "undefined") return false;
    // (v4.8: a fix worse than ±35 m is left out — it no longer starts the count again: with GPS about ±20 m every third fix was worse,
    // and the truck was off the route before the change, L6-66)
    if (acc > 35) return false;
    // near a joint bridged by a long straight piece (v4.5, line 6 L6-51: the 304 and Hwy 24 nodes at the Pak Thong Chai junction are 400 m
    // apart, Hwy 24 starts 134 m off Hwy 2 at Sikhio): a truck on the real road there is 100-200 m off the route's line and close to another
    // edge, and the route was switched wrongly every time (40 of 40 runs). Within 0.7 km of such a joint (150 m or longer) the route is
    // kept until the truck is 300 m off it. Until the joints follow the real roads (the data, v4.6)
    // (v4.6: only where the joint is still a straight piece; a joint along the real road keeps the truck on the route's line)
    if (pr.dist < 300 && NET_ROUTE.segs.some(s => !s.joint && s.gap >= 0.15 && pr.d > s.off - s.gap - 0.7 && pr.d < s.off + 0.7)) { G.swN = 0; return false; }
    const lim = Math.max(25, acc), ids = NET_ROUTE.segs.map(s => s.id), P = NET_ROUTE.path || [];
    const pair = (a, b) => P.some((x, k) => k > 0 && ((P[k - 1][0] === a && x[0] === b) || (P[k - 1][0] === b && x[0] === a)));
    const js = RT_NET.whereJoints ? RT_NET.whereJoints(c.latitude, c.longitude, Math.max(25, acc + 10), ids) : []; // (a ramp: the accuracy + 10 m)
    if (pr.dist < 300 && js.some(j => pair(j.X, j.Y))) { G.swN = 0; return false; }
    // (only a ramp that leaves its section the way the route runs on it: two ramps from both sides run together into Hwy 24 at Pak Thong Chai)
    const runsFwd = id => { const sg = NET_ROUTE.segs.find(s => s.id === id); return sg && (S.dir === "S" ? sg.fwd : !sg.fwd); };
    // (v4.10, line 6 round 6 L6-77: two ramps off the route's section still side by side — to two roads — are not counted yet: the first
    // switch went to the wrong road 121 of 4,440 runs; near the end of a road (0.5 km) the ramp wins over that road when not more than
    // 15 m or the GPS error further)
    const jc = js.filter(j => (j.dX > 0) === runsFwd(j.X)), w = RT_NET.where(c.latitude, c.longitude, lim), wj = jc[0] || null;
    if (wj && jc.some(j => j !== wj && j.Y !== wj.Y && j.dist - wj.dist < Math.max(15, acc))) { G.swN = 0; return false; }
    const hd0 = typeof c.heading === "number" && isFinite(c.heading) ? c.heading : G.hdg, toEnd = w && hd0 !== undefined && hd0 !== null ? (angDiff(hd0, w.brg) < 90 ? NET.edges[w.id].L - w.d : w.d) : 9;
    const onJ = !!wj && pr.dist - wj.dist >= Math.max(30, acc) && (!w || ids.includes(w.id) || wj.dist <= w.dist + (toEnd < 0.5 ? Math.max(15, acc) : 0));
    if (!onJ && (!w || ids.includes(w.id) || pr.dist - w.dist < Math.max(30, acc))) { G.swN = 0; return false; }
    const src = onJ ? "J:" + wj.key : w.id, at = onJ ? wj.s : w.d, brg = onJ ? wj.brg : w.brg;
    let dir = 0;
    const fast = (typeof c.speed === "number" && c.speed * 3.6 >= 15) || (G.speed || 0) >= 15;
    if (fast && typeof c.heading === "number" && isFinite(c.heading)) { const df = angDiff(c.heading, brg); dir = df < 35 ? 1 : df > 145 ? -1 : 0; }
    else if (G.swPrev && G.swPrev.id === src && Math.abs(at - G.swPrev.d) >= 0.03) dir = at > G.swPrev.d ? 1 : -1;
    if (!G.swPrev || G.swPrev.id !== src || Math.abs(at - G.swPrev.d) >= 0.03) G.swPrev = { id: src, d: at };
    if (!dir || (onJ && dir < 0)) return false; // (a ramp only the way it runs)
    // (not a road the truck is at the end of, going out of it: past the Pak Thong Chai junction northbound the fixes fall on the first metres
    // of 304 southbound, A2, "going back along it" — with GPS ±20 m the route changed to it 4 times in 10)
    if (!onJ && (dir > 0 ? NET.edges[w.id].L - w.d : w.d) < 0.1) return false;
    // the fixes count for the road the truck is going onto: on the ramp or already on the road beside it (the ramp onto Hwy 24 westbound runs
    // 10-25 m from the road's own line for 300 m), the same way along it
    const cid = onJ ? wj.Y + (wj.dY > 0 ? "+" : "-") : w.id + (dir > 0 ? "+" : "-");
    if (!G.swCand || G.swCand.id !== cid) { G.swCand = { id: cid, dir }; G.swN = 0; }
    if (++G.swN < (acc <= 15 ? 5 : 8)) return false;
    // the place to keep: where this trip goes, or — on a "ตามถนน" route after an earlier switch — the place the driver picked (v4.6,
    // line 6 L6-51), as far as it was then. v4.8 (L6-65): on a route of the list its own place is the one picked (it was lost 118 of 120
    // runs), and one left more than 20 minutes ago is forgotten (the driver changed their mind: the old place came back 95 km on)
    if (!G.goal && !store.get("goal", "") && !(COR.route && COR.route.plan)) { const cp = currentPlace(); if (cp) { G.goal = cp.key; store.set("goal", cp.key); G.goalLeftLive = Math.max(0, endT() - S.pos); } }
    if (G.goalT && Date.now() - G.goalT > 20 * 60e3) { G.goal = ""; store.set("goal", ""); setGoalLeft(0, 0); }
    const cur = currentPlace(), goal = goalPlace(), follow = !!(COR.route && COR.route.plan && !COR.route.plan.to && goal);
    const ll = [c.latitude, c.longitude], J = onJ ? NET.joints[wj.key] : null;
    const from = onJ ? { id: wj.Y, d: J.i, dirs: [wj.dY], gps: true, ll } : { id: w.id, d: w.d, dirs: [dir], gps: true, ll };
    const pl = follow ? goal : cur, left = follow ? (G.goalLeft || 0) : Math.max(0, endT() - S.pos);
    let way = pl ? wayVia(from, viaAhead(), pl) : null; // (v4.74) through the stops still ahead
    // (on a ramp: the way runs from the section the truck left, along the ramp, so the new line has the ramp the truck is on)
    if (way && onJ) way = Object.assign({}, way, { path: [[wj.X, wj.dX]].concat(way.path[0][0] === wj.Y ? way.path : [[wj.Y, wj.dY]].concat(way.path)),
      at: wj.dX > 0 ? J.o : NET.edges[wj.X].L - J.o, len: way.len + Math.max(0, J.m / 1000 - wj.s) });
    // (never on the route since the start — the GPS found the truck on another road: keep the destination whenever it can be reached)
    if (way && G.everOn && way.len > Math.max(left * 1.2, left + 15)) way = null;
    if (way) goWay(way, pl, from, true);
    else {
      // the picked place is left: how far it was (v4.8: the distance last seen on the way to it when the route's end is the other way now)
      if (!follow && goal) setGoalLeft(cur && cur.key === goal.key ? left : (G.goalLeftLive || left), Date.now());
      // (line 6 round 17, L6-148: on through a junction that is not a town to the first town — 206 then 2226 to Chum Phuang, not to
      // "แยกวังหิน" — RT_NET.onTo)
      const on = RT_NET.onTo ? RT_NET.onTo(onJ ? wj.Y : w.id, onJ ? wj.dY : dir) : [[onJ ? wj.Y : w.id, onJ ? wj.dY : dir]], refs = [];
      on.forEach(x => (NET.edges[x[0]].roads || []).forEach(r => { if (!refs.includes(r.ref)) refs.push(r.ref); })); // once each (v4.5: Hwy 23 · 291 bypass · 23)
      applyRoute({ id: "plan", n: "ตามถนน " + (isHwy(refs[0]) ? "ทล." : "") + refs.map(r => isNum(r) ? r : "ถ." + r).join(" · "), roads: refs.join(" · "), path: onJ ? [[wj.X, wj.dX]].concat(on) : on, dest: "end", plan: { to: null, n: "" } }, { ll });
    }
    (G.log = G.log || []).push("switch:" + (onJ ? wj.Y + ":ramp" : w.id) + (way ? "" : ":road"));
    return true;
  }
  const setGoalLeft = (km, t) => { G.goalLeft = km; G.goalT = t; store.set("goalLeft", km ? String(Math.round(km * 1000) / 1000) : ""); store.set("goalT", t ? String(t) : ""); };
  // v4.8 (L6-65): while the truck is on the way to the place picked, how far it still is (a turn-round voted just before the truck left the
  // route makes the route's end the other way, and the place was lost 7 of 40 runs); back on the way to it, the 20 minutes start again
  function goalSeen() {
    const k = G.goal || store.get("goal", ""); if (!k) return;
    const cp = currentPlace(); if (!cp || cp.key !== k) return;
    G.goalLeftLive = Math.max(0, endT() - S.pos);
    if (G.goalT) setGoalLeft(G.goalLeft, 0);
  }
  // which way the truck is going: GPS heading against the road, or the change in route distance; 3 votes to turn around
  function voteDir(c, pr) {
    // not while the truck is off the line (v4.6, line 6 L6-61: turning off onto a link road or Hwy 224 at Chok Chai, the wide angle to the
    // line voted the direction round, and the destination with it)
    if (pr.dist > Math.max(40, (c.accuracy || 0) + 25)) { G.dirN = 0; return; }
    // nor near a joint that is still a straight piece (v4.8, line 6 L6-70: the guard's own stretch, 0.7 km each side): a truck on the real
    // ramp there runs at an angle to the line, and the direction was voted round 40 of 40 runs before the route changed
    if (NET_ROUTE.segs.some(s => !s.joint && s.gap >= 0.15 && pr.d > s.off - s.gap - 0.7 && pr.d < s.off + 0.7)) { G.dirN = 0; return; }
    // nor across any joint (v4.10, line 6 round 6 L6-76): a return leg runs the outbound ramp's line, and the real ramp the other way crosses
    // it (Pak Thong Chai, from Nang Rong turning towards Korat: the direction was voted round 228 of 240 runs, the destination with it)
    if (NET_ROUTE.segs.some((s, k) => k > 0 && s.joint && pr.d > NET_ROUTE.segs[k - 1].end - 0.2 && pr.d < s.off + 0.2)) { G.dirN = 0; return; }
    let vote = null;
    const moving = (typeof c.speed === "number" && c.speed > 2.5) || (G.speed || 0) > 9;
    if (moving && typeof c.heading === "number" && isFinite(c.heading)) { const df = angDiff(c.heading, pr.brg); vote = df < 60 ? "S" : df > 120 ? "N" : null; G.lastD = pr.d; }
    else if (G.lastD === null) G.lastD = pr.d;
    else if (Math.abs(pr.d - G.lastD) >= 0.05) { vote = pr.d > G.lastD ? "S" : "N"; G.lastD = pr.d; }
    if (!vote) return;
    if (vote === S.dir) { G.dirN = 0; return; }
    if (++G.dirN >= 3) { G.dirN = 0; setDir(vote); (G.log = G.log || []).push("dir:" + vote); } // quiet (v3.1, user: alerts only for danger and fuel)
  }

  // ---------- voice: a short chime always, then Thai speech when the phone can speak ----------
  let thVoice = null;
  const hasTTS = () => "speechSynthesis" in window && typeof SpeechSynthesisUtterance !== "undefined";
  function pickVoice() { try { const vs = speechSynthesis.getVoices(); thVoice = vs.find(v => /^th/i.test(v.lang)) || null; } catch (e) { thVoice = null; } }
  try { pickVoice(); speechSynthesis.onvoiceschanged = pickVoice; } catch (e) { /* no speech */ }
  G.tts = hasTTS() ? "unknown" : "none"; // "ok" once the phone has actually started speaking
  function sayNorm(s) { // units and symbols as words so the Thai voice reads them naturally
    return String(s)
      // (line 6 round 19, L6-165; line 3 round 19) a highway: "เริ่มนำทาง ไปแยก ทล.226 สุรินทร์" was read "ทลิตร226" (the litre rule below
      // took the "ล." of "ทล."); "แยก ทล.2–224" is where two roads meet, not a range ("2 ถึง 224")
      .replace(/ทล\.\s?(\d+)\s*[–-]\s*(\d+)/g, "ทางหลวง $1 กับ $2").replace(/ทล\.\s?/g, "ทางหลวง ")
      // (v4.66) a rural road "นม.3036" is "ทางหลวงชนบท 3036" (the letters are the province); "แยก 24–นม.3036" where two roads meet
      .replace(/(\d)\s*[–-]\s*(?=[ก-ฮ]{2}\.\d{4}(?!\d))/g, "$1 กับ ").replace(/([ก-ฮ]{2}\.\d{4})\s*[–-]\s*(?=[ก-ฮ\d])/g, "$1 กับ ")
      .replace(/(^|[^ก-๙])(?!กม)([ก-ฮ]{2})\.(\d{4})(?!\d)/g, "$1ทางหลวงชนบท $3")
      .replace(/(\d)\.0(?!\d)/g, "$1") // "2.0 กม." is read "สองจุดศูนย์" (L6-27)
      .replace(/กม\.~?\s?(?=\d)/g, "หลักกิโลเมตร ")
      .replace(/(\d)\s*[–-]\s*(\d)/g, "$1 ถึง $2")
      .replace(/กม\.\/ชม\./g, "กิโลเมตรต่อชั่วโมง").replace(/กม\./g, "กิโลเมตร")
      .replace(/(\d)\s*ม\./g, "$1 เมตร").replace(/(\d)\s*%/g, "$1 เปอร์เซ็นต์")
      .replace(/(\d)\s*ล\./g, "$1 ลิตร").replace(/กก\./g, "กิโลกรัม") // (L6-165) litres after a number only, as metres above
      .replace(/~/g, "ราว ").replace(/\s*[·•]\s*/g, ", ").replace(/[()]/g, " ").replace(/\s{2,}/g, " ").trim();
  }
  // sound must be switched on from a tap (phones block sound that starts by itself)
  function unlockSound() {
    try {
      const AC = window.AudioContext || window.webkitAudioContext;
      if (AC && !G.ac) G.ac = new AC();
      if (G.ac && G.ac.state === "suspended") G.ac.resume();
    } catch (e) { G.ac = null; }
    try { if (hasTTS()) { if (speechSynthesis.resume) speechSynthesis.resume(); const u = new SpeechSynthesisUtterance(" "); u.volume = 0; u.lang = "th-TH"; speechSynthesis.speak(u); } } catch (e) { /* no speech */ }
  }
  // chime: one tone for information, two for a warning, four quick ones for danger
  function chime(level, vol) {
    const ac = G.ac; if (!ac) return 0;
    try {
      if (ac.state === "suspended") ac.resume();
      const seq = level === "danger" ? [880, 660, 880, 660] : level === "warn" ? [660, 880] : [784];
      let t = ac.currentTime + 0.03;
      seq.forEach(f => {
        const o = ac.createOscillator(), g = ac.createGain();
        o.type = "sine"; o.frequency.value = f;
        g.gain.setValueAtTime(0.0001, t); g.gain.exponentialRampToValueAtTime(vol || 0.6, t + 0.02); g.gain.exponentialRampToValueAtTime(0.0001, t + 0.2);
        o.connect(g); g.connect(ac.destination); o.start(t); o.stop(t + 0.22); t += level === "danger" ? 0.15 : 0.2;
      });
      return Math.round((t - ac.currentTime) * 1000) + 120;
    } catch (e) { return 0; }
  }
  let speakT = 0, guardT = 0, sayId = 0;
  function speak(text, queue, onDone) {
    if (!hasTTS()) { G.tts = "none"; if (onDone) onDone(); return; }
    try {
      if (speechSynthesis.resume) speechSynthesis.resume();
      if (!queue) speechSynthesis.cancel();
      const u = new SpeechSynthesisUtterance(sayNorm(text));
      u.lang = "th-TH"; if (thVoice) u.voice = thVoice; u.rate = 1;
      u.onstart = () => { G.tts = "ok"; };
      if (onDone) { u.onend = onDone; u.onerror = onDone; }
      speechSynthesis.speak(u);
    } catch (e) { G.tts = "none"; if (onDone) onDone(); }
  }
  // speak with a chime first; level picks the chime
  S.voice = store.get("voice", "speak"); // "speak" (default since v2.6, user): chime then Thai speech; "beep": chime only
  // one sentence at a time (v3.1, line 6 L6-23): a sentence of the same or a lower level waits for the one being spoken to end and
  // plays its chime when its turn comes; a higher level cuts in. A sentence that waited more than 20 s is dropped (out of date)
  const LV = { info: 1, warn: 2, danger: 3 };
  G.sayQ = []; G.speaking = null; G.lastSpokeEnd = 0;
  function speakDone(id) {
    if (id !== sayId) return; // a sentence that was cut off
    clearTimeout(guardT); G.speaking = null; G.lastSpokeEnd = Date.now();
    while (G.sayQ.length && Date.now() - G.sayQ[0].at > 20000) G.sayQ.shift();
    const n = G.sayQ.shift(); if (n) sayNow(n.text, n.level);
  }
  function sayNow(text, level) {
    const id = ++sayId, wait = chime(level || "info"), talk = S.voice === "speak" && hasTTS() && G.tts !== "none";
    G.speaking = { level: LV[level] || 1, text };
    clearTimeout(speakT); clearTimeout(guardT);
    // in case the phone never reports the end: about 9 characters a second after the chime
    guardT = setTimeout(() => speakDone(id), wait + (talk ? 1500 + sayNorm(text).length * 110 : 200));
    if (talk) speakT = setTimeout(() => speak(text, false, () => speakDone(id)), wait);
  }
  function say(text, queue, level, zone) {
    if (!G.mode || !text) return;
    // muted: one quiet beep at the start of a danger stretch, nothing else (user, round 1)
    if (G.mute) { if (zone && level === "danger") { (G.log = G.log || []).push("muted:" + text); chime("info", 0.25); } return; }
    (G.log = G.log || []).push((level || "info") + ":" + text);
    if (G.speaking && (queue || (LV[level] || 1) <= G.speaking.level)) { G.sayQ.push({ text, level, at: Date.now() }); return; }
    if (G.speaking) { try { speechSynthesis.cancel(); } catch (e) { /* no speech */ } }
    sayNow(text, level);
  }
  function renderVoicePref() { document.querySelectorAll("[data-voice]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.voice === S.voice))); }
  document.querySelectorAll("[data-voice]").forEach(b => b.addEventListener("click", () => { S.voice = b.dataset.voice; store.set("voice", S.voice); renderVoicePref(); }));
  // after the first sentence, tell the driver once if the phone cannot speak Thai
  function checkVoice(silentStart) {
    if (S.voice !== "speak") return;
    setTimeout(() => {
      if (G.tts === "ok" || !G.mode) return;
      if (G.tts === "unknown" && silentStart) return;
      G.tts = "none";
      showToast(G.ac ? "เครื่องนี้ยังพูดภาษาไทยไม่ได้ แอปจะใช้เสียงเตือนสั้นๆ แทน ดูวิธีเปิดเสียงพูดในหน้า รถของฉัน" : "เครื่องนี้เล่นเสียงไม่ได้ ดูคำเตือนบนจอแทน");
    }, 3000);
  }
  function testSound() {
    unlockSound();
    const st = $("soundState"); st.textContent = "กำลังทดสอบ…";
    const wait = chime("warn");
    if (S.voice !== "speak") { setTimeout(() => { st.textContent = G.ac ? "ได้ยินเสียงติ๊ดๆ แปลว่าเสียงเตือนใช้ได้ ถ้าไม่ได้ยิน ให้เพิ่มเสียงสื่อในโทรศัพท์" : "เครื่องนี้เล่นเสียงเตือนไม่ได้ ดูคำเตือนบนจอแทน"; }, wait); return; }
    G.tts = hasTTS() ? "unknown" : "none";
    setTimeout(() => speak("ทดสอบเสียง รู้ทาง ถ้าได้ยินประโยคนี้ เสียงพูดใช้ได้"), wait);
    setTimeout(() => {
      const beep = G.ac ? "ได้ยินเสียงติ๊ดๆ แปลว่าเสียงเตือนใช้ได้" : "เครื่องนี้เล่นเสียงเตือนไม่ได้";
      st.innerHTML = G.tts === "ok" ? `<b>เสียงพูดภาษาไทยใช้ได้</b> ${beep}` :
        `<b>ยังไม่มีเสียงพูดภาษาไทย</b> ${beep}<br>Android: ตั้งค่าโทรศัพท์ > การจัดการทั่วไป > ภาษา > การแปลงข้อความเป็นเสียง เลือกของ Google แล้วติดตั้งเสียงภาษาไทย<br>iPhone: ตั้งค่า > การช่วยการเข้าถึง > เนื้อหาที่พูด > เสียง > ภาษาไทย<br>ถ้าเปิดลิงก์ในแอปอื่น เช่น LINE ให้เปิดใน Chrome หรือ Safari แทน`;
    }, wait + 3000);
  }
  $("btnTestSound").addEventListener("click", testSound);
  // (line 6 round 18, L6-160; line 3 round 18) a warning that could start only late — the level crossing's quiet banner holds it until the
  // truck's back is over the rail (Si Sa Ket going to Surin: the tractor's hairpin left onto Hwy 226 115 m past the rail, "อีก 100 เมตร
  // โค้งซ้ายหักศอก ลดเหลือ 30. เผื่อเลนขวา ~0.5 ม." ended 24-42 m before the turn): when the whole sentence, after its chime, would end less
  // than 60 m before the place at the speed now (line 3's model: 0.35 s + 13 letters a second), it is said without "อีก …", and in its short
  // form where it has one (sayShort: no speed to slow to when the truck is at it already, within 5)
  const LATE = { m: 60, chime: 0.5 };
  const sayDur = t => LATE.chime + 0.35 + sayNorm(t).length / 13;
  function driveSpeech() {
    const c = S.cur;
    if (c && c.ahead <= 0 && c.a.target !== undefined && c.a.target - S.pos > 0.05 && G.mode) {
      const left = (c.a.target - S.pos) * 1000, v = Math.max(G.speed || 0, 10) / 3.6, full = whenText(c, S.pos) + " " + (c.a.say || c.a.title);
      if (left - v * sayDur(full) < LATE.m) return c.a.sayShort && G.speed !== null && G.speed <= (c.a.vT || 0) + 5 ? c.a.sayShort : (c.a.say || c.a.title);
    }
    if (c) return (c.ahead > 0 || (c.a.target !== undefined && c.a.target - S.pos > 0.05) ? whenText(c, S.pos) + " " : "") + (c.a.say || c.a.title);
    const d = S.plan; return "ความเร็วไม่เกิน " + (d ? d.v : vMax());
  }
  // one beep per warning, when it starts; fuel: one beep at each of the last 2 pumps before the tank runs low
  function driveSpeak() {
    if (!G.mode || G.off || G.pending) return;
    const now = Date.now(), c = S.cur;
    // (v4.11) a quiet banner (a level crossing: user, answer 2 "ข") is never spoken nor beeped
    if (c && c.ahead === 0 && c.a.level !== "ok" && !c.a.quiet) {
      const a = c.a;
      if (/^f/.test(a.id)) {
        if (!G.spoken.has(a.id) && G.fuelAnn < 2) { G.spoken.add(a.id); G.fuelAnn++; say(driveSpeech(), false, a.level); return; }
      } else if (a.beep) { // (v4.58) a weigh station: one beep, no voice (none muted)
        if (!G.spoken.has(a.id) && !G.speaking) { G.spoken.add(a.id); if (!G.mute) { (G.log = G.log || []).push("beep:" + a.title); chime("info"); } return; }
      } else if (!G.spoken.has(a.id)) { G.spoken.add(a.id); say(driveSpeech(), false, a.level, true); return; }
    }
    const d = S.plan, rec = recSpeed(), cap = capV(), stepping = !!(d && (d.ramp || d.ease || d.fresh));
    // (v4.58) the driver's own top speed: where the sign is at it, "ช้าลง" over it by more than 3 (+5 for a speed from positions)
    const tol = (cap && rec && rec >= cap && !stepping ? CAP_TOL : stepping ? 10 : 5) + (G.spdPos ? 5 : 0); // stepping down (a descent, a town, a bend), the first 100 m of a climb's crawl: +10 · (v4.12, L6-88) a speed from positions: +5
    const stale = G.mode === "gps" && (!G.fixAt || now - G.fixAt > 10000); // GPS lost: the last speed is old, so no "ช้าลง" on it (L6-37)
    // (v4.58, user 12 Nov 2026 08:46) reaching the driver's own top speed: one beep (not while a sentence is being said: it waits; none muted);
    // again only after the truck has been 3 under it
    if (cap && G.speed !== null && !stale) {
      if (G.speed < cap - CAP_TOL) G.capBeep = false;
      else if (G.speed >= cap && !G.capBeep && !G.speaking) { G.capBeep = true; if (!G.mute) { (G.log = G.log || []).push("beep:cap " + cap); chime("info"); } }
    }
    // v4.10 (line 3 round 7, P15): where the sign is a junction turn's, "ช้าลง" only for a truck not slowing at all (25 over the sign) or,
    // in the last 50 m, 10 over the turn's own speed (the lights are there; drivers following the sign heard it 52 times on 7 routes)
    const jc = d && d.jn ? CURVES.find(c => c.jn && S.pos <= c.t1 && c.t0 - S.pos <= 0.05) : null;
    // v4.11 (line 3 round 8, P22): stepping down (a town, a 2 % descent, a bend, the crawl ahead) a truck that, slowing as it has over the
    // last 4 s, gets to the step's end speed + 5 where the step ends is on its way: no "ช้าลง" (at a 2 % descent's start, to[2], + what it
    // loses in 4 s more at that slowing — the "ช้าลง" rule there needs 4 s over 60/70 + 5). The sign, the plan and the warnings are as before
    const onTrack = () => { const to = d && (d.ease || d.ramp) && d.to, h = G.sh || []; if (!to || G.speed === null) return false;
      // (v4.13, line 6 round 8, L6-94) the most slowing over 2.5-4.5 s back: a driver who began to brake 2.5 s after the sign came down is on
      // his way (the speed 4 s back was from before he braked: a tractor at the Korat U-turn heard "ช้าลง" 45 -> 30)
      const os = h.filter(x => now - x[0] >= 2500 && now - x[0] <= 4500); if (!os.length) return false;
      const a = Math.max(...os.map(o => (o[1] - G.speed) / 3.6 / ((now - o[0]) / 1000))), m = (to[1] - S.pos) * 1000;
      return a > 0.05 && m > 0 && (G.speed / 3.6) ** 2 - 2 * a * m <= ((to[0] + 5 + (to[2] ? a * 4 * 3.6 : 0)) / 3.6) ** 2; };
    // (v4.17, L4-09 · user 22 Oct 10:37 answer 12 "ข") under the road-type ceiling alone (55 towing outside a town on a road without two lanes
    // each way and a median) the sign shows it, but "ช้าลง" keeps to the ceiling before (65 / 90)
    // (v4.18, P53/P60) where the sign is held lower for the sign only, "ช้าลง" keeps to the sign as it was (v0): no new "ช้าลง" from them
    const recV = d && d.rcap ? Math.max(rec, vMax()) : d && d.held ? Math.max(rec, d.v0) : rec;
    const fast = G.speed !== null && !!rec && (d && d.jn ? G.speed > rec + 25 || (!!jc && G.speed > cSpeed(jc) + 10) : G.speed > recV + tol) && !onTrack();
    // (v4.11, line 6 round 7, L6-83) nothing is said while the truck is over a level crossing: from 30 m before the rail until its back is
    // over it (the crossing's banner up to its end)
    const onRail = ALERTS.some(a => /^rx/.test(a.id) && S.pos >= a.target - 0.03 && S.pos <= a.until);
    if (!stale && fast && !onRail) {
      if (!G.overSince) G.overSince = now;
      // "slow down" never cuts a sentence: it waits until 4 s after the last one ended (v3.1, line 6 L6-23); v4.6 (line 6 L6-55): nor while
      // the yellow "อีก X" of a warning not yet said is up, since that warning says "ลดความเร็ว" in a moment (a slow driver heard "ช้าลง" and
      // 0.8 s later "อีก 300 เมตร โค้งอันตราย …")
      const soon = c && c.ahead > 0 && c.a.level !== "ok" && !c.a.quiet && !c.a.beep && !G.spoken.has(c.a.id);
      if (now - G.overSince >= (G.mode === "demo" ? 1500 : G.spdPos ? 6000 : 4000) && now - G.lastOver >= 60000 && !G.speaking && now - G.lastSpokeEnd >= 4000 && !soon) { G.lastOver = now; say("ช้าลง ความเร็วแนะนำไม่เกิน " + rec, false, "danger"); }
    } else G.overSince = 0;
    if (!G.arrived && S.pos >= endT() - 0.3) { G.arrived = true; G.arrivedAt = endT(); } // quiet (v2.8): the sign at the bottom shows 0 km
    // drove on past the destination: the next waypoint ahead becomes the destination (destD), and it is announced when reached
    if (G.arrived && G.arrivedAt !== undefined && endT() > G.arrivedAt + 0.5) { G.arrived = false; G.arrivedAt = undefined; buildTime(); renderTrip(); buildPOIs(); }
  }

  // ---------- hours at the wheel: a reminder to rest (user, round 1) ----------
  // Land Transport Act s.103 bis as the Department of Land Transport explained it (news, 14 Jan 2026 — line 4, round 2): at most 4 hours
  // of continuous driving, then a break of at least 30 minutes. The app counts the time the truck moves while it is open, plus what the
  // driver says was driven before; 30 minutes standing still (or the app closed that long) is the break. At 3.5 hours it says to look for
  // a place to stop (the app's own advice, so the stop comes before the limit); at 4 hours, to stop. Never over a danger stretch: those
  // warnings rank higher and the rest warning waits until they are over.
  const DRV = Object.assign({ cont: 0, at: 0, still: 0 }, readJSON("drv", {}));
  const REST = { soon: 3.5 * 3600e3, max: 4 * 3600e3, brk: 30 * 60e3 };
  const saveDRV = () => store.set("drv", JSON.stringify(DRV));
  function drvFresh(now) { if (now - (DRV.at || 0) >= REST.brk) { DRV.cont = 0; DRV.still = 0; G.restAt = {}; } }
  drvFresh(Date.now());
  G.restAt = {};
  function tickDrive() {
    const now = Date.now();
    if (G.mode !== "gps") return;
    const dt = Math.min(10000, Math.max(0, now - (DRV.at || now)));
    // (line 3 round 16 P68) on a steep stretch's crawl (the plan 5–10 / 5–30) 3 km/h counts as driving: under 8 km/h down Pu Thon from the
    // check-in stop (44 min at 7.5 km/h, 66 at 5) or Huai Tong at 5 (41 min) the crawl was taken for the 30-minute break and the 4 hours started
    // again, and a shorter crawl was not counted at all (the harness's driver at 7.5 on v4.17's Hwy 12 crawls never heard "ใกล้ครบสี่ชั่วโมง" on a
    // 5.6-hour trip). The GPS's own speed only (a speed worked out from positions, L6-88, can read a few km/h on a parked phone — at the Pu Thon
    // check-in stop, where the checklist says to rest) and 8 everywhere else, as before
    const moving = G.speed !== null && (G.speed >= 8 || (G.speed >= 3 && !G.spdPos && !!S.plan && S.plan.kind === "tier")) && G.fixAt && now - G.fixAt < 5000;
    if (moving) { DRV.cont += dt; DRV.still = 0; } else { DRV.still += dt; if (DRV.still >= REST.brk) { DRV.cont = 0; G.restAt = {}; } }
    DRV.at = now; saveDRV();
    if (DRV.cont >= REST.soon && G.restAt.soon === undefined) G.restAt.soon = S.pos;
    if (DRV.cont >= REST.max && G.restAt.max === undefined) G.restAt.max = S.pos;
  }
  function nextStop(t) {
    return STA.filter(s => (s.kind === "rest" || s.kind === "fuel") && onRoute(s) && stSide(s) === "L").map(s => ({ s, t: stT(s) })).filter(o => o.t > t + 0.2).sort((a, b) => a.t - b.t)[0] || null;
  }
  extraAlerts = t => {
    const A = [], k = G.restAt.max !== undefined ? "max" : G.restAt.soon !== undefined ? "soon" : null;
    if (!k || G.mode !== "gps") return A;
    // (line 6 round 20, L6-182) the stop's name without its bracket: the next stop is always on the left, "(ขาออก)" told nothing and took the
    // step to two lines at 360 px ("ที่จอดถัดไป จุดจอดพักรถบรรทุก อุบลราชธานี (ขาออก) อีก 21 กม.")
    const at = G.restAt[k], o = nextStop(t), where = o ? "ที่จอดถัดไป " + shortName(o.s) + " อีก " + distText(o.t - t) : null;
    // park at a rest stop or a pump, not on the roadside; drowsy: stop now; a short nap beats coffee; napping in the cab: air off,
    // windows down a little (Department of Disease Control 23 Dec 2024 · Georgia CDL 2.23 — line 3, round 2) · 10 h a day (labour law, line 4)
    if (k === "soon") A.push({ id: "rest-soon", at, until: at + 3, level: "info", icon: "rest", title: "ใกล้ครบ 4 ชม. หาที่พัก", head: "ใกล้ครบ 4 ชม.", line: "จอดที่จุดพักหรือปั๊ม ไม่จอดข้างทาง",
      steps: ["ขับติดกันไม่เกิน 4 ชม. พักอย่างน้อย 30 นาที", "รวมทั้งวันขับไม่เกิน 10 ชม.", "ง่วงเมื่อไร จอดพักทันที อย่าฝืน", "งีบสั้นๆ ดีกว่าพึ่งกาแฟ", "งีบในรถ ปิดแอร์ ลดกระจกเล็กน้อย", where].filter(Boolean),
      say: "ใกล้ครบสี่ชั่วโมง แวะพักที่จุดพักหรือปั๊มข้างหน้า" });
    else A.push({ id: "rest-max", at, until: at + 3, level: "warn", icon: "rest", title: "ขับครบ 4 ชม. พักก่อน", head: "ขับครบ 4 ชม.", line: "จอดพักอย่างน้อย 30 นาที",
      steps: ["จอดที่จุดพักหรือปั๊ม ไม่จอดข้างทาง", "พัก 30 นาที แล้วขับต่อได้อีก 4 ชม.", "รวมทั้งวันขับไม่เกิน 10 ชม.", "ง่วงเมื่อไร จอดพักทันที อย่าฝืน", where].filter(Boolean),
      say: "ขับครบสี่ชั่วโมงแล้ว จอดพักอย่างน้อยสามสิบนาที" });
    return A;
  };
  function renderDrove() { const h = Math.min(3, Math.floor(DRV.cont / 3600e3)); document.querySelectorAll("[data-drove]").forEach(b => b.setAttribute("aria-pressed", String(+b.dataset.drove === h))); }
  document.querySelectorAll("[data-drove]").forEach(b => b.addEventListener("click", () => {
    DRV.cont = +b.dataset.drove * 3600e3; DRV.at = Date.now(); DRV.still = 0; G.restAt = {}; saveDRV(); renderDrove();
  }));

  // ---------- screen on ----------
  async function keepAwake() {
    try {
      if ("wakeLock" in navigator && document.visibilityState === "visible" && !G.wake) {
        G.wake = await navigator.wakeLock.request("screen");
        G.wake.addEventListener("release", () => { G.wake = null; noteWake(); });
      }
    } catch (e) { G.wake = null; }
    noteWake();
  }
  function releaseWake() { const w = G.wake; G.wake = null; try { if (w) w.release(); } catch (e) { /* already released */ } }
  function setNote(msg, bad) { const n = $("dvNote"); n.hidden = !msg; n.textContent = msg || ""; n.className = bad ? "err" : "note"; }
  function noteWake() { if (G.mode && !G.wake) setNote("โทรศัพท์นี้กันจอดับเองไม่ได้ ตั้งเวลาล็อกหน้าจอเป็น ไม่ล็อก ระหว่างขับ", true); else if (G.mode) setNote(""); }
  document.addEventListener("visibilitychange", () => { if (document.visibilityState === "visible") { if (G.mode) keepAwake(); renderHud(); wake(); } });

  // ---------- start / stop ----------
  function resetDrive() {
    Object.assign(G, { everOn: false, capBeep: false, swN: 0, swCand: null, swPrev: null, fixAt: 0, acc: null, speed: null, off: false, pending: false, offN: 0, offDist: 0, dirN: 0, lastD: null, lastFix: null, overSince: 0, lastOver: 0, arrived: false, err: null, demoOverOn: false, demoOverDone: false, sp8: [], spdPos: false, rxHold: null, rej: null });
    G.spoken = new Set(); G.spokenAt = {}; G.fuelAnn = 0; G.fuelNear = false; G.stillSince = 0; G.lostSaid = false; G.restShown = false; G.afterShown = false; G.dr = null; G.lastMile = false; G.offRoad = null; G.arriveShown = false; ODO.t = null;
    G.coastDone = new Set(); G.coastKey = null; G.coastDown = false; G.coastSaid = 0; G.tailOff = null; G.ptSaid = {}; // (v4.49) the lights advised on this trip setMoving(false); setHelpOk(false);
  }
  function runUi() {
    const on = !!G.mode;
    document.body.classList.toggle("driving", on);
    $("btnStart").hidden = on; $("btnStop").hidden = !on; $("btnMute").hidden = !on; $("btnList").hidden = !on;
    $("btnMute").innerHTML = G.mute ? ICON.mute : ICON.sound;
    $("btnMute").setAttribute("aria-pressed", String(G.mute)); $("btnMute").setAttribute("aria-label", G.mute ? "เปิดเสียงเตือน" : "ปิดเสียงเตือน");
    if (on) closeSheet();
    if (!on) setNote("");
    requestAnimationFrame(sizeView);
  }
  function startGps() {
    if (PREVIEW) { showToast("หน้านี้เป็นตัวอย่าง ใช้ GPS ไม่ได้ ลองกด ทดลองขับ"); return; }
    if (!window.isSecureContext || !("geolocation" in navigator)) { setNote("ต้องเปิดแอปจากลิงก์ https ถึงจะใช้ GPS ได้", true); return; }
    stopDrive(true); resetDrive(); G.mode = "gps"; unmuteForTrip();
    drvFresh(Date.now()); DRV.at = Date.now(); saveDRV(); // hours at the wheel count from here (plus what the driver chose on the trip card)
    unlockSound(); say("เริ่มนำทาง ไป" + endSay(), false, "info"); checkVoice(G.mute); // sound has to start from this tap
    keepAwake();
    try { G.watch = navigator.geolocation.watchPosition(onFix, onGeoErr, { enableHighAccuracy: true, maximumAge: 1000, timeout: 30000 }); } catch (e) { onGeoErr({ code: 2 }); }
    runUi(); window.scrollTo(0, 0); renderHud(); wake();
  }
  function onGeoErr(e) {
    if (e && e.code === 1) {
      stopDrive(true);
      setNote("แอปยังไม่ได้รับอนุญาตให้ใช้ตำแหน่ง · iPhone: ตั้งค่า > ความเป็นส่วนตัว > บริการหาตำแหน่ง > เว็บไซต์ Safari เลือก ขณะใช้แอป · Android: กดค้างที่ไอคอน รู้ทาง > ข้อมูลแอป > สิทธิ์ > ตำแหน่ง > อนุญาต", true);
      return;
    }
    G.err = e && e.code === 3 ? "รอสัญญาณ GPS…" : "ยังหา GPS ไม่เจอ";
    renderHud();
  }
  function stopDrive(silent) {
    if (G.watch !== null) { try { navigator.geolocation.clearWatch(G.watch); } catch (e) { /* ignore */ } G.watch = null; }
    if (G.timer) { clearInterval(G.timer); G.timer = null; }
    const was = G.mode; G.mode = null; G.speed = null; G.off = false; G.pending = false; G.dr = null; setMoving(false); setHelpOk(false);
    coastShow(false); if (TRK.rp && TRK.rp.builtin) rpEnd(); if (typeof trkBar === "function") trkBar();
    if (was === "gps") saveFK(); // (L8-03)
    releaseWake();
    if (!silent) { try { speechSynthesis.cancel(); } catch (e) { /* no speech */ } }
    G.sayQ = []; G.speaking = null; sayId++; clearTimeout(speakT); clearTimeout(guardT);
    runUi(); if (was) { V.t = S.pos; renderHud(); renderUpcoming(); renderTrip(); }
  }
  // demo: made-up GPS fixes along the road so every warning can be seen and heard without driving
  function startDemo() {
    stopDrive(true); resetDrive(); G.mode = "demo"; unmuteForTrip();
    if (S.pos >= endT() - 0.5) setPos(0);
    G.demoT = S.pos; G.demoLast = performance.now();
    unlockSound(); say("เริ่มจำลองการขับ ไป" + endSay(), false, "info"); checkVoice(G.mute);
    keepAwake();
    G.timer = setInterval(demoTick, 250);
    runUi(); window.scrollTo(0, 0); demoTick(); wake();
  }
  function demoTick() {
    const now = performance.now(), dt = Math.min(1, (now - G.demoLast) / 1000); G.demoLast = now;
    const p = planAt(G.demoT);
    let v = p.kind === "tier" ? (p.lo + p.hi) / 2 : p.v * 0.95;
    const steepDown = p.kind === "tier" && p.run.sign < 0 && p.run.tier === "steep";
    // show the slow-down warning once: too fast on the steep descent at a quiet moment ("ช้าลง" never cuts a sentence and waits 4 s
    // after one, v3.1 L6-23), until it has been said (at most 6 s). The demo moves on at the planned speed meanwhile
    let over = false;
    if (steepDown && !G.demoOverDone && G.demoT >= p.run.t0 + 0.2) {
      const ms = Date.now();
      if (!G.demoOverOn && !G.speaking && ms - G.lastSpokeEnd >= 4000) G.demoOverOn = ms;
      if (G.demoOverOn && ms - G.demoOverOn < 6000 && !(G.lastOver > G.demoOverOn && ms - G.lastOver > 1500)) over = true;
      else if (G.demoOverOn) { G.demoOverOn = false; G.demoOverDone = true; }
    } else if (G.demoOverOn) { G.demoOverOn = false; G.demoOverDone = true; }
    v = Math.max(3, v + Math.sin(now / 1700) * 1.2);
    G.demoT = Math.min(endT(), G.demoT + Math.max(0.06, v * DEMO_X / 3600) * dt);
    const q = posAt(sd(G.demoT)), vs = over ? p.hi + 9 : v;
    onFix({ coords: { latitude: q[0], longitude: q[1], accuracy: 5, speed: vs / 3.6, heading: (q[2] + (S.dir === "N" ? 180 : 0)) % 360 }, timestamp: Date.now() });
    if (G.demoT >= endT()) { clearInterval(G.timer); G.timer = null; setTimeout(() => { if (G.mode === "demo" && !G.timer) stopDrive(true); }, 5000); }
  }
  // sound is on at the start of every trip: a mute left over from the last trip must not silence the warnings on this one
  function unmuteForTrip() { G.mute = false; store.set("mute", "0"); }
  $("btnStart").addEventListener("click", () => PREVIEW ? startDemo() : startGps());
  $("btnDemo").addEventListener("click", startDemo);
  // stop needs a 1-second hold, so a bump on a mountain road cannot end the guidance (and the warnings) by accident
  (() => {
    const b = $("btnStop"); let tmr = 0;
    const cancel = () => { clearTimeout(tmr); tmr = 0; b.classList.remove("holding"); };
    b.addEventListener("pointerdown", e => { e.preventDefault(); cancel(); b.classList.add("holding"); tmr = setTimeout(() => { cancel(); stopDrive(false); }, 1000); });
    ["pointerup", "pointerleave", "pointercancel"].forEach(k => b.addEventListener(k, () => { if (tmr) { cancel(); showToast("กดค้างไว้ 1 วินาทีเพื่อหยุดนำทาง"); } }));
    b.addEventListener("contextmenu", e => e.preventDefault());
    b.addEventListener("keydown", e => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); stopDrive(false); } });
  })();
  $("btnMute").addEventListener("click", () => { unlockSound(); G.mute = !G.mute; store.set("mute", G.mute ? "1" : "0"); if (G.mute) { try { speechSynthesis.cancel(); } catch (e) { /* no speech */ } G.sayQ = []; G.speaking = null; sayId++; clearTimeout(speakT); clearTimeout(guardT); } runUi(); });
  setInterval(() => {
    if (G.mode !== "gps") return;
    tickDrive(); updateMoving(); renderHud();
    const lost = G.fixAt && Date.now() - G.fixAt > 10000;
    if (lost && !G.lostSaid) { G.lostSaid = true; say("ไม่มีสัญญาณ GPS", true, "warn"); } else if (!lost) G.lostSaid = false;
  }, 3000);
  // GPS lost (no fix for 10 s: a cutting, trees, a phone that rests its GPS): the position goes on at the last speed, at most the sign + 10,
  // for at most 60 s or 1.5 km from the last fix, so a warning ahead still comes on time (line 6 L6-37, user 17 Oct 23:49 "4.yes").
  // The km post shows "~" meanwhile. Not when off the route or slower than 15 km/h. If the truck slowed down meanwhile the warning comes
  // a little early, which is the safe side. The next real fix takes over (onFix)
  const DR = { s: 60, km: 1.5, minV: 15 };
  function deadReckon() {
    if (G.mode !== "gps" || !G.fixAt) return;
    const now = Date.now();
    if (now - G.fixAt <= 10000) return;
    if (!G.dr) {
      if (G.off || G.pending || G.speed === null || G.speed < DR.minV) return;
      G.dr = { t: S.pos, at: G.fixAt, v: Math.min(G.speed, (recSpeed() || 60) + 10) };
    }
    const s = Math.min(DR.s, (now - G.dr.at) / 1000), t = G.dr.t + Math.min(DR.km, G.dr.v * s / 3600);
    if (t > S.pos + 0.004) { setPos(t); driveSpeak(); }
  }
  setInterval(deadReckon, 1000);

  // ---------- install ----------
  let deferredPrompt = null;
  const isStandalone = () => { try { return matchMedia("(display-mode: standalone)").matches || navigator.standalone === true; } catch (e) { return false; } };
  const isIOS = /iPhone|iPad|iPod/i.test(navigator.userAgent) || (navigator.platform === "MacIntel" && navigator.maxTouchPoints > 1);
  window.addEventListener("beforeinstallprompt", e => { e.preventDefault(); deferredPrompt = e; renderInstall(); });
  window.addEventListener("appinstalled", () => { deferredPrompt = null; renderInstall(); showToast("ติดตั้งแล้ว เปิดจากไอคอน รู้ทาง ได้เลย"); });
  async function doInstall() {
    if (!deferredPrompt) { showTab("car"); $("hInstall").scrollIntoView({ block: "start" }); return; }
    deferredPrompt.prompt(); try { await deferredPrompt.userChoice; } catch (e) { /* dismissed */ }
    deferredPrompt = null; renderInstall();
  }
  function renderInstall() {
    const box = $("installBox"), ban = $("dvInstall");
    if (PREVIEW) { box.innerHTML = `<p>หน้านี้เป็นตัวอย่างบนเว็บ ใช้ GPS และติดตั้งไม่ได้ เปิดลิงก์ของแอปจริงในโทรศัพท์แล้วติดตั้งจากตรงนั้น</p>`; ban.hidden = true; return; }
    if (isStandalone()) { box.innerHTML = `<p><b>ติดตั้งแล้ว</b> เปิดจากไอคอน รู้ทาง บนหน้าจอได้เลย</p>`; ban.hidden = true; return; }
    ban.hidden = false;
    if (deferredPrompt) box.innerHTML = `<button class="btn primary big" type="button" data-act="install">ติดตั้งแอปลงหน้าจอ</button>`;
    else if (isIOS) box.innerHTML = `<ol class="steps"><li>เปิดหน้านี้ใน Safari</li><li>กดปุ่มแชร์ (สี่เหลี่ยมมีลูกศรชี้ขึ้น)</li><li>เลือก "เพิ่มไปยังหน้าจอโฮม"</li></ol><p class="note">กันจอดับได้บน iOS 18.4 ขึ้นไป</p>`;
    else box.innerHTML = `<ol class="steps"><li>เปิดหน้านี้ใน Chrome</li><li>กดเมนู ⋮ มุมขวาบน</li><li>เลือก "ติดตั้งแอป" หรือ "เพิ่มลงในหน้าจอหลัก"</li></ol>`;
  }
  document.addEventListener("click", e => {
    const b = e.target.closest("[data-act]"); if (!b) return;
    if (b.dataset.act === "install") doInstall();
    else if (b.dataset.act === "reload") { if (!G.mode) location.reload(); else showToast("หยุดขับก่อน แล้วค่อยโหลดใหม่"); }
  });

  // ---------- offline ----------
  function initSW() {
    const st = $("offState");
    if (PREVIEW || !("serviceWorker" in navigator) || !window.isSecureContext) { st.textContent = PREVIEW ? "" : "เบราว์เซอร์นี้เก็บแอปไว้ใช้ตอนไม่มีเน็ตไม่ได้"; return; }
    let had = !!navigator.serviceWorker.controller;
    navigator.serviceWorker.addEventListener("controllerchange", () => { if (had) $("updBox").hidden = false; had = true; });
    navigator.serviceWorker.register("sw.js").catch(() => { st.textContent = "เก็บแอปไว้ใช้ออฟไลน์ไม่สำเร็จ ลองเปิดใหม่ตอนมีเน็ต"; });
    navigator.serviceWorker.ready.then(() => { st.textContent = "ใช้ได้ตอนไม่มีเน็ต"; });
  }

  // ---------- change the route in place (v4.4) ----------
  // A reload would stop the GPS and the voice (a phone lets a page speak only after a tap), so the new line is worked out here: the
  // network part (RT_NET.build) and everything the app keeps from it (initRoute); the truck is placed on the new line; the fuel stays
  // (v4.58, user 12 Nov 2026 09:58 the มีโชค yard's pin) a route that starts at a place on its first edge (NET_ROUTE.start: a place to deliver
  // to, src/build2.py "start"): going out the trip starts there unless a GPS fix or the driver puts the truck elsewhere; coming back it ends
  // there unless another place is set for that way
  function routeStart(o) {
    const id = NET_ROUTE.start, sp = id && (POIS || []).find(p => p.id === id); if (!sp) return;
    if (S.dir === "S" && o && !o.ll && !o.edge && !o.t && sp.S) { S.pos = Math.round(clampD(td(sp.S.d)) * 100) / 100; V.t = S.pos; }
    if (S.dir === "N" && sp.N && !store.get("destPN", "")) setDestPoi(id);
  }
  function applyRoute(R, opt) {
    const o = opt || {}, left = leftAt(S.pos);
    RT_NET.build(R, o.dir === "N" ? "N" : "S"); initRoute(); // (P21) the leg
    if (R.plan) store.set("route", ""); else { store.set("route", R.id); store.set("path", ""); }
    S.dir = o.dir || "S"; store.set("dir", S.dir);
    if (o.keepDest !== true) ["destS", "destN", "destPS", "destPN"].forEach(k => store.set(k, ""));
    let t = o.t || 0;
    if (o.ll) { const pr = project(o.ll[0], o.ll[1]); if (pr && pr.dist < 1000) t = td(pr.d); }
    if (o.edge) { const d = RT_NET.fromEdge(o.edge); if (d !== null) t = td(d); } // (P21) the same place of its section on the other leg (else where o.ll projects)
    S.pos = Math.round(clampD(t) * 100) / 100; V.t = S.pos; V.lastDraw = 0; S.lastList = -9;
    routeStart(o);
    // a planned way is kept with where the trip starts on it (v4.6, line 6 L6-59: opened again, the card told the whole first road,
    // 284 km and 6 hours for a trip of 33 km)
    // (line 6 round 30: with the pieces of the cuts that keep an id, NET.splitK — read back by src/net.js unkeep)
    if (R.plan) store.set("path", JSON.stringify(Object.assign({}, R, { at: S.pos }, NET.splitK ? { sk: NET.splitK } : {})));
    // (v4.14, line 6 L6-103) no cap at 1 (as setDir, setLoad, setLevelNow): the level at the route's start is only a reference for what is
    // left now — capped, turning round on a route with legs (P21: setDir builds the other leg here) left a full tank at 74-93 % of it
    buildCurves(); buildRuns(); buildFuelUse(); FS.lv = Math.max(0, (left + useBetween(0, S.pos)) / tankSize()); saveFS();
    Object.assign(G, { off: false, pending: false, offN: 0, dirN: 0, lastD: null, lastMile: false, offRoad: null, dr: null, arrived: false, swN: 0, swCand: null, swPrev: null });
    G.spoken.clear(); G.spokenAt = {};
    rebuild();
  }

  // ---------- start up ----------
  function rebuild() {
    buildCurves(); buildRuns(); buildFuelUse(); ALERTS = buildAlerts(); buildPOIs(); applyTheme();
    $("routeTitle").textContent = goText();
    buildTime(); renderHud(); renderTrip(); renderUpcoming(); renderStations(); renderInc(); renderCar(); drawView(); renderRoute();
  }
  setPalette();
  try { matchMedia("(prefers-color-scheme: light)").addEventListener("change", () => { setPalette(); drawView(); }); } catch (e) { /* old browser */ }
  V.cv = $("view"); V.ctx = V.cv.getContext("2d");
  if (NET_ROUTE.plan && NET_ROUTE.at > 0 && S.dir === "S") { S.pos = Math.round(clampD(NET_ROUTE.at) * 100) / 100; V.t = S.pos; } // where the planned trip starts (L6-59)
  V.font = getComputedStyle(document.body).getPropertyValue("--font-body") || "sans-serif";
  // Department of Highways data: facts and counts per stretch, source named, no personal data, not an official app (line 4, round 3)
  $("sources").innerHTML = `<span>เส้นถนน ปั๊ม และไฟจราจร <a href="https://www.openstreetmap.org/copyright" target="_blank" rel="noopener">© ผู้ร่วมสร้าง OpenStreetMap</a> · จากกรมทางหลวง (ข้อมูลปี 2567–2568 · อุบัติเหตุ 2562–2569 · ดึงเมื่อ ต.ค. 2569 จาก opendata.doh.go.th และระบบ OneMap): หลักกิโลเมตร จุดจอดพักรถบรรทุก จุดพักริมทาง ไฟจราจรบางแยก ชื่อจุดตัดทางรถไฟ จำนวนช่องจราจรและเกาะกลาง และจำนวนอุบัติเหตุต่อช่วงถนนที่แอปนับเอง ไม่มีข้อมูลส่วนบุคคล · แอปนี้ไม่ใช่ของกรมทางหลวง และกรมทางหลวงไม่ได้รับรอง · ความสูง SRTM ผ่าน AWS Terrain Tiles · ข่าวอุบัติเหตุจากสื่อไทย (ลิงก์อยู่ในแต่ละข่าว) · ขนาดถังจากสเปกผู้ผลิต (ลิงก์ในหน้ารถ)</span>`;
  sigLogLine(); { const dt = $("sigLogLine") && $("sigLogLine").closest("details"); if (dt) dt.addEventListener("toggle", () => { if (dt.open) sigLogLine(); }); }
  rebuild();
  showTab(store.get("tab", "drive"));
  $("appVer").textContent = APP_VERSION; $("dataAsof").textContent = " · ข้อมูลถนน ณ 7 พ.ย. 2569"; // (v4.53 "จ.": how new the roads' data is, as the reviews of other apps ask; #appVer stays the bare version: the light log's "v")
  { const el = $("sources"); if (el) el.insertAdjacentHTML("afterbegin", "<b>ข้อมูลถนนในรุ่นนี้ ณ 7 พ.ย. 2569</b> (OpenStreetMap ถึง 5 พ.ย. 2569 · กรมทางหลวง ดึง ต.ค.–พ.ย. 2569 · อุบัติเหตุ 2562–2569) · ถนนเปลี่ยนเร็วกว่าแอป ใช้คู่กับป้ายจริง<br>"); }
  if (PREVIEW) { $("goLabel").textContent = "ทดลองขับ"; $("btnDemo").hidden = true; $("previewNote").hidden = false; }
  runUi(); renderInstall(); initSW(); renderVoicePref(); renderDrove();
  // first run (and not set up in an earlier version): the setup questions
  if (store.get("onboarded") !== "1" && store.get("vid") === undefined) wizOpen();
  window.addEventListener("resize", () => { sizeView(); refitBanner(); });
  if (document.fonts && document.fonts.ready) document.fonts.ready.then(() => { drawView(); });
  window.__rt = { S, G, V, applyRoute, quietSwitch, get NET_ROUTE() { return NET_ROUTE; }, get L() { return L; }, get STA() { return STA; }, get WGH() { return WGH; }, MECH: MECHS, MOVE, DR, deadReckon, netRoadAt, arriveSheet, RUNS: () => RUNS, CURVES: () => CURVES, get POIS() { return POIS; }, destPoi, setDestPoi, afterDest, endName, get HOTSPOTS() { return hotspots(); }, get HOTSPOTS_BY() { return HOTSPOTS_BY; }, updateMoving, rampAhead, restChecklist, checklistSheet, afterSheet, afterRun, wizOpen, stSide, DRV, REST, tickDrive, get COR() { return COR; }, endT, destD, setDest, kmAt, roadAt, drawView, project, posAt, sd, td, onFix, setPos, fuelPlan, fracNow, currentAlert, planAt, curveSpeed, alerts: () => ALERTS, tankSize, vehH, vehHSet, rateFor, helpSheet, say, sayNorm, whenText, vMax, fuelAlerts, tripNotes, get FK() { return FK; },
    GS: { gsrsGate, GSRS, planAt0, tierStart, elevAtD } }; // (v4.18, line 3 round 15: P62/P63 tests)

  // ---------- the map (v4.28, user 26 Oct 2026 00:36 "อยากได้แบบซูมเข้า ออก เลือกจุดที่จะไปได้โดยไม่ใส่ชื่อได้ไหม แบบเห็นภาพรวมถนนที่มี") ----------
  // Every road the app has, drawn from its own data (no map tiles: it works with no signal), north up. Two fingers (or the + − buttons,
  // or a mouse wheel) zoom, one finger moves it. A tap on a town, a place to deliver to or a fuel station picks it; a tap on a road picks
  // that point of it — a place of its own ("mp", kind X, RT_NET.setMapPt: kept in "rt304_mapPt" until another place is picked from "ไปไหน").
  // The card says the roads and how far, as a row of "ไปไหน"; "ไปที่นี่" works out the way there as a row does (wayTo, goWay)
  const MP = { from: "where", tick: 0, el: null, cv: null, ctx: null, W: 0, H: 0, dpr: 1, cx: 0, cy: 0, s: 0, fit: null, pick: null, o: null, ptr: new Map(), g: null, tap: null, hits: [], raf: 0, C: null };
  const MKY = 110574;
  const llXY = (la, lo) => [lo * NET.kx - NET.o[0], la * MKY - NET.o[1]];
  const xyLL = (x, y) => [(y + NET.o[1]) / MKY, (x + NET.o[0]) / NET.kx];
  const edgeXY = (id, d) => { const P = RT_NET.decode(id); let lo = 1, hi = P.length - 1;
    while (lo < hi) { const m = (lo + hi) >> 1; if (P[m][0] < d) lo = m + 1; else hi = m; }
    const a = P[lo - 1], b = P[lo], f = Math.max(0, Math.min(1, (d - a[0]) / ((b[0] - a[0]) || 1))); return [a[1] + (b[1] - a[1]) * f, a[2] + (b[2] - a[2]) * f]; };
  // (line 6 round 30) a point of a highway number's stretch: on the piece it falls on (r.kp: the pieces of a cut that keeps the id)
  const keptXY = (r, d) => { if (!r.kp) return edgeXY(r.id, d); for (let k = 0; k < r.kp.length - 1; k++) { const L = NET.edges[r.kp[k]].L; if (d <= L) return edgeXY(r.kp[k], d); d -= L; } return edgeXY(r.kp[r.kp.length - 1], d); };
  // (the places to deliver to and the stations have their own spot, off the road; a town is its node or its point on the road)
  let MDATA = null;
  function mapData() {
    if (MDATA) return MDATA;
    const lines = [], nodeXY = {}, deg = {}, LL = {}, WG = [], wseen = {}; let x0 = 1e12, x1 = -1e12, y0 = 1e12, y1 = -1e12;
    Object.keys(NET.edges).forEach(id => { const e = NET.edges[id], P = RT_NET.decode(id); let a = 1e12, b = -1e12, c = 1e12, d = -1e12;
      P.forEach(q => { if (q[1] < a) a = q[1]; if (q[1] > b) b = q[1]; if (q[2] < c) c = q[2]; if (q[2] > d) d = q[2]; });
      x0 = Math.min(x0, a); x1 = Math.max(x1, b); y0 = Math.min(y0, c); y1 = Math.max(y1, d);
      lines.push({ id, P, bb: [a, c, b, d], hw: (e.roads || []).some(r => isNum(r.ref)), mj: (e.roads || []).some(r => isNum(r.ref) && String(r.ref).length <= 3) });
      if (!nodeXY[e.from]) nodeXY[e.from] = [P[0][1], P[0][2]];
      if (!nodeXY[e.to]) nodeXY[e.to] = [P[P.length - 1][1], P[P.length - 1][2]];
      deg[e.from] = (deg[e.from] || 0) + 1; deg[e.to] = (deg[e.to] || 0) + 1;
      (e.dests || []).concat(RT_NET.pumps(id)).forEach(x => { if (isFinite(x.lat) && isFinite(x.lon) && !LL[x.id]) LL[x.id] = llXY(x.lat, x.lon); });
      // (v4.33 draft, line 6 round 29) the Department's weigh stations (tools/net_build.py weigh_for), at the Department's point
      (e.wst || []).forEach(w => { if (!wseen[w.id] && isFinite(w.lat) && isFinite(w.lon)) { wseen[w.id] = 1; WG.push({ w, id, xy: llXY(w.lat, w.lon) }); } }); });
    // the highway numbers: one sign a stretch of one number on a section
    // (line 6 round 30) the pieces of a cut that keeps its first piece's id (NET.splitK: D at Kabin Buri) are one section here, as before the cut
    const KP = {}; Object.values(NET.splitK || {}).forEach(P => P.forEach((id, i) => { KP[id] = i ? null : P; }));
    const refs = []; Object.keys(NET.edges).forEach(id => { if (KP[id] === null) return; const P = KP[id] || [id], rs = []; let off = 0;
      P.forEach((p, k) => { (NET.edges[p].roads || []).forEach((r, q) => { const l = rs[rs.length - 1];
        if (k && !q && l && l.ref === r.ref && Math.abs(l.d1 - (off + r.d0)) < 1e-6) l.d1 = off + r.d1; else rs.push({ d0: off + r.d0, d1: off + r.d1, ref: r.ref }); }); off += NET.edges[p].L; });
      rs.forEach(r => { if (r.d1 - r.d0 > 0.3) refs.push(Object.assign({ id, kp: KP[id] || null }, r)); }); });
    return (MDATA = { lines, nodeXY, deg, LL, refs, WG, bb: [x0, y0, x1, y1] });
  }
  // the towns, the places and the stations as rows of "ไปไหน" (netPlaces), each with where it is drawn
  // (v4.69) the regional cities named first on the overview (with the North in, Khon Kaen gave way to the smaller capitals near it)
  const MAPBIG = ["กรุงเทพมหานคร", "เชียงใหม่", "นครราชสีมา", "ขอนแก่น", "อุดรธานี", "อุบลราชธานี", "พิษณุโลก", "นครสวรรค์", "ชลบุรี", "เชียงราย", "ลำปาง"];
  function mapPlaces() {
    const D = mapData(), T = [], P = [];
    netPlaces().forEach(p => {
      if (p.kind === "town") { const at = p.tg.map(g => g.node ? D.nodeXY[g.node] : edgeXY(g.id, g.d)).filter(Boolean); if (!at.length) return;
        const big = p.tg.reduce((m, g) => m + (g.node ? D.deg[g.node] || 0 : 1), 0), cap = (NET.pv || {})[p.n] === p.n.replace(/\s*\(.*$/, "") ? (MAPBIG.includes(p.n) ? 2 : 1) : 0; T.push({ pl: p, at, big, cap }); }
      else if (p.k !== "X") { const xy = D.LL[p.poi]; if (xy) P.push({ pl: p, xy, pump: p.k === "G" }); } });
    T.sort((a, b) => b.cap - a.cap || b.big - a.big);
    return { T, P };
  }
  const mapColors = () => { let light = document.documentElement.dataset.theme === "light";
    if (!document.documentElement.dataset.theme) { try { light = matchMedia("(prefers-color-scheme: light)").matches; } catch (e) { /* dark */ } }
    const cs = getComputedStyle(document.documentElement), v = k => cs.getPropertyValue(k).trim();
    // (v4.51, user 7 Nov 2026 "ทำหน้าแผนที่ให้ดูน่าใช้กว่านี้"): a map's own colours — sea, Thailand, the countries round it, the
    // provinces' borders; the app's roads orange with an edge (as a road map draws highways), the trip in blue (as the 2D road picture)
    return { light, bg: v("--bg") || "#101418", fg: v("--fg") || "#eef1f4", muted: v("--muted") || "#9aa4ae",
      sea: light ? "#cfe2f0" : "#0b1721", land: light ? "#f7f4ec" : "#1b2229", nb: light ? "#e6e2d8" : "#141a20", pvl: light ? "#cbc2ae" : "#323b45", thl: light ? "#9c917a" : "#4a5562",
      pvt: light ? "#988d76" : "#717d89", nbt: light ? "#a39d90" : "#55606b", halo: light ? "#f7f4ec" : "#1b2229",
      road: light ? "#ef9a2e" : "#e0a040", roadE: light ? "#b8691a" : "#5b3e10", street: light ? "#ffffff" : "#8d97a1", streetE: light ? "#a39c8f" : "#2b3238",
      route: light ? "#2f6fe4" : "#5b8def", routeE: light ? "#ffffff" : "#0b1721", meT: light ? "#1f63d6" : "#2f7cf6", shield: v("--sign-blue") || "#1b4f9c", pump: light ? "#127a4a" : "#3fbf7f", poi: light ? "#1b4f9c" : "#7fb0e6", wgh: light ? "#9a5300" : "#f0a43a", me: "#2f7cf6", pick: v("--danger") || "#ff5d50" }; };
  // (v4.51, user 7 Nov 2026 08:51 "หน้าแผนที่อยากให้วาดประเทศไทยทั้งหมดเลย ตรงไหนยังไม่มีเส้นทางก็ว่างไว้ก่อน") the ground under the
  // roads: Thailand, its provinces and the countries round it (src/thmap.js, Natural Earth) — drawn from the app's own data, no signal needed
  let MBASE = null;
  function mapBase() {
    if (MBASE) return MBASE;
    const ring = s => { const out = []; let a = 0, b = 0; s.split(";").forEach(t => { const q = t.split(","); a += +q[0]; b += +q[1]; out.push(llXY(a / 1000, b / 1000)); }); return out; };
    const th = THMAP.th.map(ring); let x0 = 1e12, y0 = 1e12, x1 = -1e12, y1 = -1e12;
    th.forEach(R => R.forEach(p => { x0 = Math.min(x0, p[0]); x1 = Math.max(x1, p[0]); y0 = Math.min(y0, p[1]); y1 = Math.max(y1, p[1]); }));
    const pv = THMAP.pv.map(q => ({ n: q[0], xy: llXY(q[1], q[2]), R: q[3].map(ring) })), nb = THMAP.nb.map(q => ({ n: q[0], xy: q[1] === null ? null : llXY(q[1], q[2]), R: q[3].map(ring) }));
    const sea = [["อ่าวไทย", 10.6, 101.0], ["ทะเลอันดามัน", 9.0, 97.2]].map(q => ({ n: q[0], xy: llXY(q[1], q[2]) }));
    return (MBASE = { th, pv, nb, sea, bb: [x0, y0, x1, y1] });
  }
  const toW = (sx, sy) => [MP.cx + (sx - MP.W / 2) / MP.s, MP.cy - (sy - MP.H / 2) / MP.s];
  const mapTopH = () => { const t = MP.el && MP.el.querySelector(".map-top"); return t ? t.offsetHeight : 60; };
  const mapCardH = () => { const c = MP.el && MP.el.querySelector(".map-card"); return c ? c.offsetHeight + 14 : 120; };
  // (v4.65) Thailand's overview is the limit once it is known (the roads' fit only before): 0.6 of the roads' fit went past it with v4.65's roads
  const sLim = s => Math.max(MP.fitTH ? MP.fitTH.s * 0.85 : MP.fit ? MP.fit.s * 0.6 : 1e-5, Math.min(0.6, s));
  // (v4.51) the map goes as far as Thailand does (and a little round it), not only as far as the app's roads
  const mapBB = () => { const a = mapData().bb, b = mapBase().bb; return [Math.min(a[0], b[0]), Math.min(a[1], b[1]), Math.max(a[2], b[2]), Math.max(a[3], b[3])]; };
  function mapClampC() { const b = mapBB(), mx = (b[2] - b[0]) * 0.08 + MP.W / 2 / MP.s, my = (b[3] - b[1]) * 0.08 + MP.H / 2 / MP.s;
    MP.cx = Math.max(b[0] - mx, Math.min(b[2] + mx, MP.cx)); MP.cy = Math.max(b[1] - my, Math.min(b[3] + my, MP.cy)); }
  function mapFit() {
    // (the room between the top bar, the card and the buttons' column)
    const b = mapData().bb, top = mapTopH() + 30, bot = mapCardH(), h = Math.max(120, MP.H - top - bot), w = Math.max(120, MP.W - 72 - 14), s = Math.min(w * 0.94 / (b[2] - b[0]), h * 0.94 / (b[3] - b[1]));
    MP.s = s; MP.cx = (b[0] + b[2]) / 2 + (MP.W / 2 - (14 + w / 2)) / s; MP.cy = (b[1] + b[3]) / 2 - (MP.H / 2 - (top + h / 2)) / s; MP.fit = { s };
    mapFitTH(true);
  }
  // (v4.54 "ก.") the trip's way (NET_ROUTE) filling the map, from ดูก่อนออก; MP.fit (the roads' fit: the names' zooms) as it is
  function mapFitRoute() {
    const R = typeof NET_ROUTE !== "undefined" ? NET_ROUTE : null; if (!R || !R.segs || !R.segs.length) return;
    if (!MP.fit) mapFit(); const b = [Infinity, Infinity, -Infinity, -Infinity];
    R.segs.forEach(sg => { const E_ = NET.edges[sg.id]; if (!E_) return; const st = Math.max(0.25, E_.L / 60);
      for (let d = 0; d <= E_.L + 1e-9; d += st) { const p = edgeXY(sg.id, Math.min(d, E_.L)); b[0] = Math.min(b[0], p[0]); b[1] = Math.min(b[1], p[1]); b[2] = Math.max(b[2], p[0]); b[3] = Math.max(b[3], p[1]); } });
    if (!(b[2] > b[0]) && !(b[3] > b[1])) return;
    const top = mapTopH() + 30, bot = mapCardH(), h = Math.max(120, MP.H - top - bot), w = Math.max(120, MP.W - 72 - 14), s = sLim(Math.min(w * 0.9 / Math.max(1e-6, b[2] - b[0]), h * 0.9 / Math.max(1e-6, b[3] - b[1])));
    MP.s = s; MP.cx = (b[0] + b[2]) / 2 + (MP.W / 2 - (14 + w / 2)) / s; MP.cy = (b[1] + b[3]) / 2 - (MP.H / 2 - (top + h / 2)) / s; mapClampC();
  }
  // (v4.51) "ทั้งหมด": the whole of Thailand (the roads' own fit stays the zoom the names go by)
  function mapFitTH(only) {
    const b = mapBase().bb, top = mapTopH() + 30, bot = mapCardH(), h = Math.max(120, MP.H - top - bot), w = Math.max(120, MP.W - 72 - 14), s = Math.min(w * 0.96 / (b[2] - b[0]), h * 0.96 / (b[3] - b[1]));
    MP.fitTH = { s }; if (only) return;
    MP.s = s; MP.cx = (b[0] + b[2]) / 2 + (MP.W / 2 - (14 + w / 2)) / s; MP.cy = (b[1] + b[3]) / 2 - (MP.H / 2 - (top + h / 2)) / s;
  }
  function mapZoom(f, sx, sy) { const w = toW(sx, sy); MP.s = sLim(MP.s * f); MP.cx = w[0] - (sx - MP.W / 2) / MP.s; MP.cy = w[1] + (sy - MP.H / 2) / MP.s; mapClampC(); mapReq(); }
  function mapSize() {
    const r = MP.el.getBoundingClientRect(), W = Math.max(1, Math.round(r.width)), H = Math.max(1, Math.round(r.height)), dpr = Math.min(3, window.devicePixelRatio || 1);
    if (W === MP.W && H === MP.H && dpr === MP.dpr) return;
    const w0 = MP.W ? toW(MP.W / 2, MP.H / 2) : null; MP.W = W; MP.H = H; MP.dpr = dpr; MP.cv.width = Math.round(W * dpr); MP.cv.height = Math.round(H * dpr);
    if (w0) { MP.cx = w0[0]; MP.cy = w0[1]; }
  }
  const mapReq = () => { if (!MP.raf) MP.raf = requestAnimationFrame(mapDraw); };
  // (v4.51) the street map under the roads close in (view.js's tiles: OpenStreetMap, online only), north up, faint
  function mapTiles(c, W, H, s, X, Y) {
    const l0 = xyLL(...toW(0, H)), l1 = xyLL(...toW(W, 0)), lat = (l0[0] + l1[0]) / 2, z = Math.max(5, Math.min(18, Math.round(Math.log2(s * 156543.03 * Math.cos(lat * Math.PI / 180)) + 0.2)));
    const tx0 = Math.floor(mx(l0[1], z)), tx1 = Math.floor(mx(l1[1], z)), ty0 = Math.floor(my(l1[0], z)), ty1 = Math.floor(my(l0[0], z));
    if ((tx1 - tx0 + 1) * (ty1 - ty0 + 1) > 48) return 0;
    let n = 0; c.save(); c.globalAlpha = 0.88; if ("filter" in c) c.filter = MP.C.light ? "grayscale(0.6) brightness(1.03)" : "grayscale(0.6) invert(1) hue-rotate(180deg) brightness(0.75)";
    for (let ty = ty0; ty <= ty1; ty++) for (let tx = tx0; tx <= tx1; tx++) {
      let e = tileGet(z, tx, ty, true), sx = 0, sy = 0, sw = 256;
      if (!e || !e.ok) { const p = tileGet(z - 1, tx >> 1, ty >> 1, false); if (!p || !p.ok) continue; e = p; sx = (tx & 1) * 128; sy = (ty & 1) * 128; sw = 128; }
      const a = llXY(mlat(ty, z), mlon(tx, z)), b = llXY(mlat(ty + 1, z), mlon(tx + 1, z)), x0 = X(a[0]), y0 = Y(a[1]), x1 = X(b[0]), y1 = Y(b[1]);
      try { c.drawImage(e.img, sx, sy, sw, sw, x0 - 0.3, y0 - 0.3, x1 - x0 + 0.6, y1 - y0 + 0.6); n++; } catch (er) { /* a broken image */ }
    }
    c.restore(); return n;
  }
  // where the truck is: the GPS fix, else where the trip would start (the road picture's place: "ไปไหน" starts from there too)
  const mapMe = () => { const fresh = G.ll && G.fixAt && Date.now() - G.fixAt < 120000; if (fresh) return { xy: llXY(G.ll[0], G.ll[1]), gps: true };
    const o = MP.o || origin(); return { xy: edgeXY(o.id, o.d), gps: false }; };
  function mapDraw() {
    MP.raf = 0; if (!MP.el || MP.el.hidden) return;
    const c = MP.ctx, W = MP.W, H = MP.H, s = MP.s, C = MP.C, D = mapData(), F = V.font || "sans-serif";
    const X = x => (x - MP.cx) * s + W / 2, Y = y => H / 2 - (y - MP.cy) * s;
    const vb = [MP.cx - W / 2 / s, MP.cy - H / 2 / s, MP.cx + W / 2 / s, MP.cy + H / 2 / s], inV = b => !(b[2] < vb[0] || b[0] > vb[2] || b[3] < vb[1] || b[1] > vb[3]);
    c.setTransform(MP.dpr, 0, 0, MP.dpr, 0, 0); c.fillStyle = C.sea; c.fillRect(0, 0, W, H);
    const z = Math.log2(s / MP.fit.s), wR = Math.max(1.1, Math.min(6, 1.6 + z * 0.7)), far = z < 0.5, keepL = l => !far || l.mj;   // (v4.71: far out thinner, the 4-digit roads from a region's zoom)
    c.lineCap = "round"; c.lineJoin = "round";
    // (v4.51) the ground: the countries round, Thailand, the provinces' borders, the country's own edge; their names far out
    const B = mapBase(), poly = R => { let px = null, py = null; R.forEach((p, k) => { const sx = X(p[0]), sy = Y(p[1]); if (px !== null && k < R.length - 1 && Math.abs(sx - px) + Math.abs(sy - py) < 1.2) return; if (px === null) c.moveTo(sx, sy); else c.lineTo(sx, sy); px = sx; py = sy; }); c.closePath(); };
    c.fillStyle = C.nb; B.nb.forEach(q => { c.beginPath(); q.R.forEach(poly); c.fill(); });
    c.fillStyle = C.land; c.beginPath(); B.th.forEach(poly); c.fill();
    c.strokeStyle = C.pvl; c.lineWidth = 1; c.setLineDash([4, 3]); B.pv.forEach(q => { c.beginPath(); q.R.forEach(poly); c.stroke(); }); c.setLineDash([]);
    c.strokeStyle = C.thl; c.lineWidth = 1.4; c.beginPath(); B.th.forEach(poly); c.stroke();
    // close in (about 100 km across or less) and online: the street map under it all, faint, so the app's roads stand out (view.js's tiles)
    MP.tiles = 0;
    if (s >= 0.004) try { MP.tiles = mapTiles(c, W, H, s, X, Y); } catch (e) { MP.tiles = 0; }
    { const sm = "italic 500 13px " + F, lab = (n, xy, col, f) => { const sx = X(xy[0]), sy = Y(xy[1]); if (sx < 20 || sx > W - 80 || sy < 70 || sy > H - 40) return;
        c.font = f; c.textAlign = "center"; c.textBaseline = "middle"; c.lineWidth = 3; c.strokeStyle = C.halo; c.strokeText(n, sx, sy); c.fillStyle = col; c.fillText(n, sx, sy); };
      if (z < 0.2) { B.nb.forEach(q => { if (q.n && q.xy) lab(q.n, q.xy, C.nbt, "600 13px " + F); }); B.sea.forEach(q => lab(q.n, q.xy, C.nbt, sm)); }
      c.textAlign = "left"; }
    const trace = (P, lo, hi) => { c.beginPath(); let px = null, py = null; const n = P.length;
      for (let k = 0; k < n; k++) { const q = P[k]; if (lo !== undefined && (q[0] < lo - 0.1 || q[0] > hi + 0.1)) continue;
        const sx = X(q[1]), sy = Y(q[2]); if (px !== null && k < n - 1 && Math.abs(sx - px) + Math.abs(sy - py) < 1.5) continue;
        if (px === null) c.moveTo(sx, sy); else c.lineTo(sx, sy); px = sx; py = sy; } c.stroke(); };
    // the app's roads: an edge under, the colour over (the highways orange, the others white)
    if (z >= 2.5) D.lines.forEach(l => { if (!inV(l.bb)) return; c.strokeStyle = l.hw ? C.roadE : C.streetE; c.lineWidth = (l.hw ? wR : Math.max(1.4, wR * 0.7)) + 2; trace(l.P); });   // (v4.71: the edge close in only)
    D.lines.forEach(l => { if (!inV(l.bb) || !keepL(l)) return; c.strokeStyle = l.hw ? C.road : C.street; c.lineWidth = l.hw ? wR : Math.max(1.1, wR * 0.7); trace(l.P); });
    // the route the app is on now: blue
    const segs = (window.NET_ROUTE || {}).segs || [];
    [[C.routeE, wR + 5], [C.route, wR + 2.5]].forEach(([col, lw]) => { c.strokeStyle = col; c.lineWidth = lw;
      segs.forEach(g => { const l = D.lines.find(x => x.id === g.id); if (l && inV(l.bb)) trace(l.P, g.lo, g.hi); }); });
    const boxes = [], free = b => { for (const q of boxes) if (b[0] < q[2] && b[2] > q[0] && b[1] < q[3] && b[3] > q[1]) return false; boxes.push(b); return true; };
    const halo = (t, x, y, font, col, al) => { c.font = font; c.textAlign = al || "left"; c.textBaseline = "middle"; c.lineWidth = 3.5; c.strokeStyle = C.halo; c.strokeText(t, x, y); c.fillStyle = col; c.fillText(t, x, y); };
    MP.hits = [];
    // the dots first (the places, then the towns over them), the names after where there is room: the truck's and the pin's room first,
    // then the towns with three roads or more, the highway numbers, the other towns, the junctions, the places
    const me = mapMe(), mx = X(me.xy[0]), my = Y(me.xy[1]); boxes.push([mx - 24, my - 30, mx + 24, my + 12]); // (L6-224: the 13 px "จุดเริ่ม" is 46 px wide)
    const pk = MP.pick && !MP.pick.none ? [X(MP.pick.x), Y(MP.pick.y)] : null; if (pk) boxes.push([pk[0] - 14, pk[1] - 34, pk[0] + 14, pk[1] + 4]);
    const RX = W - 72; // (the buttons' column)
    // (line 6 round 26, L6-224) the letters 2 px bigger: Thai at 11-12 px (the tone marks, the vowels over and under) was hard to read at arm's
    // length in a cab; the boxes that keep names apart as tall as the letters (hh: half the box)
    const PL = MP.PL || (MP.PL = mapPlaces()), fT = "600 15px " + F, fT2 = "500 14px " + F, fN = "500 13px " + F, hh = f => Math.ceil(parseFloat(/([\d.]+)px/.exec(f)[1]) * 0.72);
    const sP = 0.012, sG = 0.03, PD = [];
    if (s >= sP) PL.P.forEach(p => { if (p.pump && s < sG) return; const sx = X(p.xy[0]), sy = Y(p.xy[1]); if (sx < -10 || sx > W + 10 || sy < -10 || sy > H + 10) return;
      MP.hits.push({ sx, sy, pl: p.pl, x: p.xy[0], y: p.xy[1], poi: true }); PD.push([p, sx, sy]);
      c.fillStyle = p.pump ? C.pump : C.poi; c.strokeStyle = C.bg; c.lineWidth = 1.5; c.beginPath(); c.arc(sx, sy, p.pump ? 4 : 5, 0, Math.PI * 2); c.fill(); c.stroke(); });
    // (line 6 round 29) the weigh stations: a small square (a tap shows it, it is not a place to go to)
    const WD = [];
    if (s >= sP) D.WG.forEach(q => { const sx = X(q.xy[0]), sy = Y(q.xy[1]); if (sx < -10 || sx > W + 10 || sy < -10 || sy > H + 10) return;
      MP.hits.push({ sx, sy, wst: q, x: q.xy[0], y: q.xy[1], poi: true }); WD.push([q, sx, sy]);
      c.fillStyle = C.wgh; c.strokeStyle = C.bg; c.lineWidth = 1.5; c.beginPath(); if (c.roundRect) c.roundRect(sx - 5, sy - 5, 10, 10, 2); else c.rect(sx - 5, sy - 5, 10, 10); c.fill(); c.stroke(); });
    // (v4.53, the user 7 Nov 22:24 "ค.") the low clearances under 5 m (bridges, underpasses, U-turn tunnels: NET.edges[].clr), a white plate
    // with a red border and the height, from ~65 km across; they take their room before the names (a tap: what it is). One per 20 px
    const CLD = []; MP.clrN = 0;
    if (s >= 0.006) Object.keys(NET.edges).forEach(id => (NET.edges[id].clr || []).forEach(x => { if (!(x.h < 5)) return;
      const xy = edgeXY(id, ((x.d0 || 0) + (x.d1 == null ? x.d0 || 0 : x.d1)) / 2), sx = X(xy[0]), sy = Y(xy[1]); if (sx < 8 || sx > RX - 8 || sy < 8 || sy > H - 8) return;
      if (CLD.some(q => Math.hypot(q[1] - sx, q[2] - sy) < 20)) return;
      c.font = "800 13px " + F; const t = fmt(x.h, 1) + " ม.", tw = c.measureText(t).width + 10, b = [sx - tw / 2, sy - 11, sx + tw / 2, sy + 11];  // (13 px: L6-224, the map's words 13 px and up)
      if (!free(b)) return; CLD.push([t, sx, sy, tw]); MP.hits.push({ sx, sy, clr: x, poi: true }); }));
    MP.clrN = CLD.length;
    const TD = []; // (the overview: a small town's dot only with its name)
    PL.T.forEach(t => t.at.forEach((xy, k) => { const sx = X(xy[0]), sy = Y(xy[1]); if (sx < -20 || sx > W + 20 || sy < -20 || sy > H + 20) return; TD.push({ t, k, sx, sy }); }));
    const keep = q => boxes.push([q.sx - 4, q.sy - 4, q.sx + 4, q.sy + 4]);
    // (v4.53, the user 7 Nov 22:13 "อยากลดจุดขาวๆ ให้เหลือเส้นทางและชื่อต่างๆพอ") no white dot for a town: it is still a place to tap (its point,
    // and its name: the box below), and still keeps its room so no other name sits on it
    const dot = q => { MP.hits.push({ sx: q.sx, sy: q.sy, pl: q.t.pl, x: q.t.at[q.k][0], y: q.t.at[q.k][1] }); q.dot = 1; };
    // (v4.71) a town's name on the map without its bracket; a dead end's ("สุดทาง …", "… (1338 กม. 0)") close in only
    const short = n => String(n).replace(/\s*\([^()]*\)\s*$/, "").replace(/^สุดทาง\s+/, ""), dEnd = t => /^สุดทาง /.test(t.pl.n) || /(สุดทาง|กม\.\s*\d)/.test(t.pl.n), shown = new Set();
    const named = new Set(), lab = (q, f) => { const sn = short(q.t.pl.n); if (q.k > 0 || named.has(q.t) || (far && !q.t.cap) || (dEnd(q.t) && z < 3) || sn.length < 2 || shown.has(sn)) return false; c.font = f; const tw = c.measureText(sn).width, x = q.sx, y = q.sy, h = hh(f);
      for (const [b, tx, ty, al] of [[[x + 6, y - h, x + 9 + tw, y + h], x + 7, y, "left"], [[x - 9 - tw, y - h, x - 6, y + h], x - 7, y, "right"],
        [[x - tw / 2 - 2, y - 6 - 2 * h, x + tw / 2 + 2, y - 6], x, y - 6 - h, "center"], [[x - tw / 2 - 2, y + 6, x + tw / 2 + 2, y + 6 + 2 * h], x, y + 7 + h, "center"]])
        if (b[0] > 4 && b[2] < RX && free(b)) { named.add(q.t); shown.add(sn); q.lab = [f, tx, ty, al, b]; return true; }
      return false; };
    const z1 = z >= 2.2;   // (v4.71: the small towns' names a little closer in: v4.70 1.2)
    // (the provinces' towns' names first, only their own dots in the way; then every dot keeps its room)
    TD.forEach(q => { if (q.t.big >= 2 || q.t.cap || z1) dot(q); });
    TD.forEach(q => { if (q.t.cap) keep(q); });
    TD.forEach(q => { if (q.t.cap) lab(q, fT); });
    TD.forEach(q => { if (q.dot && !q.t.cap) keep(q); });
    TD.forEach(q => { if (!q.t.cap && q.t.big >= 3) lab(q, fT); });
    // the highway numbers: blue plates, one each 280 px of a stretch, not near the same number
    const fS = "700 13px " + F, PH = 20, put = [], SH = []; c.font = fS;
    if (!far) D.refs.forEach(r => { const len = (r.d1 - r.d0) * 1000 * s; if (len < 40 || (z < 2.5 && !(isHwy(r.ref) && String(r.ref).length <= 3))) return; /* (v4.71: none far out; the 1-3 digit numbers only to a town's zoom) */ const n = Math.max(1, Math.floor(len / 420));   /* (v4.71: a plate each 420 px, v4.70 280) */
      for (let i = 0; i < n; i++) { const xy = keptXY(r, r.d0 + (i + 0.5) * (r.d1 - r.d0) / n), sx = X(xy[0]), sy = Y(xy[1]);
        if (sx < 10 || sx > RX - 4 || sy < 10 || sy > H - 10) continue;
        if (put.some(q => q.ref === r.ref && Math.hypot(q.x - sx, q.y - sy) < 170)) continue;
        c.font = fS; const t = isHwy(r.ref) ? r.ref : r.ref.slice(0, 14), tw = c.measureText(t).width + 10, b = [sx - tw / 2, sy - PH / 2, sx + tw / 2, sy + PH / 2];
        if (!free(b)) continue; put.push({ ref: r.ref, x: sx, y: sy }); SH.push([t, b, tw, sx, sy, isHwy(r.ref)]); } });
    TD.forEach(q => { if (!q.t.cap && q.t.big < 3 && !(q.t.big >= 2 || z1) && lab(q, fT2)) { dot(q); keep(q); } else if (!q.t.cap && q.t.big < 3) lab(q, q.t.big >= 2 ? fT : fT2); });
    // the junctions' names (not places: a tap there is the road), close in
    const JN = [];
    if (s >= 0.02) Object.keys(NET.nodes).forEach(id => { const nd = NET.nodes[id], xy = D.nodeXY[id]; if (!xy || nd.quiet || PL.T.some(t => t.pl.tg.some(g => g.node === id))) return; // (line 6 round 30: not a quiet node)
      const sx = X(xy[0]), sy = Y(xy[1]); if (sx < 0 || sx > W || sy < 0 || sy > H) return; c.font = fN; const tw = c.measureText(nd.n).width, b = [sx + 5, sy - hh(fN), sx + 8 + tw, sy + hh(fN)];
      if (b[2] < RX && free(b)) JN.push([nd.n, sx, sy]); });
    // the places' names closer in (from ~8 km across; the stations' from ~3 km)
    const PN = []; PD.forEach(([p, sx, sy]) => { if (s < (p.pump ? 0.12 : 0.05)) return; c.font = fN; const nm = String(p.pl.n).slice(0, 26), tw = c.measureText(nm).width, b = [sx + 7, sy - hh(fN), sx + 10 + tw, sy + hh(fN)];
      if (b[2] < RX && free(b)) PN.push([nm, sx, sy, p.pump]); });
    const WN = []; if (s >= 0.05) WD.forEach(([q, sx, sy]) => { c.font = fN; const nm = "ด่านชั่ง " + q.w.n, tw = c.measureText(nm).width, b = [sx + 8, sy - hh(fN), sx + 11 + tw, sy + hh(fN)];
      if (b[2] < RX && free(b)) WN.push([nm, sx, sy]); });
    // (v4.51) the provinces' names, faint, where no name of the app's is (they give way to the towns, the plates, the places)
    if (z >= 0.5 && z < 1.3 && !MP.tiles) { const fP = "italic 500 13px " + F; c.font = fP;   // (v4.71: not far out)
      B.pv.forEach(q => { const sx = X(q.xy[0]), sy = Y(q.xy[1]), tw = c.measureText(q.n).width, b = [sx - tw / 2 - 2, sy - 8, sx + tw / 2 + 2, sy + 8];
        if (b[0] < 4 || b[2] > RX || sy < mapTopH() + 30 || sy > H - mapCardH() - 30 || !free(b)) return; halo(q.n, sx, sy, fP, C.pvt, "center"); }); }
    // the truck
    c.fillStyle = C.me; c.strokeStyle = "#fff"; c.lineWidth = 3; c.beginPath(); c.arc(mx, my, 8, 0, Math.PI * 2); c.fill(); c.stroke();
    // the names and the plates
    TD.forEach(q => { if (q.lab) { halo(short(q.t.pl.n), q.lab[1], q.lab[2], q.lab[0], C.fg, q.lab[3]); MP.hits.push({ box: q.lab[4], pl: q.t.pl, x: q.t.at[q.k][0], y: q.t.at[q.k][1] }); } }); MP.named = [...named].map(t => t.pl.n);
    SH.forEach(([t, b, tw, sx, sy, hw]) => { c.fillStyle = hw ? C.shield : C.street; c.beginPath(); if (c.roundRect) c.roundRect(b[0], b[1], tw, PH, 5); else c.rect(b[0], b[1], tw, PH); c.fill();
      c.fillStyle = "#fff"; c.font = fS; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText(t, sx, sy + 0.5); });
    CLD.forEach(([t, sx, sy, tw]) => { c.fillStyle = "#fff"; c.strokeStyle = "#dc2626"; c.lineWidth = 2.5; c.beginPath(); if (c.roundRect) c.roundRect(sx - tw / 2, sy - 11, tw, 22, 4); else c.rect(sx - tw / 2, sy - 11, tw, 22); c.fill(); c.stroke();
      c.fillStyle = "#111"; c.font = "800 13px " + F; c.textAlign = "center"; c.textBaseline = "middle"; c.fillText(t, sx, sy + 0.5); });
    JN.forEach(([t, sx, sy]) => halo(t, sx + 6, sy, fN, C.muted));
    PN.forEach(([t, sx, sy, pump]) => halo(t, sx + 8, sy, fN, pump ? C.pump : C.poi));
    WN.forEach(([t, sx, sy]) => halo(t, sx + 9, sy, fN, C.wgh)); MP.wn = WN.map(x => x[0]); MP.wd = WD.length;
    halo(me.gps ? "ตรงนี้" : "จุดเริ่ม", mx, my - 19, "700 13px " + F, C.meT || C.me, "center");
    { const t = MP.el.querySelector("#mapMe small"); if (t) t.textContent = me.gps ? "ตรงนี้" : "จุดเริ่ม"; } // (L6-223) the button says where it goes
    // the point picked: a pin
    if (pk) { c.fillStyle = C.pick; c.strokeStyle = "#fff"; c.lineWidth = 2.5; c.beginPath(); c.moveTo(pk[0], pk[1]); c.lineTo(pk[0] - 8, pk[1] - 16); c.arc(pk[0], pk[1] - 20, 9, Math.PI * 0.82, Math.PI * 0.18); c.closePath(); c.fill(); c.stroke();
      c.fillStyle = "#fff"; c.beginPath(); c.arc(pk[0], pk[1] - 20, 3.4, 0, Math.PI * 2); c.fill(); }
    // (v4.71) no key far out (the user's "ดูรกๆ": the orange is the roads)
    // the scale: 1, 2, 5 × 10ⁿ km, 50-120 px
    const top = mapTopH() + 16; let km = 1; for (const k of [0.2, 0.5, 1, 2, 5, 10, 20, 50, 100, 200]) { km = k; if (k * 1000 * s >= 50) break; }
    const px = km * 1000 * s; c.strokeStyle = C.fg; c.lineWidth = 2; c.beginPath(); c.moveTo(14, top + 6); c.lineTo(14, top + 10); c.lineTo(14 + px, top + 10); c.lineTo(14 + px, top + 6); c.stroke();
    halo((km < 1 ? fmt0(km * 1000) + " ม." : fmt0(km) + " กม."), 18 + px, top + 8, "600 13px " + F, C.fg);
  }
  // a point of a road as a place to go to (its name as the trip card has a start on a road: the road and its km post, or the junction / town there)
  function mapPtPlace(id, d) {
    const e = NET.edges[id], nm = fromName({ id, d }), rs = e.roads || [], r = rs.find(x => d >= x.d0 - 1e-6 && d <= x.d1 + 1e-6) || rs[0];
    const m = (e.km || []).find(x => d >= x.d0 - 1e-6 && d <= x.d1 + 1e-6), k = m && typeof m.k0 === "number" ? m.k0 + (m.k1 - m.k0) * (d - m.d0) / ((m.d1 - m.d0) || 1) : null;
    const tw = pumpTown(id, d), sy = (/^(ทล|ถ)\./.test(nm) || isRural(String(nm).split(" ")[0])) && r ? rdLong(r.ref) + (k === null ? "" : " กิโลเมตร " + Math.round(k)) : nm;
    return { key: "p:mp", kind: "poi", n: nm, k: "X", poi: "mp", town: tw, nv: 0, hay: "", tg: [1, -1].map(dd => ({ id, d, dirs: [dd], poi: "mp" })),
      mp: { e: id, d: Math.round(d * 1000) / 1000, n: nm, sy, town: tw, prov: (NET.pv || {})[tw] || "" } };
  }
  function mapTap(sx, sy) {
    // (v4.53) a town's name is a place to tap too (its box and 6 px round it: as near as its point)
    let best = null; MP.hits.forEach(h => { const dd = h.box ? (sx >= h.box[0] - 6 && sx <= h.box[2] + 6 && sy >= h.box[1] - 6 && sy <= h.box[3] + 6 ? 0 : 99) : Math.hypot(h.sx - sx, h.sy - sy) - (h.poi ? 0 : 3);
      if (dd <= 22 && (!best || dd < best.dd)) best = { dd, h }; });
    if (best && best.h.wst) { MP.pick = { wst: best.h.wst, x: best.h.x, y: best.h.y }; mapCard(); mapReq(); return; }
    if (best && best.h.clr) { const x = best.h.clr; showToast((x.n || "ทางลอด / สะพาน") + " · สูง " + fmt(x.h, 1) + " ม." + (x.h - vehH() < VH_MARGIN ? " รถคุณลอดไม่ได้" : "")); MP.lastClr = x.n || ""; return; }   // (v4.53)
    if (best) { MP.pick = { pl: best.h.pl, x: best.h.x, y: best.h.y }; mapCard(); mapReq(); return; }
    const w = toW(sx, sy), ll = xyLL(w[0], w[1]), r = RT_NET.where(ll[0], ll[1], 26 / MP.s) || RT_NET.where(ll[0], ll[1], 3000);   // (v4.71: a pin off the road, up to 3 km)
    if (!r) { MP.pick = { none: true }; mapCard(); mapReq(); return; }
    const e = NET.edges[r.id], d = Math.max(0, Math.min(e.L, r.d)), xy = edgeXY(r.id, d), pl = mapPtPlace(r.id, d);
    // (a tap on the road in a town: the town)
    const T = netPlaces().find(p => p.kind === "town" && p.n === pl.n);
    MP.pick = { pl: T || pl, x: xy[0], y: xy[1], off: T ? 0 : Math.hypot(xy[0] - w[0], xy[1] - w[1]) }; mapCard(); mapReq();
  }
  function mapCard() {
    const el = MP.el.querySelector("#mapCard"), q = MP.pick, o = MP.o;
    if (q && q.wst) { el.innerHTML = wgCard(q.wst); return; }
    if ((!q || q.none) && (MP.from === "start" || MP.from === "via")) { el.innerHTML = `<p class="map-hint">${q ? "ไม่มีถนนในแอปใกล้ตรงนี้ แตะใกล้เส้นถนน" : "แตะบนแผนที่เพื่อปักหมุดจุดเริ่ม"}</p>`; return; }   // (v4.59; v4.71: one line)
    if (!q || q.none) { el.innerHTML = `<p class="map-hint">${q ? "ไม่มีถนนในแอปใกล้ตรงนี้ แตะใกล้เส้นถนน" : "แตะบนแผนที่เพื่อปักหมุดปลายทาง"}</p>`; return; }   // (v4.71: one line, the user's "ดูรกๆ")
    // (line 6 round 26, L6-225b) "เปลี่ยนไปที่นี่" while a trip is on (user end of round 31 answer 3 "ก … ตอนนำทาง"): the draft had it whenever
    // the map was opened from the round button, before "เริ่มขับ" too, where the same tap from "ไปไหน" read "ไปที่นี่"
    if (MP.from === "start" || MP.from === "via") { const pl = q.pl, w2 = pl.k === "X" ? "จุดบนถนน" + (pl.town ? " · ใกล้" + esc(pl.town) : "") + (q.off > 150 ? " · ถนนที่ใกล้จุดที่ปักที่สุด ห่าง " + distText(q.off / 1000) : "") : pl.kind === "town" ? "เมือง" + (NET.pv && NET.pv[pl.n] ? " · จ." + esc(NET.pv[pl.n]) : "") : (pl.k === "G" ? "ปั๊ม" : "ที่ส่งของ") + rowTown(pl);
      el.innerHTML = `<div class="map-pick"><div><b>${esc(pl.n)}</b><small>${w2}</small></div><button type="button" class="map-clr" id="mapClr" aria-label="ไม่เอาจุดนี้">×</button></div>
      <button type="button" class="btn big wide map-go" id="mapGo">${MP.from === "via" ? "แวะที่นี่" : "เริ่มจากที่นี่"}</button>`; return; }   // (v4.59) the start
    const pl = q.pl, w = wayVia(o, MP.from === "where" ? VIA : viaAhead(), pl), mp = pl.k === "X", ok = !!(w && w.len > 0.3), offT = q.off > 150 ? " · ถนนที่ใกล้จุดที่ปักที่สุด ห่าง " + distText(q.off / 1000) : "";   // (v4.71)
    const sub = !w ? "ไปไม่ได้จากตรงนี้" : !ok ? "อยู่ใกล้ตรงนี้แล้ว" : rowRoads(rowRefs(w)) + " · ระยะ " + fmt(w.len, w.len < 10 ? 1 : 0) + " กม.";
    const what = mp ? "จุดบนถนน" + (pl.town ? " · ใกล้" + esc(pl.town) : "") + offT : pl.kind === "town" ? "เมือง" + (NET.pv && NET.pv[pl.n] ? " · จ." + esc(NET.pv[pl.n]) : "") : (pl.k === "G" ? "ปั๊ม" : "ที่ส่งของ") + rowTown(pl) + (pl.nv ? " · ทางเข้ายังไม่ได้ตรวจ" : "");
    el.innerHTML = `<div class="map-pick"><div><b>${esc(pl.n)}</b><small>${esc(sub)}</small><small>${what}</small></div><button type="button" class="map-clr" id="mapClr" aria-label="ไม่เอาจุดนี้">×</button></div>
      <button type="button" class="btn big wide map-go" id="mapGo"${ok ? "" : " disabled"}>${G.mode ? "เปลี่ยนไปที่นี่" : "ไปที่นี่"}</button>`;
  }
  // (line 6 round 29) a weigh station's card: its road and km (the app's posts there), the Department's word for its way, and where the trucks
  // of that way are going (the first town along the road) — no "ไปที่นี่": it is not a place to go to
  function wgToward(id, leg, d0) {
    // where the trucks of the station's way are going, as the green signs say it (L6-234): the next town and the province's town ahead
    // ("ปากช่อง · สระบุรี"). Towns: those of a section ahead of the station ("wps"), then the town at a node, along the same road number up to
    // 250 km; where the road ends at a junction, the one town a road from there reaches next (Hwy 23 at Ban Phai: บ้านไผ่)
    const G = RT_NET.graph(), cn = n => (NET.alias && NET.alias[n]) || n, isTown = n => n && n.dest !== false && !/^แยก/.test(n.n), seen = {}, T = [];
    const cap = n => { const b = String(n).replace(/\s*\(.*$/, ""); return (NET.pv || {})[n] === b || (NET.pv || {})[b] === b; };
    let cur = id, fw = leg === "F", d = d0, km = 0;
    for (let k = 0; k < 12 && km < 250; k++) { const e = NET.edges[cur]; if (!e || seen[cur]) break; seen[cur] = 1;
      (e.wps || []).filter(w => w.dest && !w.ns && (d === null || (fw ? w.d > d + 0.3 : w.d < d - 0.3))).sort((a, b) => fw ? a.d - b.d : b.d - a.d).forEach(w => T.push(w.n));
      km += d === null ? e.L : (fw ? e.L - d : d);
      const nd = fw ? e.to : e.from, n = NET.nodes[nd] || NET.nodes[cn(nd)];
      if (isTown(n)) T.push(n.n);
      if (T.length && cap(T[T.length - 1])) break;
      const rs = e.roads || [], ref = rs.length ? rs[fw ? rs.length - 1 : 0].ref : "", out = (G[cn(nd)] || []).filter(x => x.id !== cur && !seen[x.id]);
      const nx = out.filter(x => { const r = NET.edges[x.id].roads || []; return r.length && r[x.dir > 0 ? 0 : r.length - 1].ref === ref; });
      if (nx.length !== 1) { if (!T.length) { const tw = out.map(x => NET.nodes[x.to] || NET.nodes[cn(x.to)]).filter(isTown); if (tw.length === 1) T.push(tw[0].n); } break; }
      cur = nx[0].id; fw = nx[0].dir > 0; d = null; }
    if (!T.length) return "";
    const big = T.slice(1).find(cap);
    return cap(T[0]) || !big ? T[0] : T[0] + " · " + big;
  }
  function wgCard(q) {
    const w = q.w, e = NET.edges[q.id], m = (e.km || []).find(x => w.d >= x.d0 - 1e-6 && w.d <= x.d1 + 1e-6), k = m && typeof m.k0 === "number" ? m.k0 + (m.k1 - m.k0) * (w.d - m.d0) / ((m.d1 - m.d0) || 1) : null;
    const to = w.leg && !w.nc ? wgToward(q.id, w.leg, w.d) : "", l2 = w.nc ? "ยังไม่ยืนยันว่าด่านขาไหน ดูป้ายหน้าด่าน" : to ? "ด่านของรถที่วิ่งไป" + to : "";
    return `<div class="map-pick"><div><b>ด่านชั่งน้ำหนัก ${esc(w.n)}</b><small>${esc("ทล." + w.hc + (k === null ? "" : " กม. " + Math.round(k)) + (w.dir ? " · " + w.dir : ""))}</small>${l2 ? `<small>${esc(l2)}</small>` : ""}<small>ข้อมูลกรมทางหลวง</small></div><button type="button" class="map-clr" id="mapClr" aria-label="ไม่เอาจุดนี้">×</button></div>`;
  }
  function mapGoNow() {
    let pl = MP.pick && MP.pick.pl; const o = MP.o; if (!pl) return;
    if (MP.from === "start") { mapClose(true); setStart(pl); return; }   // (v4.59) the start: back to "ไปไหน" from there
    if (MP.from === "via") { if (pl.k === "X") { showToast("จุดแวะ: แตะที่มีชื่อ เช่น เมือง ปั๊ม คลัง"); return; } mapClose(true); addVia(pl); return; }   // (v4.74) a stop
    if (pl.k === "X") { store.set("mapPt", JSON.stringify(pl.mp)); RT_NET.setMapPt(pl.mp); PLACES = null; MP.PL = null; pl = netPlaces().find(p => p.key === "p:mp"); }
    const w = pl && wayVia(o, MP.from === "where" ? VIA : viaAhead(), pl); if (!w || w.len <= 0.3) { showToast("ไปไม่ได้จากตรงนี้"); return; }
    const chg = !!G.mode; mapClose(true); goWay(w, pl, o); showToast((chg ? "เปลี่ยนไป " : "ไป ") + pl.n + " · " + fmt(w.len, w.len < 10 ? 1 : 0) + " กม.");
  }
  // (a place picked from "ไปไหน" or the map: the point of a road picked before is let go)
  function mapPtClear() { if (!store.get("mapPt", "")) return; store.set("mapPt", ""); RT_NET.setMapPt(null); PLACES = null; MP.PL = null; }
  const MICON = {
    me: `<svg viewBox="0 0 24 24" aria-hidden="true"><circle cx="12" cy="12" r="7"/><circle cx="12" cy="12" r="2.5" fill="currentColor"/><path d="M12 2v3M12 19v3M2 12h3M19 12h3"/></svg>`,
    all: `<svg viewBox="0 0 24 24" aria-hidden="true"><path d="M4 9V4h5M20 9V4h-5M4 15v5h5M20 15v5h-5"/></svg>` };
  function mapOpen(from) {
    MP.from = from === "drive" || from === "start" || from === "via" ? from : "where";
    closeSheet(); S.sheet = "map"; document.body.classList.add("sheet-open");
    if (!MP.el) {
      const el = document.createElement("div"); el.className = "mapv"; el.id = "mapv"; el.setAttribute("role", "dialog"); el.setAttribute("aria-modal", "true"); el.setAttribute("aria-label", "เลือกที่จะไปบนแผนที่");
      el.innerHTML = `<canvas id="mapCv" aria-label="แผนที่ถนนที่แอปมี"></canvas>
        <div class="map-top"><button type="button" class="map-back" id="mapBack">‹ กลับ</button><b id="mapTitle">เลือกบนแผนที่</b></div>
        <div class="map-zoom"><button type="button" id="mapIn" aria-label="ซูมเข้า">+</button><button type="button" id="mapOut" aria-label="ซูมออก">−</button>
          <button type="button" id="mapMe" aria-label="ไปที่ตำแหน่งตอนนี้">${MICON.me}<small>ตรงนี้</small></button><button type="button" id="mapAll" aria-label="ดูทั้งประเทศ">${MICON.all}<small>ทั้งหมด</small></button></div>
        <div class="map-card" id="mapCard"></div>`;
      document.body.appendChild(el); MP.el = el; MP.cv = el.querySelector("#mapCv"); MP.ctx = MP.cv.getContext("2d"); mapBind();
    }
    MP.el.querySelector("#mapTitle").textContent = MP.from === "start" ? "ปักหมุดจุดเริ่ม" : MP.from === "via" ? "ปักหมุดจุดแวะ" : MP.from === "drive" ? "แผนที่" : "ปักหมุดปลายทาง";   // (v4.71)
    MP.el.hidden = false; MP.o = origin(); MP.C = mapColors(); MP.pick = null; MP.PL = null; mapCard(); mapSize();
    if (!MP.fit) mapFit();
    mapReq();
    // (v4.29) drawn again every 2 s while open: the truck's dot follows the GPS
    clearInterval(MP.tick); MP.tick = setInterval(() => { if (MP.el && !MP.el.hidden) mapReq(); }, 2000);
  }
  function mapClose(going) { if (!MP.el) return; MP.el.hidden = true; MP.ptr.clear(); MP.g = null; clearInterval(MP.tick); document.body.classList.remove("sheet-open"); S.sheet = null; if (!going && MP.from !== "drive") { if (MP.from === "start") startSheet(); else whereSheet(true); } }
  function mapBind() {
    const cv = MP.cv, pos = e => { const r = cv.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; };
    const gstart = () => { const P = [...MP.ptr.values()]; if (!P.length) return null; const m = P.length > 1 ? [(P[0][0] + P[1][0]) / 2, (P[0][1] + P[1][1]) / 2] : P[0];
      return { d: P.length > 1 ? Math.hypot(P[0][0] - P[1][0], P[0][1] - P[1][1]) : 0, s: MP.s, w: toW(m[0], m[1]), n: P.length }; };
    const gmove = () => { const g = MP.g, P = [...MP.ptr.values()]; if (!g || !P.length) return;
      const m = P.length > 1 ? [(P[0][0] + P[1][0]) / 2, (P[0][1] + P[1][1]) / 2] : P[0];
      if (P.length > 1 && g.d > 10) MP.s = sLim(g.s * Math.hypot(P[0][0] - P[1][0], P[0][1] - P[1][1]) / g.d);
      MP.cx = g.w[0] - (m[0] - MP.W / 2) / MP.s; MP.cy = g.w[1] + (m[1] - MP.H / 2) / MP.s; mapClampC(); mapReq(); };
    cv.addEventListener("pointerdown", e => { e.preventDefault(); try { cv.setPointerCapture(e.pointerId); } catch (x) { /* old browser */ }
      MP.ptr.set(e.pointerId, pos(e)); MP.tap = MP.ptr.size === 1 ? { p: pos(e), t: Date.now() } : null; MP.g = gstart(); });
    cv.addEventListener("pointermove", e => { if (!MP.ptr.has(e.pointerId)) return; const p = pos(e); MP.ptr.set(e.pointerId, p);
      if (MP.tap && Math.hypot(p[0] - MP.tap.p[0], p[1] - MP.tap.p[1]) > 9) MP.tap = null; gmove(); });
    const up = e => { if (!MP.ptr.has(e.pointerId)) return; const tp = MP.tap; MP.ptr.delete(e.pointerId); MP.g = gstart(); MP.tap = null;
      if (tp && e.type === "pointerup" && Date.now() - tp.t < 700) mapTap(tp.p[0], tp.p[1]); };
    cv.addEventListener("pointerup", up); cv.addEventListener("pointercancel", up);
    cv.addEventListener("wheel", e => { e.preventDefault(); const p = pos(e); mapZoom(Math.pow(2, -Math.max(-300, Math.min(300, e.deltaY)) / 240), p[0], p[1]); }, { passive: false });
    MP.el.querySelector("#mapBack").addEventListener("click", () => mapClose(false));
    MP.el.querySelector("#mapIn").addEventListener("click", () => mapZoom(2, MP.W / 2, MP.H / 2));
    MP.el.querySelector("#mapOut").addEventListener("click", () => mapZoom(0.5, MP.W / 2, MP.H / 2));
    MP.el.querySelector("#mapAll").addEventListener("click", () => { mapFitTH(false); mapReq(); });
    MP.el.querySelector("#mapMe").addEventListener("click", () => { const me = mapMe(); MP.s = sLim(Math.max(MP.s, MP.W / 40000)); MP.cx = me.xy[0]; MP.cy = me.xy[1]; mapClampC(); mapReq(); });
    MP.el.querySelector("#mapCard").addEventListener("click", e => { if (e.target.closest("#mapGo")) mapGoNow(); else if (e.target.closest("#mapClr")) { MP.pick = null; mapCard(); mapReq(); } });
    window.addEventListener("resize", () => { if (MP.el && !MP.el.hidden) { mapSize(); mapReq(); } });
  }
  // (v4.29, user 26 Oct 2026 round 30 answer 1) the round button on the driving screen
  { const b = $("btnMap"); if (b) b.addEventListener("click", () => mapOpen("drive")); }
  if (window.__rt) window.__rt.MAP = { open: mapOpen, close: mapClose, tap: mapTap, go: mapGoNow, zoom: mapZoom,
    get st() { return { from: MP.from, cx: MP.cx, cy: MP.cy, s: MP.s, fit: MP.fit && MP.fit.s, fitTH: MP.fitTH && MP.fitTH.s, tiles: MP.tiles || 0, thbb: mapBase().bb, W: MP.W, H: MP.H, named: MP.named || [], towns: (MP.PL || { T: [] }).T.slice(0, 12).map(t => [t.pl.n, t.cap, t.big, t.at.length]), pick: MP.pick && MP.pick.pl ? { key: MP.pick.pl.key, n: MP.pick.pl.n, k: MP.pick.pl.k || "" } : MP.pick, hits: MP.hits.length, wn: MP.wn || [], wd: MP.wd || 0, clr: MP.clrN || 0, lastClr: MP.lastClr || "",
      me: (() => { const m = mapMe(); return [Math.round((m.xy[0] - MP.cx) * MP.s + MP.W / 2), Math.round(MP.H / 2 - (m.xy[1] - MP.cy) * MP.s)]; })(),
      labs: MP.hits.filter(h => h.box).map(h => [h.pl.n, h.box.map(Math.round)]), pts: MP.hits.filter(h => !h.box && !h.poi && h.pl).map(h => [h.pl.n, Math.round(h.sx), Math.round(h.sy)]) }; },   // (v4.53: the names' boxes, the towns' points)
    view(x, y, s) { MP.cx = x; MP.cy = y; MP.s = sLim(s); mapDraw(); },
    scr(x, y) { return [(x - MP.cx) * MP.s + MP.W / 2, MP.H / 2 - (y - MP.cy) * MP.s]; }, edgeXY, llXY, nodeXY: id => mapData().nodeXY[id] };
  // ===================== v4.49 (แม่งาน, user 5 Nov 2026 21:47–21:54): two helps for a driver new to a job =====================
  // 1. ปล่อยไหลก่อนไฟแดง: before a traffic light ahead, when to take the foot off and roll in gear so the truck comes to the light at about
  //    35 km/h — slow enough that a red costs little (the speed thrown away in the brakes), not so slow that a green costs much time. Worked
  //    out on every fix from the truck's speed, its weight (class + load: massKg) and the rise and fall of the road to the light (elevAtD):
  //    rolling + air + the engine's drag in gear with the fuel cut, as a loaded tractor (45 t) rolls 60 -> 35 in about 0.8 km on the flat,
  //    an empty one in about 0.4 km. Said once per light (a quiet "info" sentence that waits its turn after the warnings), shown on the screen
  //    with the distance until the light is passed. Never "neutral": in gear (the engine brakes and burns nothing). Off in the sound card.
  // 2. จำเส้นทาง: record a way once while riding along (GPS points every 10 m, the app's road data not needed: a depot's yard, the port,
  //    a soi), with notes the passenger types at the spots that matter; later drive it: "อีก 300 เมตร เลี้ยวซ้าย", the notes read before
  //    they come, a warning when the truck leaves the recorded way, the distance left. Where the way runs on the app's roads the app's own
  //    trip goes with it (a trip to the point of the app's roads nearest the way's end: the warnings of those roads as always)
  const COAST = { vt: 35, gap: 0.08, far: 3.0, cda: { "6w": 5.0, "10w": 6.0, tractor: 6.5 }, drag: { "6w": 600, "10w": 900, tractor: 1300 } };
  S.coast = store.get("coast", "on") === "off" ? "off" : "on";
  // rolling in gear from route km t0 at v0 km/h, up to tEnd: { at: the km where it is down to COAST.vt (null: not before tEnd), v: km/h at tEnd }
  function coastSim(v0, t0, tEnd) {
    const cls = drawbar() ? "tractor" : vCls(), m = massKg(), cda = COAST.cda[cls] || 6, drag = COAST.drag[cls] || 900, vt = COAST.vt / 3.6, st = 0.01;
    let v = v0 / 3.6, t = t0;
    while (t < tEnd - 1e-9) {
      const h = Math.min(st, tEnd - t), gr = (elevAtD(sd(Math.min(L, t + h))) - elevAtD(sd(t))) / (h * 1000);
      const F = m * 9.81 * (0.0065 + gr) + 0.6 * cda * v * v + drag, v2 = v * v - 2 * F / (m * 1.05) * h * 1000;
      if (v2 <= vt * vt) return { at: t + h * Math.max(0, Math.min(1, (v * v - vt * vt) / Math.max(1e-6, v * v - v2))), v: COAST.vt };
      v = Math.sqrt(v2); t += h;
    }
    return { at: null, v: v * 3.6 };
  }
  function coastNext() {
    let tl = null; ((COR.signals || {})[S.dir] || []).concat(ptSigD()).forEach(d => { const t = td(d); if (t > S.pos + 0.03 && (tl === null || t < tl)) tl = t; }); // (v4.50: + the lights the driver marked)
    return tl;
  }
  function coastShow(on, tl, down) {
    const b = $("coastBox"); if (!b) return;
    if (!on) { if (!b.hidden) b.hidden = true; return; }
    const m = Math.max(0, (tl - S.pos) * 1000);
    b.hidden = false; b.dataset.down = down ? "1" : "";
    b.innerHTML = `<b>ไฟแดง ${kmTxt(m)}</b><span>${down ? "ลงเนิน ถอนคันเร่ง ใช้เบรกไอเสียคุม" : "ถอนคันเร่ง ปล่อยไหลในเกียร์"} · ให้เหลือราว ${COAST.vt} ตอนถึงไฟ</span>`;
  }
  function coastCheck() {
    if (!G.mode || S.coast === "off" || !vtTruck()) { coastShow(false); return; } // (v4.74) a truck's roll only
    const tl = coastNext(), key = tl === null ? null : Math.round(sd(tl) * 1000);
    if (G.coastKey && G.coastKey !== key) { G.coastKey = null; coastShow(false); } // the light is passed
    if (tl === null || G.off || G.pending) { if (G.off || G.pending) coastShow(false); return; }
    const dist = (tl - S.pos) * 1000;
    if (G.coastKey === key) { coastShow(true, tl, G.coastDown); return; }
    if (dist > COAST.far * 1000 || dist < 150 || G.speed === null || G.speed < COAST.vt + 10) return;
    G.coastDone = G.coastDone || new Set(); if (G.coastDone.has(key)) return;
    const r = coastSim(G.speed, S.pos, tl - COAST.gap), late = r.at === null || r.at >= tl - COAST.gap - 0.03;
    // downhill: rolling does not bring it down (it keeps 90 % of its speed or more by the light): said 600 m before, with the exhaust brake
    const down = r.at === null && r.v >= G.speed * 0.9;
    if (down ? dist > 600 : !late) return;
    G.coastDone.add(key); G.coastKey = key; G.coastDown = down;
    const now = Date.now(), m100 = Math.max(100, Math.round(dist / 100) * 100);
    if (false && now - (G.coastSaid || 0) >= 60000) { G.coastSaid = now; say(`อีก ${m100} เมตร ไฟแดง ${down ? "ลงเนิน ถอนคันเร่ง ใช้เบรกไอเสียช่วย" : "ถอนคันเร่ง ปล่อยไหลในเกียร์"}`, true, "info"); } // (v4.74) the lights' own rounds speak
    coastShow(true, tl, down);
  }
  function renderCoastPref() { document.querySelectorAll("[data-coast]").forEach(b => b.setAttribute("aria-pressed", String(b.dataset.coast === S.coast))); }
  document.querySelectorAll("[data-coast]").forEach(b => b.addEventListener("click", () => { S.coast = b.dataset.coast === "off" ? "off" : "on"; store.set("coast", S.coast); renderCoastPref(); if (S.coast === "off") coastShow(false); }));
  renderCoastPref();

  // ---------- จำเส้นทาง ----------
  const TRK = { rec: null, rp: null };
  const trkList = () => (readJSON("trkList", { l: [] }).l || []).filter(x => x && x.id);
  const lsSet = (k, v) => { try { localStorage.setItem("rt304_" + k, v); return true; } catch (e) { return false; } };
  const lsDel = k => { try { localStorage.removeItem("rt304_" + k); } catch (e) { /* none */ } };
  // points: lat / lon × 100000 as differences, "dy,dx;dy,dx" (about 8 characters a point: 300 km ≈ 240 KB)
  const trkPack = P => { let a = 0, b = 0; return P.map(p => { const y = Math.round(p[0] * 1e5), x = Math.round(p[1] * 1e5), s = (y - a) + "," + (x - b); a = y; b = x; return s; }).join(";"); };
  const trkUnpack = s => { let a = 0, b = 0; return String(s || "").split(";").filter(Boolean).map(t => { const q = t.split(","); a += +q[0]; b += +q[1]; return [a / 1e5, b / 1e5]; }); };
  const trkWhen = ms => { const d = new Date(ms); return d.getDate() + "/" + (d.getMonth() + 1) + " " + String(d.getHours()).padStart(2, "0") + ":" + String(d.getMinutes()).padStart(2, "0"); };
  const kmTxt = m => m >= 1000 ? fmt(m / 1000, m < 10000 ? 1 : 0) + " กม." : Math.round(m / 10) * 10 + " ม.";
  const brgOf = (a, b) => (Math.atan2((b[1] - a[1]) * Math.cos(a[0] * Math.PI / 180), b[0] - a[0]) * 180 / Math.PI + 360) % 360;

  function recStart(resume) {
    if (TRK.rec || TRK.rp) return;
    if (PREVIEW || !window.isSecureContext || !("geolocation" in navigator)) { showToast("หน้านี้ใช้ GPS ไม่ได้ จำเส้นทางได้ในแอปที่ติดตั้ง"); return; }
    const dr = resume ? readJSON("trkDraft", null) : null;
    if (!resume) { const old = readJSON("trkDraft", null); if (old && old.p) { const R0 = { t0: old.t0 || Date.now(), P: trkUnpack(old.p), M: Array.isArray(old.m) ? old.m : [], dist: (old.km || 0) * 1000 };
      if (R0.P.length >= 5 && R0.dist >= 200) trkSave(R0, "เส้นที่จำ " + trkWhen(R0.t0) + " (ค้าง)"); else lsDel("trkDraft"); } }
    TRK.rec = { t0: dr && dr.t0 || Date.now(), P: dr ? trkUnpack(dr.p) : [], M: dr && Array.isArray(dr.m) ? dr.m : [], dist: dr && dr.km ? dr.km * 1000 : 0, acc: null, err: null };
    try { TRK.rec.watch = navigator.geolocation.watchPosition(recFix, e => { if (TRK.rec) { TRK.rec.err = e && e.code; trkBar(); } }, { enableHighAccuracy: true, maximumAge: 1000, timeout: 30000 }); }
    catch (e) { TRK.rec = null; showToast("เปิด GPS ไม่ได้"); return; }
    TRK.rec.saveT = setInterval(recDraft, 20000);
    keepAwake(); unlockSound(); closeSheet(); trkBar(); trkRow();
    showToast(resume ? "จำต่อจากเดิม" : "เริ่มจำเส้นทาง เปิดแอปค้างไว้จนถึงปลายทาง");
  }
  function recFix(pos) {
    const R = TRK.rec, c = pos && pos.coords; if (!R || !c || !isFinite(c.latitude) || !isFinite(c.longitude)) return;
    R.acc = typeof c.accuracy === "number" ? c.accuracy : null; R.err = null;
    if (R.acc !== null && R.acc > 35) { trkBar(); return; } // a poor fix is not kept
    const p = [c.latitude, c.longitude], last = R.P[R.P.length - 1];
    if (!last) R.P.push(p);
    else { const d = hav(last, p); if (d >= 10) { R.P.push(p); R.dist += d; } }
    trkBar();
  }
  function recDraft() { const R = TRK.rec; if (!R || !R.P.length) return; lsSet("trkDraft", JSON.stringify({ t0: R.t0, p: trkPack(R.P), m: R.M, km: R.dist / 1000 })); }
  function recEnd() { const R = TRK.rec; if (!R) return null; try { navigator.geolocation.clearWatch(R.watch); } catch (e) { /* none */ } clearInterval(R.saveT); TRK.rec = null; trkBar(); trkRow(); return R; }
  function recMarkSheet() {
    const R = TRK.rec; if (!R) return;
    const quick = ["เลี้ยวซ้าย", "เลี้ยวขวา", "ตรงไป", "ชิดซ้าย", "ชิดขวา", "กลับรถ", "ทางเข้า / ประตู", "ระวังสะพาน ความสูง", "ทางชัน ใช้เกียร์ต่ำ", "ด่านชั่ง / จุดจอด"];
    openSheet(`<h3>จดจุดสำคัญตรงนี้</h3><p class="note">ตอนขับเองแอปจะอ่านให้ฟังก่อนถึงจุดนี้ แตะคำสั้นๆ หรือพิมพ์เอง (กดไมค์บนแป้นพิมพ์พูดแทนพิมพ์ได้)</p>
      <div class="seg trkq">${quick.map(q => `<button class="pill" type="button" data-q="${esc(q)}">${esc(q)}</button>`).join("")}</div>
      <input class="field" id="trkMarkIn" maxlength="80" placeholder="เช่น เลี้ยวซ้ายหลังปั๊ม ปตท." autocomplete="off">
      <button class="btn big wide" type="button" id="trkMarkOk">จดไว้</button>`, root => {
      const inp = root.querySelector("#trkMarkIn"), at = Math.max(0, R.P.length - 1);
      root.querySelectorAll("[data-q]").forEach(b => b.addEventListener("click", () => { inp.value = (inp.value ? inp.value + " " : "") + b.dataset.q; inp.focus(); }));
      root.querySelector("#trkMarkOk").addEventListener("click", () => { const x = inp.value.trim(); if (!x) { inp.focus(); return; }
        if (TRK.rec) { TRK.rec.M.push({ i: at, x }); recDraft(); } closeSheet(); chime("info"); showToast("จดแล้ว: " + x); trkBar(); });
    });
  }
  function recFinish() {
    const R = TRK.rec; if (!R) return;
    if (R.P.length < 5 || R.dist < 200) { recEnd(); lsDel("trkDraft"); showToast("สั้นเกินไป ไม่เก็บ"); return; }
    if (trkSave(R, "เส้นที่จำ " + trkWhen(R.t0))) recEnd();
  }
  function recStopSheet() {
    const R = TRK.rec; if (!R) return;
    if (R.P.length < 5 || R.dist < 200) {
      openSheet(`<h3>จบการจำเส้นทาง</h3><p>ยังจำได้แค่ ${kmTxt(R.dist)} สั้นเกินไปที่จะเก็บไว้นำทาง</p><button class="btn big wide" type="button" id="trkDrop">เลิกจำ ไม่เก็บ</button>`, root => {
        root.querySelector("#trkDrop").addEventListener("click", () => { recEnd(); lsDel("trkDraft"); closeSheet(); });
      }); return;
    }
    const def = "เส้นที่จำ " + trkWhen(R.t0);
    openSheet(`<h3>จบการจำเส้นทาง</h3><p>${kmTxt(R.dist)} · ${Math.round((Date.now() - R.t0) / 60000)} นาที · จดไว้ ${R.M.length} จุด</p>
      <label class="tlabel" for="trkName">ตั้งชื่อ</label><input class="field" id="trkName" maxlength="60" value="${esc(def)}" autocomplete="off">
      <button class="btn big wide" type="button" id="trkSave">เก็บเส้นนี้</button><button class="btn wide" type="button" id="trkMore">ยังไม่จบ จำต่อ</button>`, root => {
      root.querySelector("#trkMore").addEventListener("click", closeSheet);
      root.querySelector("#trkSave").addEventListener("click", () => { if (trkSave(TRK.rec || R, root.querySelector("#trkName").value.trim() || def)) { recEnd(); closeSheet(); } });
    });
  }

  // keep a recorded way: true when it is in the phone's storage (the draft goes then)
  function trkSave(R, n) {
    const id = "t" + Date.now().toString(36), body = JSON.stringify({ p: trkPack(R.P), m: R.M });
    if (!lsSet("trk:" + id, body)) { showToast("ที่เก็บในเครื่องเต็ม ลบเส้นเก่าที่ไม่ใช้ก่อน แล้วเก็บอีกครั้ง"); return false; }
    const l = trkList(); l.unshift({ id, n, km: Math.round(R.dist) / 1000, at: R.t0, np: R.P.length, nm: R.M.length });
    if (!lsSet("trkList", JSON.stringify({ l }))) { lsDel("trk:" + id); showToast("ที่เก็บในเครื่องเต็ม ลบเส้นเก่าที่ไม่ใช้ก่อน"); return false; }
    lsDel("trkDraft"); showToast("เก็บแล้ว: " + n); trkRow(); return true;
  }
  // ---------- driving a recorded way ----------
  function trkLoad(id) {
    let o = null; try { o = JSON.parse(store.get("trk:" + id, "null")); } catch (e) { o = null; }
    return o && o.p ? { P: trkUnpack(o.p), M: Array.isArray(o.m) ? o.m : [] } : null;
  }
  // the turns of a recorded way: where it changes direction by 50° or more between 25 m before and 25 m after (a turn at a junction;
  // a highway's bend or a ramp's loop turns less over 50 m), one per 50 m (the sharpest); 150° or more is a U-turn
  function trkTurns(P, cum) {
    const N = P.length, idx = s => { let lo = 0, hi = N - 1; while (lo < hi) { const m = (lo + hi) >> 1; if (cum[m] < s) lo = m + 1; else hi = m; } return lo; }, C = [];
    for (let i = 1; i < N - 1; i++) {
      const s = cum[i]; if (s < 30 || cum[N - 1] - s < 25) continue;
      const ib = Math.min(i - 1, idx(s - 25)), ia = Math.max(i + 1, idx(s + 25));
      let dl = brgOf(P[i], P[ia]) - brgOf(P[ib], P[i]); dl = ((dl + 540) % 360) - 180;
      if (Math.abs(dl) >= 50) C.push({ i, s, dl });
    }
    const T = [];
    C.forEach(c => { const l = T[T.length - 1]; if (l && c.s - l.s < 50) { if (Math.abs(c.dl) > Math.abs(l.dl)) Object.assign(l, c); } else T.push(Object.assign({}, c)); });
    T.forEach(t => { t.w = Math.abs(t.dl) >= 150 ? "กลับรถ" : t.dl > 0 ? "เลี้ยวขวา" : "เลี้ยวซ้าย"; });
    return T;
  }
  // nearest point of the way between points a and b: { i (segment start), s (metres along), dist (m) }
  function trkNear(R, p, a, b) {
    const kx = Math.cos(p[0] * Math.PI / 180) * 111320, ky = 110574; let best = null;
    for (let i = Math.max(0, a); i < Math.min(R.P.length - 1, b); i++) {
      const A = R.P[i], B = R.P[i + 1], ax = (A[1] - p[1]) * kx, ay = (A[0] - p[0]) * ky, dx = (B[1] - A[1]) * kx, dy = (B[0] - A[0]) * ky, l2 = dx * dx + dy * dy || 1;
      const f = Math.max(0, Math.min(1, -(ax * dx + ay * dy) / l2)), dd = Math.hypot(ax + f * dx, ay + f * dy);
      if (!best || dd < best.dist) best = { i, s: R.cum[i] + f * (R.cum[i + 1] - R.cum[i]), dist: dd };
    }
    return best || { i: 0, s: 0, dist: 1e9 };
  }
  // the app's own trip along the way where it runs on the app's roads: from the first point of the way within 60 m of them to the last
  function trkPlan(R) {
    const N = R.P.length, near = i => { const w = RT_NET.where(R.P[i][0], R.P[i][1], 60); return w ? { w, i } : null; };
    let a = null, b = null;
    for (let i = 0; i < N && !a; i += 15) a = near(i);
    for (let i = N - 1; i >= 0 && !b; i -= 15) b = near(i);
    if (!a || !b || b.i - a.i < 30) return false;
    const a2 = near(Math.min(N - 1, a.i + 15)), e0 = NET.edges[a.w.id]; if (!e0) return false;
    let dir = a2 && a2.w.id === a.w.id ? (a2.w.d >= a.w.d ? 1 : -1) : 0;
    if (!dir) dir = Math.abs(((brgOf(R.P[a.i], R.P[Math.min(N - 1, a.i + 5)]) - a.w.brg + 540) % 360) - 180) < 90 ? 1 : -1;
    const o = { id: a.w.id, d: Math.max(0, Math.min(e0.L, a.w.d)), dirs: [dir], gps: false };
    let pl = mapPtPlace(b.w.id, Math.max(0, Math.min(NET.edges[b.w.id].L, b.w.d)));
    store.set("mapPt", JSON.stringify(pl.mp)); RT_NET.setMapPt(pl.mp); PLACES = null; MP.PL = null; pl = netPlaces().find(p => p.key === "p:mp");
    const w = pl && wayTo(o, pl); if (!w || w.len <= 0.3) return false;
    goWay(w, pl, o); return true;
  }
  function rpStart(id, rev) {
    if (TRK.rec) { showToast("กำลังจำเส้นทางอยู่ จบก่อนแล้วค่อยนำทาง"); return; }
    const meta = trkList().find(x => x.id === id), o = meta && trkLoad(id); if (!o || o.P.length < 2) { showToast("เปิดเส้นนี้ไม่ได้"); return; }
    let P = o.P, M = o.M.filter(m => m && m.x && m.i >= 0 && m.i < P.length);
    if (rev) { const n = P.length; P = P.slice().reverse(); M = M.map(m => ({ i: n - 1 - m.i, x: m.x })); }
    const cum = [0]; for (let i = 1; i < P.length; i++) cum.push(cum[i - 1] + hav(P[i - 1], P[i]));
    const R = { id, n: meta.n + (rev ? " (ขากลับ)" : ""), P, cum, k: 0, s: 0, off: false, offN: 0, said: new Set(), done: false, dist: 0 };
    R.T = trkTurns(P, cum);
    // the notes: on the turn they belong to (within 80 m), else read on their own 200 m before
    R.M = [];
    M.forEach(m => { const s = cum[m.i], t = R.T.find(t => Math.abs(t.s - s) <= 80); if (t) t.mk = (t.mk ? t.mk + " " : "") + m.x; else R.M.push({ s, x: m.x }); });
    closeSheet();
    let planned = false; try { planned = trkPlan(R); } catch (e) { planned = false; }
    if (PREVIEW) { showToast("หน้านี้เป็นตัวอย่าง ใช้ GPS ไม่ได้"); return; }
    startGps(); TRK.rp = R; trkBar(); trkRow();
    showToast("นำทางตามเส้นที่จำ: " + R.n + (planned ? "" : " (ทางนี้ไม่มีถนนในแอป แอปบอกทางตามที่จำไว้อย่างเดียว)"));
  }
  function rpEnd() { if (TRK.rp && TRK.rp.builtin) G.tailOff = TRK.rp.id; TRK.rp = null; trkBar(); trkRow(); } // (v4.50: the way in, stopped by hand, stays off this trip)
  function rpFix(pos) {
    const R = TRK.rp, c = pos && pos.coords; if (!R || !c || !isFinite(c.latitude)) return;
    const p = [c.latitude, c.longitude], acc = typeof c.accuracy === "number" ? c.accuracy : 20;
    // on the way: near where it was (a window ahead, so a way that comes back along itself is followed in order), else anywhere on it
    let b = trkNear(R, p, R.k - 20, R.k + 400);
    if (b.dist > 150) { const g = trkNear(R, p, 0, R.P.length); if (g.dist < b.dist - 50) b = g; }
    R.dist = b.dist;
    const lim = Math.max(50, acc + 25);
    R.offN = b.dist > lim ? R.offN + 1 : 0;
    if (!R.off && R.offN >= 3) { R.off = true; say(R.offSay || "ออกนอกเส้นที่จำไว้", false, "warn"); }
    else if (R.off && b.dist <= Math.max(35, acc + 10)) { R.off = false; R.offN = 0; chime("info"); }
    if (!R.off) { R.k = b.i; R.s = b.s; }
    const end = R.cum[R.cum.length - 1];
    if (!R.off && !R.done) {
      const v = G.speed || 0, far = v >= 50 ? 400 : v >= 30 ? 250 : 150;
      const T = R.T.find(t => t.s - R.s > -15 && !R.said.has("n" + t.s));
      if (T) {
        const a = T.s - R.s, nx = R.T.find(t => t.s > T.s && t.s - T.s <= 150), tail = nx ? " แล้ว" + nx.w : "";
        if (a <= far && a > 120 && !R.said.has("f" + T.s)) { R.said.add("f" + T.s); say(`อีก ${Math.max(50, Math.round(a / 50) * 50)} เมตร ${T.w}${tail}${T.mk ? " " + T.mk : ""}`, true, "info"); }
        else if (a <= 70) { R.said.add("n" + T.s); R.said.add("f" + T.s); say(T.w + tail, true, "info"); }
      }
      R.M.forEach(m => { const a = m.s - R.s; if (a <= 200 && a > -20 && !R.said.has("m" + m.s)) { R.said.add("m" + m.s); say((a > 60 ? `อีก ${Math.round(a / 50) * 50 || 50} เมตร ` : "") + m.x, true, "info"); } });
      if (end - R.s <= 40) { R.done = true; if (R.endSay !== "") say(R.endSay || "ถึงปลายทางที่จำไว้", true, "info"); } // (v4.75: a way out's last turn is its end)
    }
    trkBar();
  }
  // the bar over the road picture while recording or following a recorded way
  function trkBar() {
    const el = $("trkBar"); if (!el) return;
    const R = TRK.rec, Q = TRK.rp;
    if (!R && !Q) { el.hidden = true; el.innerHTML = ""; document.body.classList.remove("trk-on"); return; }
    el.hidden = false; document.body.classList.add("trk-on");
    if (R) {
      const gps = R.err ? "ไม่มีสัญญาณ GPS" : R.acc === null ? "รอ GPS…" : "GPS ±" + Math.round(R.acc) + " ม.";
      el.dataset.state = "rec";
      el.innerHTML = `<span class="tb-txt"><b><i class="dot"></i>กำลังจำทาง ${kmTxt(R.dist)}</b><small>${Math.round((Date.now() - R.t0) / 60000)} นาที · จด ${R.M.length} จุด · ${gps}</small></span>
        <button type="button" class="btn" data-trk="mark">จดจุด</button><button type="button" class="btn" data-trk="stop">จบ</button>`;
      return;
    }
    const end = Q.cum[Q.cum.length - 1], nx = Q.T.find(t => t.s - Q.s > -15 && !Q.said.has("n" + t.s));
    el.dataset.state = Q.off ? "off" : "rp";
    const line = !G.mode ? "กดเริ่มขับเพื่อให้แอปบอกทาง" : Q.done ? (Q.builtin ? "ถึงแล้ว" : "ถึงปลายทางที่จำไว้") : Q.off ? `${Q.builtin ? "นอกเส้นทาง" : "นอกเส้นที่จำไว้"} ห่าง ${kmTxt(Q.dist)}` : nx ? `อีก ${kmTxt(Math.max(0, nx.s - Q.s))} ${nx.w}` : "ตามเส้นไปเรื่อยๆ";
    el.innerHTML = `<span class="tb-txt"><b>${esc(line)}</b><small>${esc(Q.n)} · เหลือ ${kmTxt(Math.max(0, end - Q.s))}</small></span><button type="button" class="btn" data-trk="rpstop">เลิกตามเส้น</button>`;
  }
  function trkRow() {
    const b = $("trkBtn"), r = $("trkRecBtn"), n = trkList().length;
    // the same button stops it: "● จำทาง" <-> "■ จบ" (the bar over the road picture has จบ too)
    if (r) { r.textContent = TRK.rec ? "■ จบ" : "● จำทาง"; r.disabled = !!TRK.rp; r.setAttribute("aria-label", TRK.rec ? "จบการจำเส้นทาง เก็บไว้" : "เริ่มจำเส้นทาง"); }
    if (b) b.textContent = TRK.rp ? "ตาม: " + TRK.rp.n : n ? `เส้นที่จำไว้ ${n}` : "เส้นที่จำไว้";
  }
  function trkSheet() {
    S.sheet = "trk";
    const l = trkList(), dr = !TRK.rec && readJSON("trkDraft", null);
    const rows = l.map(x => `<li class="trk-item"><div><b>${esc(x.n)}</b><small>${fmt(x.km || 0, (x.km || 0) < 10 ? 1 : 0)} กม. · จด ${x.nm || 0} จุด · ${trkWhen(x.at)}</small></div>
      <div class="trk-act"><button class="btn" type="button" data-go="${esc(x.id)}">ขับตามเส้นนี้</button><button class="btn" type="button" data-back="${esc(x.id)}">ขากลับ</button><button class="btn" type="button" data-ren="${esc(x.id)}" aria-label="เปลี่ยนชื่อ ${esc(x.n)}">เปลี่ยนชื่อ</button><button class="btn" type="button" data-del="${esc(x.id)}" aria-label="ลบ ${esc(x.n)}">ลบ</button></div></li>`).join("");
    openSheet(`<h3>จำเส้นทาง</h3>
      <p class="note">รอบนั่งไปดูทาง: กดเริ่มจำ แอปเก็บทางที่รถวิ่งจริงจาก GPS (ซอย ลานโรงงาน ในท่าเรือ ก็จำได้) แตะ "จดจุด" ตรงที่ต้องจำ เช่น เลี้ยวหลังปั๊ม เข้าประตูไหน รอบขับเอง: เลือกเส้น แอปบอกก่อนเลี้ยว อ่านที่จดไว้ และเตือนถ้าออกนอกเส้น</p>
      ${dr && dr.p ? `<div class="trk-draft"><b>มีเส้นที่จำค้างไว้ ${fmt(dr.km || 0, 1)} กม.</b><div class="trk-act"><button class="btn" type="button" data-dr="resume">จำต่อ</button><button class="btn" type="button" data-dr="save">เก็บเลย</button><button class="btn" type="button" data-dr="drop">ทิ้ง</button></div></div>` : ""}
      ${TRK.rec ? "" : `<button class="btn big wide" type="button" id="trkNew"${TRK.rp ? " disabled" : ""}>เริ่มจำเส้นทางใหม่</button>`}
      ${l.length ? `<ul class="trk-list">${rows}</ul>` : `<p class="note">ยังไม่มีเส้นที่จำไว้</p>`}
      <p class="note">ช่วงที่แอปมีข้อมูลถนน การเตือนทางชัน โค้งอันตราย น้ำมัน ยังทำงานตามปกติ ช่วงที่ไม่มีข้อมูล แอปบอกได้แค่ทางเลี้ยวกับที่จดไว้ เปิดแอปค้างหน้าจอไว้ระหว่างจำและระหว่างนำทาง</p>`, root => {
      const nw = root.querySelector("#trkNew"); if (nw) nw.addEventListener("click", () => recStart(false));
      root.querySelectorAll("[data-go]").forEach(b => b.addEventListener("click", () => rpStart(b.dataset.go, false)));
      root.querySelectorAll("[data-back]").forEach(b => b.addEventListener("click", () => rpStart(b.dataset.back, true)));
      root.querySelectorAll("[data-ren]").forEach(b => b.addEventListener("click", () => trkRename(b.dataset.ren)));
      root.querySelectorAll("[data-del]").forEach(b => b.addEventListener("click", () => {
        if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "แตะอีกครั้งเพื่อลบ"; return; }
        const id = b.dataset.del; lsDel("trk:" + id); lsSet("trkList", JSON.stringify({ l: trkList().filter(x => x.id !== id) })); if (TRK.rp && TRK.rp.id === id) rpEnd(); trkRow(); trkSheet();
      }));
      root.querySelectorAll("[data-dr]").forEach(b => b.addEventListener("click", () => {
        const k = b.dataset.dr;
        if (k === "resume") recStart(true);
        else if (k === "drop") { lsDel("trkDraft"); trkSheet(); }
        else { const d = readJSON("trkDraft", null); if (!d) return; const R = { t0: d.t0 || Date.now(), P: trkUnpack(d.p), M: Array.isArray(d.m) ? d.m : [], dist: (d.km || 0) * 1000 };
          if (R.P.length < 5 || R.dist < 200) { lsDel("trkDraft"); showToast("สั้นเกินไป ไม่เก็บ"); trkSheet(); return; }
          if (trkSave(R, "เส้นที่จำ " + trkWhen(R.t0))) trkSheet(); }
      }));
    });
  }
  function trkRename(id) {
    const x = trkList().find(t => t.id === id); if (!x) return;
    openSheet(`<h3>เปลี่ยนชื่อเส้น</h3><input class="field" id="trkRename" maxlength="60" value="${esc(x.n)}" autocomplete="off"><button class="btn big wide" type="button" id="trkRenOk">บันทึกชื่อ</button>`, root => {
      const inp = root.querySelector("#trkRename");
      root.querySelector("#trkRenOk").addEventListener("click", () => { const n = inp.value.trim(); if (!n) { inp.focus(); return; }
        lsSet("trkList", JSON.stringify({ l: trkList().map(t => t.id === id ? Object.assign({}, t, { n }) : t) })); trkSheet(); });
    });
  }
  { const b = $("trkBtn"); if (b) b.addEventListener("click", trkSheet); }
  { const b = $("trkRecBtn"); if (b) b.addEventListener("click", () => { if (TRK.rec) recFinish(); else recStart(false); }); }
  { const el = $("trkBar"); if (el) el.addEventListener("click", e => { const b = e.target.closest("[data-trk]"); if (!b) return; const k = b.dataset.trk;
      if (k === "mark") recMarkSheet(); else if (k === "stop") recFinish(); else if (k === "rpstop") rpEnd(); }); }
  setInterval(() => { if (TRK.rec) trkBar(); }, 30000);
  trkRow();
  window.__trk = { TRK, trkTurns, trkPack, trkUnpack, trkList, trkSave, trkSheet, trkRename, recFinish, coastSim, coastCheck, coastNext, rpStart, rpEnd, recStart, recEnd, recFix, rpFix };
  // ===================== v4.50: the way in past the end of the app's roads (add_data450.py, netdata/v450; OSRM 6 Nov 2026) =====================
  // { place id: { p: lat/lon × 1e5 as differences "dy,dx;" (rec.js trkPack), t: [[metres along, what to say]], L: metres, say: at the end } }
  // (v4.59, netdata/v459 add_port459.py) the customs house is on T59 (ถนนเมืองใหม่กลาง) now: no way in; the LCMT gate's starts at T59's end
  // (v4.66, netdata/v466 add_port466.py) the terminals' gates A1 .. D3 (the user's pins, 20 Nov 2026), each from T59's end as the LCMT gate (A0)
  const TAILS = {"x-lcb-lcmt": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;109,-62;6,-3;4,-3;66,-43;120,-68;85,-48", "t": [[1054, "สุดทาง เลี้ยวขวา"]], "L": 1553, "say": "ถึงประตู แอลซีเอ็มที ท่าเรือแหลมฉบัง อยู่ซ้ายมือ"}, "x-lcb-a1": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;12,-7;106,-65;210,-122;77,-46;25,-14;287,-171;84,-50;-15,-19;-3,-4;-69,-92;-137,-181;-33,-43;-216,-285;-25,-33;-38,-55;-11,-15;-28,-36;-17,-11;-16,-5;-31,-4;-32,-11;-27,-16;-12,-13;-52,31", "t": [[602, "เลี้ยวขวา"], [1651, "เลี้ยวซ้าย"], [2696, "เบี่ยงซ้าย"], [2863, "เลี้ยวซ้าย"]], "L": 2930, "say": "ถึงทางเข้าลาน เอ หนึ่ง ท่าเรือแหลมฉบัง อยู่ขวามือ"}, "x-lcb-a2": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;12,-7;106,-65;210,-122;77,-46;25,-14;287,-171;84,-50;-15,-19;-3,-4;-69,-92;-137,-181;-33,-43;-216,-285;-25,-33;-38,-55;-11,-15;-28,-36;-17,-11;-16,-5;-31,-4;-32,-11;-27,-16;-12,-13;-14,-16;-83,-109;-9,-10;-9,-8;-18,-14;-55,-44;-83,-65;-4,-3;-35,-27;-4,-2;-4,0;-5,1;-28,16;-8,5", "t": [[602, "เลี้ยวขวา"], [1651, "เลี้ยวซ้าย"], [2696, "เบี่ยงซ้าย"]], "L": 3399, "say": "ถึงทางเข้าลาน เอ สอง ท่าเรือแหลมฉบัง"}, "x-lcb-b1": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;14,-9;44,-27;6,-3", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [1917, "เลี้ยวขวา"]], "L": 2000, "say": "ถึงทางเข้าลาน บี หนึ่ง ท่าเรือแหลมฉบัง"}, "x-lcb-b2": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;13,-9;55,-30;46,-27;3,-1;2,0;1,0;2,2;1,2;0,2;0,3;-2,3;-47,28;-3,1", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [2472, "เลี้ยวขวา"], [2638, "เลี้ยวขวา"]], "L": 2702, "say": "ถึงทางเข้าลาน บี สอง ท่าเรือแหลมฉบัง"}, "x-lcb-b3": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;-42,-73;-86,-153;-8,-14;12,-7;55,-30", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [2772, "เลี้ยวขวา"]], "L": 2857, "say": "ถึงทางเข้าลาน บี สาม ท่าเรือแหลมฉบัง"}, "x-lcb-b4": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;-42,-73;-86,-153;-8,-14;-40,-70;-89,-156;-1,-2;-6,-11;10,-6;55,-33;35,-21;7,13;-34,19", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [3071, "เลี้ยวขวา"], [3200, "สุดทาง เลี้ยวขวา"], [3216, "เลี้ยวขวา"]], "L": 3260, "say": "ถึงทางเข้าลาน บี สี่ ท่าเรือแหลมฉบัง"}, "x-lcb-b5": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;-42,-73;-86,-153;-8,-14;-40,-70;-89,-156;-1,-2;-6,-11;-5,-9;-26,-45;-12,-21;-18,-32;-2,-8;-5,-6;-13,-9;-10,-15;-6,-13;-5,-17;-5,-36;6,3", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"]], "L": 3342, "say": "ถึงทางเข้าลาน บี ห้า ท่าเรือแหลมฉบัง อยู่ซ้ายมือ"}, "x-lcb-c1c2": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;-42,-73;-86,-153;-8,-14;-40,-70;-89,-156;-1,-2;-6,-11;-5,-9;-26,-45;-12,-21;-10,-7;-14,0;-11,2;-45,25;-28,19;-6,8;-2,14;4,38;-16,-57;-12,-17;-42,-157;-8,-23;-28,-48;-14,-14;-7,-3;-20,3;-9,5;-3,6;0,9;7,26;62,221;4,14;2,9;111,390;39,133;59,205;6,21;-13,4;-87,28;-1,0", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [3166, "เบี่ยงซ้าย"], [3369, "เลี้ยวขวา"], [4950, "เลี้ยวขวา"]], "L": 5068, "say": "ถึงทางเข้าลาน ซี หนึ่ง ซี สอง ท่าเรือแหลมฉบัง"}, "x-lcb-c3": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-9,-15;-11,-18;-1,-3;-6,-21;-18,-31;-55,-95;-17,-31;-52,-90;-33,-57;-373,225;-14,8;-12,-22;-90,-158;-56,-96;-7,-13;-37,-65;-65,-114;-39,-66;-105,-183;-8,-13;-42,-73;-86,-153;-8,-14;-40,-70;-89,-156;-1,-2;-6,-11;-5,-9;-26,-45;-12,-21;-10,-7;-14,0;-11,2;-45,25;-28,19;-6,8;-2,14;4,38;-16,-57;-12,-17;-42,-157;-8,-23;-28,-48;-14,-14;-7,-3;-20,3;-9,5;-3,6;0,9;7,26;62,221;4,14;-12,6;-86,28;-23,8;-3,-1;-2,-1;-2,-3;-1,-3;0,-2;0,-3;2,-3;2,-2;22,-7;6,-2", "t": [[1054, "สุดทาง เลี้ยวซ้าย"], [1553, "สุดทาง เลี้ยวขวา"], [3166, "เบี่ยงซ้าย"], [3369, "เลี้ยวขวา"], [4095, "เลี้ยวขวา"], [4237, "สุดทาง เลี้ยวขวา"], [4263, "เลี้ยวขวา"]], "L": 4295, "say": "ถึงทางเข้าลาน ซี สาม ท่าเรือแหลมฉบัง อยู่ขวามือ"}, "x-lcb-d1": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-158,94;-47,30;-27,18;-53,28;-34,20;-47,30;-9,6;-10,7;-182,109;-23,13;-35,20;-99,63;-108,63;-21,11;-26,8;-44,13;-39,9;-9,6;-2,4;-3,4;-5,2;-4,1;-5,-1;-4,-2;-14,2;-38,12;-80,24;-91,26;-80,26;-83,22;-69,18;-183,59;-85,25;-90,24;-41,12;-48,16;-75,20;-86,26;-104,33;-88,27;-10,3;-56,-195;-45,-161;-22,-77;-7,-27;-31,-111;-6,-18;-6,-24;-62,-216;-39,-132;12,-3;3,11", "t": [[602, "เลี้ยวซ้าย"], [1783, "ทางแยก ชิดขวา"], [1845, "เลี้ยวขวา"], [1870, "ทางแยก ชิดซ้าย"], [4420, "กลับรถ"]], "L": 4447, "say": "ถึงทางเข้าลาน ดี หนึ่ง ท่าเรือแหลมฉบัง อยู่ซ้ายมือ"}, "x-lcb-d2": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-158,94;-47,30;-27,18;-53,28;-34,20;-47,30;-9,6;-10,7;-182,109;-23,13;-35,20;-99,63;-108,63;-21,11;-26,8;-44,13;-39,9;-9,6;-2,4;-3,4;-5,2;-4,1;-5,-1;-4,-2;-14,2;-38,12;-80,24;-91,26;-80,26;-83,22;-69,18;-183,59;-85,25;-90,24;-41,12;-48,16;-75,20;-86,26;-104,33;-88,27;-10,3;-56,-195;-45,-161;-22,-77;-7,-27;-31,-111;-6,-18;-6,-24;-62,-216;-39,-132;-111,-390;-4,-11;-3,-13;-36,-122;12,-4;39,135", "t": [[602, "เลี้ยวซ้าย"], [1783, "ทางแยก ชิดขวา"], [1845, "เลี้ยวขวา"], [1870, "ทางแยก ชิดซ้าย"], [5026, "กลับรถ"]], "L": 5193, "say": "ถึงทางเข้าลาน ดี สอง ท่าเรือแหลมฉบัง อยู่ซ้ายมือ"}, "x-lcb-d3": {"p": "1307522,10090864;-23,-32;-10,-15;-7,-11;-20,-35;-60,-91;-37,-62;-10,-16;-8,-13;-48,-74;-62,-94;-14,-21;-158,94;-47,30;-27,18;-53,28;-34,20;-47,30;-9,6;-10,7;-182,109;-23,13;-35,20;-99,63;-108,63;-21,11;-26,8;-44,13;-39,9;-9,6;-2,4;-3,4;-5,2;-4,1;-5,-1;-4,-2;-14,2;-38,12;-80,24;-91,26;-80,26;-83,22;-69,18;-183,59;-85,25;-90,24;-41,12;-48,16;-75,20;-86,26;-104,33;-88,27;-10,3;-56,-195;-45,-161;-22,-77;-7,-27;-31,-111;-6,-18;-6,-24;-62,-216;-39,-132;-111,-390;-4,-11;-3,-13;-36,-122;-85,-301;-40,-143;-59,-197;1,-7;3,-3;6,1;2,5;50,167", "t": [[602, "เลี้ยวซ้าย"], [1783, "ทางแยก ชิดขวา"], [1845, "เลี้ยวขวา"], [1870, "ทางแยก ชิดซ้าย"]], "L": 5964, "say": "ถึงทางเข้าลาน ดี สาม ท่าเรือแหลมฉบัง อยู่ซ้ายมือ"}};
  // (v4.75, user 3 Dec 2026 18:16 "เพิ่มทางมาจุดนี้และออกจากจุดนี้หน่อย จุดนี้ต้องมาโหลดน้ำมันทุกวัน") the loading point at Map Ta Phut (x-mtp-wait,
  // the user's pin): the way in from Hwy 363 westbound (a left turn into the road south of it, its turn right 1.7 km on, the road's end by
  // the loading point) — netdata/v475 tails475.py on the OSM file's roads; "off": said when the truck leaves it
  TAILS["x-mtp-wait"] = {"p": "1269248,10116683;-18,-168;-72,-24;-7,-2;-34,-12;-25,-6;-26,-1;-42,9;-126,30;-42,9;-13,1;-59,8;-9,1;-67,6;-27,4;-17,5;-43,12;-42,16;-75,30;-87,36;-9,6;-45,24;-77,51;-41,24;-57,30;-65,33;-3,1;-47,23;-6,3;-19,9;-10,5;-34,17;-228,116;5,-104;29,-198;4,-10;5,-17;4,-13;27,-59;84,-197;20,-42;30,-70;7,-15;81,-181;2,-5;1,-1;20,-64;12,-55;8,-59", "t": [[183, "เลี้ยวซ้าย"], [1925, "เลี้ยวขวา"]], "L": 3179, "say": "ถึงจุดรอโหลดน้ำมัน มาบตาพุด อยู่ข้างหน้า", "off": "ออกนอกทางเข้าจุดโหลด"};
  // (v4.75) the way out of a place to the app's roads: from the road by the loading point to 363 (id: the section, d: its km where the way
  // out comes to it; hF: the section's bearing there going forward). A trip planned there starts on 363 at d (ui.js origin); driving out,
  // its turns are said and the turn onto 363 the way the trip goes (endF: towards y363a, endB: towards z363) — pts.js outCheck
  const TOUT = {"x-mtp-wait": {"n": "จุดรอโหลด มาบตาพุด", "p": "1268115,10115889;-8,59;-12,55;-20,64;-1,1;-2,5;-81,181;-7,15;-30,70;-20,42;-84,197;-27,59;-4,13;-5,17;-4,10;-29,198;-5,104;228,-116;34,-17;10,-5;19,-9;6,-3;47,-23;3,-1;65,-33;57,-30;41,-24;77,-51;45,-24;9,-6;87,-36;75,-30;42,-16;43,-12;17,-5;27,-4;67,-6;9,-1;59,-8;13,-1;42,-9;126,-30;42,-9;26,1;25,6;34,12;7,2;72,24", "t": [[1254, "เลี้ยวซ้าย"]], "L": 2996, "id": "LV67", "d": 1.364, "hF": 83.4, "endF": "เลี้ยวขวา เข้าทางหลวง 363", "endB": "เลี้ยวซ้าย เข้าทางหลวง 363"}};
  // ===================== v4.50 (แม่งาน, user 6 Nov 2026 14:05 / 14:14) =====================
  // 1. จดจุด: "เวลารถหยุด อยากให้มีกดเพิ่มได้ว่าตรงนี้ไฟแดง หรืออื่นๆ" — parked (stopped 2 s while driving), a bar over the road picture:
  //    "＋ จดจุดนี้"; one tap on a kind marks the spot (where the phone is, the way the truck was going). Kept in this phone (myPts). Next
  //    time the truck comes to it going that way (a light: any way), the app says it once, "อีก 300 เมตร ไฟแดง" (a quiet "info" sentence that
  //    waits its turn), and a light marked on the route is drawn with the route's lights and counts for the light advice (rec.js coastNext).
  //    The list (trip card, "จุดที่จดไว้"): delete, and a text to send to the team, who put a real light into the app's data for everyone
  // 2. the way in past the end of the app's roads (src/tails.js, Laem Chabang port): chosen in "ไปไหน", the app's trip goes to the end of
  //    its roads; from there the way in is said as a recorded way is (rec.js rpFix: "อีก 400 เมตร ชิดขวา ขึ้นทางลาด เข้าทางหลวง 7"), its
  //    line on the 2D map. (No data on the way in: no grade, curve or crash warnings there — the GPS tag says so, as for any way in)
  var PT_KINDS = [
    { k: "sig", lbl: "ไฟแดง", say: "ไฟแดง", col: "#e5483d", ch: "ไฟ" },
    { k: "chk", lbl: "ด่านตรวจ", say: "ด่านตรวจ", col: "#2563eb", ch: "ด่าน" },
    { k: "hole", lbl: "หลุม ถนนพัง", say: "ระวังหลุม ถนนพัง", col: "#b45309", ch: "หลุม" },
    { k: "narrow", lbl: "ทางแคบ เลี้ยวยาก", say: "ทางแคบ เลี้ยวยาก", col: "#7c3aed", ch: "แคบ" },
    { k: "gate", lbl: "ที่ส่งของ ประตูเข้า", say: "ที่ส่งของ", col: "#047857", ch: "ส่ง" },
    // (v4.53, the user 7 Nov 22:24 "ข.": what the reviews of other apps ask for — the driver tells what the map has wrong; sent with the list,
    // the team puts it into the app for everyone. "wrong" is a report only: not said again when passing)
    { k: "low", lbl: "สะพานต่ำ ลอดไม่ได้", say: "ระวังสะพานต่ำ", col: "#dc2626", ch: "ต่ำ" },
    { k: "notruck", lbl: "ห้ามรถใหญ่", say: "ห้ามรถใหญ่", col: "#9f1239", ch: "ห้าม" },
    { k: "closed", lbl: "ทางปิด ซ่อมถนน", say: "ทางปิด ซ่อมถนน", col: "#ea580c", ch: "ปิด" },
    { k: "wrong", lbl: "ข้อมูลในแอปผิด", say: "", col: "#64748b", ch: "ผิด", quiet: true }
  ];
  var PT = { ver: 1, sigC: null, still: 0 };
  function ptKind(k) { return PT_KINDS.find(x => x.k === k) || { k: "other", lbl: "จุดที่จด", say: "", col: "#475569", ch: "จด" }; }
  function ptList() { const o = readJSON("myPts", null); return (o && Array.isArray(o.l) ? o.l : []).filter(x => x && isFinite(x.lat) && isFinite(x.lon)); }
  function ptPut(l) { try { localStorage.setItem("rt304_myPts", JSON.stringify({ l: l.slice(0, 500) })); } catch (e) { showToast("ที่เก็บในเครื่องเต็ม"); return false; } PT.ver++; PT.sigC = null; return true; }
  function ptLabel(p) { const K = ptKind(p.k); return p.k === "other" ? (p.x || K.lbl) : K.lbl + (p.x ? " · " + p.x : ""); }
  function ptSayOf(p) { const K = ptKind(p.k); return p.k === "other" ? (p.x || "จุดที่จดไว้") : K.say + (p.x ? " " + p.x : ""); }
  // the way the truck is going: the route's way on the route; the phone's heading when rolling; else the way it moved (its last fixes, 30 m+)
  function myHeading() {
    if (G.mode === "gps" && !G.off && !G.pending && typeof posAt === "function") { const p = posAt(sd(S.pos)); return S.dir === "S" ? p[2] : (p[2] + 180) % 360; }
    if (typeof G.hdg === "number" && isFinite(G.hdg) && (G.speed || 0) >= 10) return G.hdg;
    const T = G.trail || []; if (T.length >= 2) { const a = T[0].ll, b = T[T.length - 1].ll; if (hav(a, b) >= 30) return brgOf(a, b); }
    return typeof G.hdg === "number" && isFinite(G.hdg) ? G.hdg : null;
  }
  // where the truck is now: { ll, h } (the demo: its place on the route)
  function ptHere() {
    if (G.mode === "gps" && G.ll && G.fixAt && Date.now() - G.fixAt < 120000) return { ll: G.ll.slice(), h: myHeading() };
    if (G.mode === "demo" || !G.mode) { const p = posAt(sd(S.pos)); return { ll: [p[0], p[1]], h: S.dir === "S" ? p[2] : (p[2] + 180) % 360 }; }
    return null;
  }
  function ptAdd(k, x, h) {
    if (!h) return null;
    const l = ptList(), K = ptKind(k);
    // the same kind within 30 m (going the same way, but a light) is the same spot: kept once, its note and time new
    let p = l.find(q => q.k === k && hav([q.lat, q.lon], h.ll) < 30 && (k === "sig" || q.h == null || h.h == null || adiff(q.h, h.h) < 60));
    if (p) { p.t = Date.now(); if (x) p.x = x; }
    else { p = { id: "p" + Date.now().toString(36), k, lat: Math.round(h.ll[0] * 1e6) / 1e6, lon: Math.round(h.ll[1] * 1e6) / 1e6, h: h.h == null ? null : Math.round(h.h), t: Date.now(), x: x || "" }; l.unshift(p); }
    if (!ptPut(l)) return null;
    // recording a way: the spot is a note of it too
    try { if (TRK.rec) { TRK.rec.M.push({ i: Math.max(0, TRK.rec.P.length - 1), x: k === "other" ? x : K.lbl + (x ? " " + x : "") }); } } catch (e) { /* none */ }
    G.ptSaid = G.ptSaid || {}; G.ptSaid[p.id] = Date.now(); // not said right here
    try { buildPOIs(); drawView(); } catch (e) { /* none */ }
    ptRow(); return p;
  }
  function ptSheet() {
    const h = ptHere(); if (!h) { showToast("ยังไม่รู้ตำแหน่ง รอ GPS สักครู่"); return; }
    S.sheet = "pt";
    openSheet(`<h3>จดจุดนี้</h3><p class="note">แตะครั้งเดียว จดเลย · รอบหน้าผ่านตรงนี้ แอปจะบอกก่อนถึง</p>
      <div class="ptk">${PT_KINDS.map(K => `<button class="btn" type="button" data-pk="${K.k}"><i style="background:${K.col}"></i>${esc(K.lbl)}</button>`).join("")}</div>
      <label class="tlabel" for="ptOther">อื่นๆ หรือข้อมูลที่ผิด พิมพ์เอง (ไม่ต้องก็ได้)</label><input class="field" id="ptOther" maxlength="60" placeholder="เช่น ทางเข้าโรงงานอยู่หลังปั๊ม" autocomplete="off">
      <button class="btn big wide" type="button" id="ptOk">จดไว้</button>`, root => {
      const done = p => { closeSheet(); if (!p) return; chime("info"); showToast("จดแล้ว: " + ptLabel(p)); };
      root.querySelectorAll("[data-pk]").forEach(b => b.addEventListener("click", () => done(ptAdd(b.dataset.pk, root.querySelector("#ptOther").value.trim(), h))));
      root.querySelector("#ptOk").addEventListener("click", () => { const x = root.querySelector("#ptOther").value.trim(); if (!x) { root.querySelector("#ptOther").focus(); return; } done(ptAdd("other", x, h)); });
    });
  }
  // the bar while parked on a trip
  function ptRow() {
    const el = $("ptRow"), n = ptList().length, lb = $("ptListBtn");
    if (lb) lb.textContent = n ? `จุดที่จดไว้ ${n}` : "จุดที่จดไว้";
    if (!el) return;
    const show = !!G.mode && PT.still > 0 && Date.now() - PT.still >= 2000 && !S.sheet;
    if (el.hidden === !show) return;
    el.hidden = !show; document.body.classList.toggle("pt-on", show);
    try { sizeView(); } catch (e) { /* the sign and the speed sit over the bottom panel, which is taller now */ }
  }
  function ptTick() {
    const v = G.speed;
    if (!G.mode || v === null || v === undefined) PT.still = 0;
    else if (v < 4) { if (!PT.still) PT.still = Date.now(); }
    else if (v > 8) PT.still = 0;
    ptRow();
  }
  // said once as the truck comes to a spot: within 30° of the way it is going, the spot's own way (a light: any), at 400 / 300 / 150 m by speed
  function ptCheck() {
    if (!G.mode || !G.ll) return;
    const l = ptList(); if (!l.length) return;
    const v = G.speed || 0, hd = myHeading(); G.ptSaid = G.ptSaid || {};
    const far = v >= 50 ? 400 : v >= 30 ? 300 : 150;
    l.forEach(p => {
      const d = hav(G.ll, [p.lat, p.lon]);
      if (d > 1500) { delete G.ptSaid[p.id]; return; }
      if (ptKind(p.k).quiet || G.ptSaid[p.id] || d > far + 60 || d < 25 || hd === null || v < 5) return;
      if (adiff(brgOf(G.ll, [p.lat, p.lon]), hd) > 30) return;
      if (p.k !== "sig" && p.h != null && adiff(p.h, hd) > 60) return;
      G.ptSaid[p.id] = Date.now();
      // a light the light advice has just spoken of (rec.js coastCheck: the box is up) is not said again
      if (p.k === "sig") { const b = $("coastBox"); if (b && !b.hidden) return; }
      say(`อีก ${Math.max(50, Math.round(d / 50) * 50)} เมตร ${ptSayOf(p)}`, true, "info");
    });
  }
  // the lights the driver marked on this route: S-coordinates (within 40 m of its line; one the route has within 60 m is not twice)
  function ptSigD() {
    if (!PT || !HI || !SEG || !SEG.length) return [];
    if (PT.sigC && PT.sigC.cor === COR && PT.sigC.ver === PT.ver) return PT.sigC.d;
    const have = ((COR.signals || {}).S || []).concat((COR.signals || {}).N || []), out = [];
    ptList().forEach(p => { if (p.k !== "sig") return; const q = projectU(p.lat, p.lon); if (!q || q.dist > 40) return;
      if (have.some(x => Math.abs(x - q.d) < 0.06) || out.some(x => Math.abs(x - q.d) < 0.03)) return; out.push(Math.round(q.d * 1000) / 1000); });
    PT.sigC = { cor: COR, ver: PT.ver, d: out }; return out;
  }
  // on the 2D map: each spot as a round badge with its short word (a light marked on the route: the route's own light badge is drawn too)
  function ptDraw2d(ctx, W, H, at) {
    ptList().forEach(p => { const q = at(p.lat, p.lon); if (q[0] < -20 || q[0] > W + 20 || q[1] < -20 || q[1] > H + 20) return; const K = ptKind(p.k);
      ctx.beginPath(); ctx.arc(q[0], q[1], 11, 0, Math.PI * 2); ctx.fillStyle = K.col; ctx.fill(); ctx.lineWidth = 2; ctx.strokeStyle = "#fff"; ctx.stroke();
      ctx.fillStyle = "#fff"; ctx.font = "700 10px " + V.font; ctx.textAlign = "center"; ctx.textBaseline = "middle"; ctx.fillText(K.ch, q[0], q[1] + 0.5);
      ctx.textAlign = "left"; ctx.textBaseline = "alphabetic"; });
  }
  function ptListSheet() {
    S.sheet = "ptl";
    const l = ptList(), when = ms => { const d = new Date(ms); return d.getDate() + "/" + (d.getMonth() + 1) + " " + String(d.getHours()).padStart(2, "0") + ":" + String(d.getMinutes()).padStart(2, "0"); };
    const rows = l.map(p => { const K = ptKind(p.k), far = G.ll ? " · ห่าง " + kmTxt(hav(G.ll, [p.lat, p.lon])) : "";
      return `<li class="trk-item"><div><b><i class="ptdot" style="background:${K.col}"></i>${esc(ptLabel(p))}</b><small>${when(p.t)}${far}</small></div>
        <div class="trk-act"><button class="btn" type="button" data-pdel="${esc(p.id)}">ลบ</button></div></li>`; }).join("");
    openSheet(`<h3>จุดที่จดไว้</h3><p class="note">จดตอนรถหยุด: แตะ "＋ จดจุดนี้" บนจอขับ · รอบหน้าแอปบอกก่อนถึง (เก็บในเครื่องนี้)</p>
      ${l.length ? `<ul class="trk-list">${rows}</ul><button class="btn wide" type="button" id="ptShare">ส่งให้ทีมใส่ในแอป (คัดลอกพิกัด)</button><textarea class="field" id="ptText" rows="4" readonly hidden></textarea>` : `<p class="note">ยังไม่มีจุดที่จดไว้</p>`}`, root => {
      root.querySelectorAll("[data-pdel]").forEach(b => b.addEventListener("click", () => {
        if (b.dataset.sure !== "1") { b.dataset.sure = "1"; b.textContent = "แตะอีกครั้งเพื่อลบ"; return; }
        ptPut(ptList().filter(p => p.id !== b.dataset.pdel)); try { buildPOIs(); drawView(); } catch (e) { /* none */ } ptRow(); ptListSheet(); }));
      const sh = root.querySelector("#ptShare"); if (sh) sh.addEventListener("click", () => {
        const txt = "จุดที่จดในแอปรู้ทาง\n" + ptList().map(p => `${ptLabel(p)} · ${p.lat.toFixed(6)},${p.lon.toFixed(6)}${p.h == null ? "" : " · ทิศ " + p.h + "°"} · ${when(p.t)}`).join("\n");
        const ta = root.querySelector("#ptText"); ta.value = txt; ta.hidden = false; ta.focus(); ta.select();
        const ok = () => showToast("คัดลอกแล้ว ส่งในแชตได้เลย");
        try { if (navigator.share) { navigator.share({ text: txt }).catch(() => {}); return; } } catch (e) { /* none */ }
        try { if (navigator.clipboard && navigator.clipboard.writeText) { navigator.clipboard.writeText(txt).then(ok, () => {}); return; } } catch (e) { /* none */ }
        try { if (document.execCommand("copy")) ok(); } catch (e) { /* select by hand */ }
      });
    });
  }
  // ---------- the way in past the end of the app's roads ----------
  function tailCheck() {
    if (!G.mode || TRK.rp || TRK.rec || !G.ll) return;
    const pp = destPoi(), tl = pp && TAILS[pp.id]; if (!tl || G.tailOff === pp.id) return;
    if (!(G.lastMile || (!G.off && endT() - S.pos <= 0.5))) return;
    if (!tl.P) tl.P = trkUnpack(tl.p);
    const P = tl.P, cum = [0]; for (let i = 1; i < P.length; i++) cum.push(cum[i - 1] + hav(P[i - 1], P[i]));
    const R = { id: pp.id, n: "ทางเข้า " + pp.s, P, cum, k: 0, s: 0, off: false, offN: 0, said: new Set(), done: false, dist: 0, M: [], builtin: 1,
      T: tl.t.map(x => ({ s: x[0], w: x[1] })), endSay: tl.say, offSay: tl.off || "ออกนอกเส้นทางเข้าท่าเรือ" };
    const b = trkNear(R, G.ll, 0, Math.min(P.length, 40)); if (b.dist > Math.max(60, (G.acc || 0) + 30)) return;
    R.k = b.i; R.s = b.s; TRK.rp = R; trkBar(); trkRow();
    showToast("ทางเข้า " + pp.s + " " + kmTxt(cum[cum.length - 1]) + " · แอปบอกทางให้");
  }
  // ---------- (v4.75) the way out of a place to the app's roads (src/tails.js TOUT) ----------
  // where a trip starts at such a place: the truck in its yard (350 m of the way out's start) or on the way out (60 m) — on the app's road
  // where the way out ends, either way along it (ui.js origin)
  function outAt(ll) {
    try { for (const id in TOUT) { const o = TOUT[id]; if (!o.P) o.P = trkUnpack(o.p); if (!NET.edges[o.id]) continue;
      if (hav(ll, o.P[0]) <= 350 || o.P.some(q => hav(ll, q) <= 60)) return { id: o.id, d: o.d, dirs: [1, -1], gps: true, ll, out: id }; } } catch (e) { /* none */ }
    return null;
  }
  // driving out: the trip starts where the way out ends (its start on the route within 250 m of it) and the truck is off the route on the
  // way out — its turns said as the way in's, the last the turn onto the app's road the way the trip goes. Let go once the truck is on the
  // route (the way out done, or left)
  function outCheck() {
    const Q = TRK.rp;
    if (Q && Q.out) { if ((Q.done || Q.off) && !G.off && !G.pending) { TRK.rp = null; trkBar(); trkRow(); } return; }
    if (!G.mode || Q || TRK.rec || !G.ll || !(G.off || G.pending) || !NET_ROUTE || !NET_ROUTE.segs || !NET_ROUTE.segs.length) return;
    let st; try { st = posAt(sd(S.pos)); } catch (e) { return; }
    for (const id in TOUT) {
      const o = TOUT[id]; if (G.tailOff === id) continue; if (!o.P) o.P = trkUnpack(o.p);
      const P = o.P; if (hav([st[0], st[1]], P[P.length - 1]) > 250) continue;
      const cum = [0]; for (let i = 1; i < P.length; i++) cum.push(cum[i - 1] + hav(P[i - 1], P[i]));
      const h = S.dir === "S" ? st[2] : (st[2] + 180) % 360, end = angDiff(h, o.hF) < 90 ? o.endF : o.endB, L0 = cum[cum.length - 1];
      const R = { id, n: "ทางออก " + o.n, P, cum, k: 0, s: 0, off: false, offN: 0, said: new Set(), done: false, dist: 0, M: [], builtin: 1, out: 1,
        T: o.t.map(x => ({ s: x[0], w: x[1] })).concat([{ s: L0, w: end }]), endSay: "", offSay: "ออกนอกทางออก" };
      const b = trkNear(R, G.ll, 0, P.length); if (b.dist > Math.max(60, (G.acc || 0) + 30)) continue;
      R.k = b.i; R.s = b.s; TRK.rp = R; trkBar(); trkRow();
      showToast("ทางออก " + o.n + " " + kmTxt(L0 - b.s) + " · แอปบอกทางให้"); return;
    }
  }
  setInterval(ptTick, 1000);
  { const b = $("ptBtn"); if (b) b.addEventListener("click", ptSheet); }
  { const b = $("ptListBtn"); if (b) b.addEventListener("click", ptListSheet); }
  // (v4.50, user "ลดเหลือแค่ 2 D พอ") the road picture opens in 2D; (v4.58, user 12 Nov 2026 08:46 "ตัด 3D ออกทั้งหมด") there is no 3D any more
  // (v4.58, user 12 Nov 2026 08:46 "จำความเร็วสูงสุดที่ 60") a phone that has run the app before (view450 is there from v4.50 on) gets its top
  // speed set to 60 once, unless it is set lower already; a new phone keeps the legal default (set it under ตั้งค่าเพิ่มเติม)
  if (store.get("vmax458", "") !== "1") { const ran = store.get("view450", "") === "1"; store.set("vmax458", "1"); if (ran && !(CFG.vMax && CFG.vMax <= 60)) { CFG.vMax = 60; const c2 = readJSON("cfg2", {}); c2.vMax = 60; store.set("cfg2", JSON.stringify(c2)); try { onVehicleChange(); } catch (e) { /* none */ } } }
  store.set("view450", "1"); if (S.view !== "2d") { S.view = "2d"; store.set("view", "2d"); }
  ptRow();
  try { buildPOIs(); drawView(); } catch (e) { /* none */ }
  window.__u475 = { outAt, outCheck, origin, fuelStops, tripStops, USTOP, get TOUT() { return TOUT; }, get rp() { return TRK.rp; } }; // (v4.75, tests)
  window.__u476 = { stopOff, stopOffSet, stopsSheet, weighStops, fuelStops, tripStops }; // (v4.76, tests)
  window.__pts = { PT, ptList, ptAdd, ptHere, ptSheet, ptCheck, ptSigD, ptTick, ptRow, ptListSheet, tailCheck, myHeading, get TAILS() { return TAILS; } };
  // ===================== v4.51: the map page's ground (netdata/v451/scripts/thmap451.py · Natural Earth 1:10m, public domain) =====================
  // Thailand, its 77 provinces (Thai names) and the countries round it; a ring: lat/lon × 1000 as differences "dy,dx;"
  const THMAP = {"th":["11646,102914;20,-8;75,1;29,-14;88,-68;34,-42;11,-6;64,0;45,-10;28,-17;112,-118;9,-2;-2,24;16,-13;29,-36;17,1;-19,-44;-18,-5;-93,15;-31,14;-11,-4;8,-28;4,-4;30,0;23,-18;35,-58;37,-108;10,-16;2,-14;-18,-12;10,-28;13,-10;18,4;20,-7;30,-18;19,-2;-7,27;8,25;16,21;17,16;23,8;20,-8;9,-15;-11,-13;-8,14;-12,7;-17,-14;-12,-21;2,-18;23,-8;45,2;41,18;0,-6;-7,-6;-27,-15;0,-7;24,-6;23,6;-14,-28;2,-14;12,-6;-4,-16;-2,-5;-6,10;-8,3;-21,-5;0,6;15,21;-21,11;-21,-4;-15,20;-31,10;-20,-8;18,-37;62,-61;25,-43;9,2;45,-39;24,-15;20,6;-11,8;-2,13;8,-14;19,21;14,6;0,-7;-14,-12;7,-15;13,21;-1,-51;9,-5;20,21;-6,-55;-8,0;-33,34;-1,21;-26,-7;-29,0;66,-48;7,-36;-4,-12;44,0;25,-11;-10,-4;-12,-12;-54,14;40,-48;14,-7;-6,20;16,-4;4,-23;8,-8;26,-13;41,-35;15,-22;18,-42;2,-62;-6,-18;-42,-26;-9,-18;2,-61;-3,-8;-18,-2;0,-32;7,-30;-7,-44;-7,-22;-10,-10;-18,-4;-1,-11;16,-25;30,-70;18,-74;21,-161;-5,-21;-19,-35;-8,-43;-10,-11;-41,-4;21,-48;6,0;11,15;17,-6;10,-17;-10,-18;6,-11;-6,-31;7,9;14,4;0,-20;27,14;7,-28;44,18;19,13;-8,24;31,24;17,4;29,-7;66,-44;14,-4;9,3;19,24;34,8;-5,8;5,11;21,15;23,-1;31,-22;17,-5;7,-4;7,-19;10,-5;28,22;75,45;19,0;36,-11;38,-22;44,20;11,33;10,16;37,6;22,-2;19,-14;59,25;-25,-33;-3,-74;18,-75;5,-43;9,-21;9,-70;11,-30;28,-40;7,-18;7,-2;21,7;29,1;-36,-15;-42,1;-14,-8;-9,-20;-22,-126;1,-74;-8,-19;23,-47;12,-15;-19,-10;-21,-28;-33,-87;-7,-37;-24,-60;-10,-14;-36,-17;5,-21;-6,15;-18,-2;-15,-8;-11,-12;-12,-31;-18,-2;-33,6;-41,32;-65,75;-57,14;-39,16;-17,-2;-16,-9;-58,-40;-119,-29;-57,-36;-80,-23;-42,-5;-43,1;-85,20;-63,-4;-22,4;-72,30;-14,1;-15,-8;-74,-22;-10,1;-29,26;-48,11;-13,-4;-27,-28;-36,-7;-45,-26;-104,-100;-43,-24;-46,-8;-36,14;-5,-3;-6,-21;-7,-3;-49,7;-23,-6;-12,6;-4,-37;-27,-28;-132,-81;-27,-10;-28,-19;-83,-16;-76,-33;-30,-24;-58,-3;-20,3;-42,17;-19,0;-16,-17;20,-7;-1,-16;-11,-17;-25,-21;-29,-12;-40,2;-54,17;-20,-3;-52,-18;-23,2;-62,19;-16,-3;1,-9;11,-9;-1,-33;-7,-18;-68,-8;-90,-60;-9,-4;-18,6;-4,-3;-6,-30;-28,-31;-16,-11;-20,-6;-48,-8;-17,-10;-11,-33;-13,-5;-12,9;-2,19;-36,-24;-15,-4;-13,7;-32,42;-31,0;-17,-4;-7,-7;-1,-22;-12,-22;21,-11;13,-23;-7,-15;-3,-24;-11,-9;-54,6;-15,11;-56,56;-3,11;5,19;-19,-13;-4,-41;-15,-8;-24,-6;-44,-27;-25,-8;-27,1;-33,21;-18,5;-12,-3;-10,-14;-12,-4;-45,7;-78,0;-11,7;-7,0;-21,-20;-41,-7;-61,17;-62,11;-22,8;-45,31;-55,11;-77,42;-74,59;-2,-33;-13,-2;-20,-34;-21,-19;-16,-6;-42,4;-46,21;-9,47;-4,49;-26,27;3,66;5,31;19,27;50,19;12,15;1,12;-8,46;3,16;17,31;7,31;14,17;-4,45;9,6;-1,13;-12,29;15,21;-12,12;-16,39;-21,-1;-16,7;-32,18;7,8;-75,0;-20,5;-36,25;-16,3;-48,0;-37,14;-21,-14;-24,0;-77,12;-16,-5;-31,13;-194,20;-32,8;-27,17;-33,57;-76,35;-24,16;-20,6;-8,6;-17,35;-12,5;-3,14;11,28;29,-9;40,-2;35,-10;14,-34;8,20;-22,30;-31,27;-21,12;-132,51;-198,32;-642,137;-143,61;-105,66;-20,8;-14,-1;2,-26;45,-48;17,-28;-1,-28;10,-18;26,13;76,-17;9,-14;79,2;70,-4;38,-16;13,-31;-5,-33;-56,-36;13,-17;26,-4;20,7;21,34;18,13;39,4;53,-6;50,-14;30,-18;7,-19;-14,-59;-62,-66;-19,-2;-84,12;-48,18;-54,12;-35,40;-85,36;-32,18;-19,24;-4,47;-6,20;-22,9;-45,6;-7,9;-6,24;-8,9;-11,-25;-11,-10;-12,4;-12,15;-28,13;-11,13;-5,14;2,15;-20,29;-1,25;9,36;35,33;44,-4;-241,180;-16,19;-15,43;10,23;-42,46;-39,52;-24,50;5,193;18,41;22,12;-6,34;-11,14;-9,25;0,34;20,-7;22,-16;27,-65;10,29;-6,29;-44,64;-27,103;-36,69;-10,9;-173,102;-158,104;-36,36;-63,101;-106,111;-38,53;-53,-6;-78,4;-32,-11;-27,-27;-56,-74;-30,-24;-42,-15;-42,-1;-39,-6;-35,-44;-26,-14;-18,-30;-27,-13;-13,-12;-2,-16;12,-21;32,-23;4,-13;-3,-12;-22,-28;5,-21;17,-16;45,-19;28,3;10,-29;40,-26;5,-21;-5,-23;-55,-142;-23,-35;-18,-39;-7,-39;-16,-31;-68,-15;-37,-22;-15,-15;-28,-47;-9,-28;8,-17;50,-26;22,-19;15,-23;5,-38;51,-32;11,-2;12,3;94,47;11,17;11,39;18,8;52,8;96,7;20,-7;29,-34;23,0;16,14;15,22;24,2;21,-3;12,-6;5,-13;-10,-46;5,-17;27,-32;-4,-19;-28,-26;-5,-19;12,-55;-11,-22;23,-11;29,0;27,7;40,-18;59,-5;19,-10;13,-23;3,-31;6,-8;37,-4;0,-17;-46,-65;-2,-17;37,-114;31,-50;4,-15;-2,-42;7,-23;19,-38;17,-20;19,-11;112,-37;11,-18;0,-20;-11,-15;0,-16;19,-24;-5,-15;-8,-6;-74,-11;-55,11;-26,-21;-36,2;-24,-4;-38,-17;21,-7;17,-12;5,-18;32,12;16,2;7,-10;-3,-13;-30,-18;28,-33;32,-29;31,-10;4,-7;-8,-20;4,-3;8,2;17,11;38,-13;4,-24;28,-9;32,-37;38,-23;13,-16;-6,-27;38,-15;14,-13;32,-86;23,-25;40,0;18,4;3,20;4,4;19,-7;13,-26;39,5;14,-7;48,27;7,11;44,31;11,-7;-21,-48;7,-15;12,-6;36,0;-34,-51;0,-7;14,-3;5,-27;41,-26;47,-18;22,5;12,22;29,18;36,13;33,6;0,-7;-54,-28;-20,-19;9,-25;16,-4;43,4;14,-4;1,-13;-14,-10;-20,-7;-16,-3;-35,4;-14,-4;-6,-17;10,-26;17,-24;5,-29;9,-14;63,-41;16,9;23,1;46,-3;34,-14;4,-34;21,13;93,-16;-5,-25;12,-18;6,-3;3,11;6,4;14,-6;14,-12;9,-30;25,-21;26,-40;13,-15;23,-7;0,-7;-34,-2;-27,-10;-14,-21;7,-35;24,-23;66,-5;26,-14;32,42;12,6;66,8;-20,-20;-3,-9;2,-13;39,-28;13,-32;20,-8;22,4;9,-4;24,-31;20,-11;-8,-19;-22,-11;-18,-44;4,-15;38,-16;7,-13;-17,-11;-12,-13;1,-6;23,-5;21,-18;69,0;13,-3;49,3;16,-3;39,-17;-28,-14;0,-6;73,-4;9,-7;-5,-19;-18,-29;3,-17;-7,0;0,-7;65,2;21,22;13,7;17,-51;-22,-5;-6,-14;-1,-17;-8,-16;-24,-26;-5,-16;12,-10;0,-6;-18,-7;1,-7;10,-7;0,-7;-13,0;2,-20;-8,-18;-11,-6;-12,31;-36,4;-15,6;-27,0;-41,-17;-27,-21;16,-13;0,-6;-15,-4;-12,-11;14,-16;34,-18;10,-26;15,-7;6,-31;10,-12;15,-3;43,0;29,-16;93,-20;128,-43;22,-1;18,5;7,7;-28,6;-13,7;-25,24;20,6;34,-33;20,7;21,0;41,13;22,-1;53,-19;9,4;11,16;14,11;91,11;34,22;39,9;51,32;5,8;-6,31;22,-6;39,33;-17,-49;8,-9;26,-3;11,12;1,24;8,16;32,-11;60,-43;45,-6;-5,5;-4,13;3,8;23,23;10,-19;15,0;66,31;62,14;54,28;88,18;28,14;-21,30;38,44;10,-3;0,-34;20,-11;8,-20;17,9;14,18;0,10;20,14;31,-20;1,16;8,3;11,-6;8,-13;6,6;-16,31;2,13;18,5;9,12;10,5;4,-7;0,-20;8,-18;-15,-7;0,-6;35,0;8,8;5,26;10,13;12,11;33,17;-34,-34;2,-9;15,-10;11,-17;17,8;30,28;-11,11;5,16;6,-6;11,15;10,5;10,-18;28,20;5,8;0,22;5,9;10,2;4,-9;-1,-11;-6,-3;14,-10;20,4;75,44;16,14;77,28;66,30;64,11;37,15;22,1;60,19;51,11;38,13;20,1;63,-14;27,-25;13,-4;43,9;23,10;58,44;17,19;6,38;39,24;5,13;-6,29;16,40;8,8;43,8;20,-8;23,-2;21,7;19,15;-13,53;12,9;40,13;16,16;20,40;15,19;39,23;13,31;8,7;90,30;22,13;38,32;63,28;56,48;59,14;16,9;45,41;36,13;64,0;17,9;10,16;7,65;9,12;86,64;90,23;9,-2;5,-17;12,-19;31,-31;22,-7;21,3;40,16;20,1;17,-7;13,-14;6,-19;14,-16;28,4;78,24;9,-4;3,-19;-18,-57;3,-14;18,-3;27,23;13,2;41,-18;39,-2;42,-27;74,-6;22,-7;40,-23;21,-4;42,17;43,3;25,-4;14,-9;35,-61;28,-23;13,-33;37,-10;6,-11;8,-32;18,-10;57,-3;41,-36;41,-7;40,-15;13,1;29,13;20,-2;19,-14;43,-58;20,-5;46,15;26,2;41,-3;17,12;7,19;5,40;12,14;18,3;71,-17;28,14;29,-3;69,4;155,-36;84,-2;49,3;17,-12;31,-32;16,-8;48,-11;43,0;12,-10;6,-19;27,-13;23,-32;12,-9;41,-22;37,-32;41,-8;16,-10;11,-17;16,-46;88,-118;24,-23;46,-24;-2,-37;28,-26;9,-30;9,-13;64,-53;139,-70;11,-25;60,-22;20,-13;113,-121;84,-54;20,-8;19,4;20,-17;57,0;22,-7;45,-24;13,0;29,13;21,-5;32,-31;23,-8;20,5;35,21;18,5;30,-13;12,-1;-2,38;8,18;14,15;49,35;3,12;-4,23;-33,67;2,7;22,3;16,-18;14,7;12,15;34,-2;4,6;8,36;15,36;-20,40;-15,15;-22,4;29,26;47,9;51,-2;149,-23;57,2;53,-6;23,3;101,31;18,3;66,-8;57,15;20,-7;37,-27;13,-3;9,9;-10,34;5,29;29,25;36,15;10,21;-7,78;-17,25;2,15;7,9;34,28;44,2;20,6;50,41;104,19;19,0;24,-18;32,-42;34,-3;-16,-21;-16,-9;-42,-8;-23,-13;-47,-61;-43,-30;-12,-16;14,-19;87,-21;29,-13;11,-1;31,12;18,-8;89,-68;31,4;19,-6;18,-15;23,-35;19,-14;39,-12;22,-29;18,-2;36,20;14,30;12,13;11,3;8,-8;9,-19;12,-4;14,3;5,8;-12,24;43,-16;13,-25;31,-4;13,-5;62,-39;17,-18;11,-18;6,-20;1,-49;5,-18;13,-13;22,-14;13,9;8,-1;0,-26;8,-2;21,13;15,-23;49,-35;23,-35;88,-93;47,2;14,-6;19,-40;13,-14;42,-17;58,-35;27,-49;159,-175;14,-6;35,-3;30,-33;25,-10;22,-23;13,-8;3,23;48,-13;62,34;26,34;84,-34;9,-18;0,-8;8,-1;21,6;29,-11;26,-4;75,-55;21,-11;9,3;7,15;15,7;18,1;15,-6;27,-64;-5,-13;-48,-19;-15,-14;27,-42;19,-19;23,-14;69,-10;38,-25;80,-39;19,-21;11,-7;-3,29;-6,9;-46,28;-6,10;1,83;18,38;44,70;6,19;-1,53;13,56;11,6;41,8;80,-19;78,-8;37,-13;34,3;13,-4;49,-57;12,-4;38,45;16,7;38,7;19,11;46,62;29,21;79,4;17,-2;19,-8;30,-35;9,-6;11,4;4,30;20,8;36,-23;61,-16;43,33;38,42;15,7;23,-8;38,-1;13,9;5,37;29,62;31,31;6,29;13,6;17,0;55,-9;65,13;14,7;5,21;-31,27;-4,13;4,25;-11,21;-34,40;-14,41;-10,5;-31,1;-12,19;5,25;20,44;-2,133;17,35;2,14;-24,26;-7,18;17,15;16,50;29,26;7,17;12,89;6,19;44,59;-23,44;-11,12;-28,20;4,15;24,36;15,39;11,14;22,13;25,8;62,-10;10,2;17,13;37,-8;69,11;34,19;26,37;17,44;6,41;-2,20;-19,58;-31,39;-10,21;4,25;36,120;39,46;13,23;17,11;25,5;16,-7;33,-33;59,-11;18,-9;37,-36;17,-9;6,19;-5,14;-32,49;-24,77;1,38;-15,34;3,19;15,37;3,62;6,17;15,17;52,22;16,12;11,18;7,22;10,59;-9,15;-27,13;-22,21;-6,37;-8,13;-29,19;-26,44;-35,-2;-19,6;-16,14;-9,18;0,18;15,15;39,-1;9,12;11,30;36,12;24,19;19,30;8,37;-10,37;-21,20;-119,58;-32,25;-27,14;-12,25;-14,10;-10,17;-5,16;3,8;14,5;1,5;-10,2;-51,2;-40,-8;-135,-50;-51,-9;-16,-10;-18,-36;-9,-7;-28,-10;-46,-37;-18,-5;-14,5;-32,23;-48,6;-18,6;-49,37;-48,6;-12,12;-22,47;-8,28;1,18;30,19;15,21;1,26;-30,82;-7,14;-20,17;-3,7;55,55;46,41;24,16;7,15;-3,123;-8,21;-26,44;-10,28;-2,29;10,52;15,31;-12,30;-8,8;-23,9;-24,2;-29,-5;-22,-14;-6,-23;-13,-22;-36,-15;-41,-6;-29,6;-8,24;-13,9;-17,-1;-83,20;-59,-3;-23,2;-16,7;-78,82;-29,8;-40,-42;-47,-17;-41,-34;-18,-8;-79,4;-66,-23;-18,5;-23,24;-15,5;-16,-5;-41,-41;-17,-33;-43,-6;-13,-13;-34,-64;-34,-13;-28,-29;-20,-6;-18,7;-18,14;-28,31;-28,64;-13,9;-32,-25;-45,-2;-27,12;-15,19;-9,4;-71,-21;-19,3;-52,20;-13,-7;-29,-46;-77,-46;-22,-26;-17,-32;-10,-7;-20,-4;-35,3;-12,-5;-9,-21;-11,-9;-18,11;-16,-17;-38,2;-26,-7;-45,-21;-59,-47;-22,0;-12,16;-14,80;-21,37;-31,30;-4,17;-17,30;-13,36;10,15;24,17;15,3;12,35;69,45;87,110;6,27;22,18;9,2;5,-22;8,6;5,14;0,30;17,21;-31,15;26,15;19,20;14,34;13,19;18,-22;10,30;9,7;39,7;-14,22;12,11;19,9;10,16;17,93;20,4;66,24;42,9;19,8;15,16;0,7;-12,9;-10,39;-21,39;6,20;177,175;-4,75;-10,18;-48,20;-28,41;-30,24;-43,50;-14,30;2,29;-23,19;-22,27;-16,34;-7,36;0,86;-16,32;-40,12;-74,-17;-28,66;-3,22;40,-15;15,5;25,64;33,37;30,58;11,6;8,15;37,86;3,16;-4,18;-19,31;-5,16;7,18;45,35;58,-8;32,6;15,22;-6,-4;17,38;15,12;54,12;29,17;8,17;18,89;12,21;9,2;8,-7;31,-50;20,-6;24,10;20,17;16,22;10,24;15,90;-19,73;2,28;-9,51;-15,58;-22,32;-25,57;-6,71;-9,34;-17,31;-35,26;-2,23;31,29;13,19;5,22;-2,24;-13,25;-19,19;-84,49;-120,54;-69,76;-17,13;-135,59;-17,18;-38,65;-85,56;-34,13;-34,30;-26,29;-84,174;-29,48;-40,31;-29,16;-35,43;-62,26;-167,-5;-22,-4;-147,-65;-22,-5;-92,10;-43,16;-70,-9;-93,22;-90,-26;-43,-5;-43,7;-18,10;-14,18;-29,56;-14,16;-32,24;-69,29;-22,36;-32,35;-22,36;-19,11;-22,4;-71,3;-24,9;-20,16;-16,21;-54,158;-4,52;-28,116;-9,17;-8,2;-7,-6;-14,-31;-26,-25;-36,-1;-37,12;-82,39;-16,11;-19,25;-2,77;-14,44;-28,44;-39,28;-47,10;-52,-10;-62,-25;-64,-6;-18,-6;-15,-16;-22,-35;-14,-47;-13,-20;-22,-9;-18,6;-10,16;-4,20;4,39;-26,7;-26,-1;-42,-60;-42,-41;-13,-9;-42,-10;-23,0;-16,8;-4,22;-25,24;0,23;-20,3;-41,30;-9,12;-5,27;-13,-9;-25,-40;-19,-10;-32,17;-22,-8;-2,-25;-21,-1;-20,7;-10,-22;-41,-13;-22,2;-28,14;-76,-9;-66,14;-30,-2;-27,-13;-41,-31;-28,-30;-40,-18;-13,-48;-29,-33;0,-13;12,-17;1,-10;-35,-26;-19,-71;1,-14;-16,-29;-49,-23;-50,-31;-17,-54;10,-22;20,-17;57,-32;68,3;12,-5;15,-76;18,-31;-2,-36;26,-43;2,-16;-30,-44;-3,-15;5,-7;18,-5;4,-8;-3,-8;-21,-17;-1,-17;10,-24;0,-17;-9,-15;-42,-32;-8,-20;14,-50;-17,-31;0,-9;21,-128;21,-54;2,-24;-18,-28;-5,-18;4,-12;9,-6;13,3;0,-9;-34,-29;-4,-7;0,-13;14,-18;-9,-36;-18,-38;-8,-35;22,-27;-2,-54;-23,-17;-2,-18;3,-15;25,-46;-1,-49;15,-58;4,-42;44,-4;11,-14;2,-20;-5,-10;-23,-10;-11,-21;18,-46;-3,-17;-47,-83;1,-11;12,-16;-4,-15;-28,-45;-2,-89;-22,-75;-9,-61;-24,-53;-67,-80;-10,-17;-18,-54;-16,-15;-53,-8;-61,-35;-50,-6;-17,-15;-44,-58;-24,-24;-32,-19;-72,-25;-30,-23;-40,-7;-20,-24;-48,-101;-24,-32;-21,-1;-21,22;-23,35;-5,-18;-33,-67;-5,-61;7,-81;-4,-39;-24,-19;-45,17;-90,4;-61,-7;-70,1;-138,54;-34,20;-52,45;-45,26;-10,17;-11,-3;-16,-20;-15,12;-16,-13;-10,-1;-46,14;-38,4;-56,24;-42,-12;-11,-12;-15,-5;-43,1;-16,7;-11,16;-19,57;-21,30;-76,76;-21,32;-33,8;-14,13;-17,33;-13,11;-20,3;-14,-9;-22,-25;-19,-11;-183,-28;-39,8;-102,71;-34,16;-50,10;-87,46;-100,71;-40,11;-57,4;-23,-15","9380,97872;24,-32;8,-5;13,9;4,13;-9,11;-30,8;-10,-4","9542,99699;-21,4;-8,-22;6,-13;23,31","6575,99248;-9,12;-5,-2;-24,-41;-4,-22;6,-21;15,-16;-4,18;21,20;4,18;0,-8;0,42","6517,99672;-16,-2;-9,-11;18,-12;42,-13;31,-34;14,3;26,21;34,0;14,18;47,9;6,6;-51,24;-49,-1;-66,24;-25,-4;-8,-24;-8,-4","7266,99405;-9,14;-6,27;-12,8;-4,-37;-41,-34;8,-5;50,0;24,8;-10,19","7644,99035;-35,41;-36,0;-36,10;-58,31;-12,-17;13,-23;24,-20;58,-26;61,-4;14,-6;7,7;0,7","7657,99124;-32,3;-18,-3;-11,-7;-2,-8;7,-16;11,-5;11,-18;40,-25;12,22;-6,38;-12,19","8105,98541;-26,46;-16,15;-28,8;-109,2;-22,-8;1,-16;15,-11;19,-6;47,-8;7,5;3,12;19,2;17,-8;5,-19;34,-18;18,-6;34,-3;-18,13","7904,98419;13,13;-15,8;-15,0;-12,-8;-10,-32;-15,-5;-35,3;17,-36;1,-18;-47,-11;-15,-10;-3,-14;9,-17;15,-5;64,-6;23,-12;11,-1;14,17;13,-4;11,-27;26,20;20,-8;29,15;66,-7;40,14;21,2;62,-9;-7,15;3,7;-2,9;-16,18;-61,14;0,6;10,10;-36,46;11,7;5,10;-3,9;-13,7;-17,-1;-39,-19;-34,0;-12,-17;-8,-4;-37,4;-32,17","8171,98638;-81,-17;16,-41;13,-10;6,5;5,22;17,-5;45,32;-6,12;-15,2","9145,98296;-28,21;-41,6;-21,-21;-6,7;-13,-35;1,-20;12,-14;101,8;8,13;2,12;-15,23","9586,100070;-11,16;-14,5;-11,-11;-86,-19;-14,-29;-21,-6;-3,-7;-8,-72;57,-10;19,-11;18,15;18,-1;36,-14;12,10;3,23;-2,26;-15,59;3,18;19,8","9768,98412;-21,6;-14,-1;-27,-19;22,-13;14,5;33,22;-7,0","9796,100035;-20,32;-34,12;-77,11;23,-36;22,-55;10,-11;12,5;11,-3;22,-19;37,17;-5,10;-1,37","11708,102564;2,26;-25,16;-37,2;-29,-16;-7,0;0,14;-23,-11;-26,3;6,-13;22,-13;14,-42;21,14;54,-14;72,20;8,5;-5,9;-11,4;-23,2;-13,-6","12043,102400;-59,43;-17,-2;-6,-13;11,-17;31,-32;-32,-3;-2,-27;12,-38;-20,7;14,-28;20,4;62,0;10,-9;65,-29;0,14;12,-8;9,-12;-8,43;1,18;-22,32;-26,23;-26,12;-14,9;-9,13;-6,0","9425,97870;17,-20;19,3;12,19;-6,23;-14,5;-14,-5;2,-25;-16,0","9004,98288;-7,11;-19,12;-20,-4;-81,-36;2,-9;19,-9;20,-2;22,5;57,-4;16,9;-9,27"],"pv":[["กรุงเทพฯ",13.793,100.626,["13496,100467;-5,-66;21,11;48,-7;52,-15;21,-17;7,-19;17,-8;94,-19;48,9;-1,152;25,9;25,25;100,30;-30,127;32,226;-103,-8;-34,27;-104,-75;-17,6;-1,-27;22,-55;-1,-60;-12,-13;-40,-14;-7,-22;5,-66;9,-13;18,12;12,-1;12,-16;-5,-19;-22,-12;-1,-11;-18,-19;2,-20;-25,2;-40,-7;-11,-13;-5,-18;-18,-3;-70,7"]],["สมุทรปราการ",13.606,100.704,["13478,100841;22,-91;9,-70;11,-30;35,-58;57,6;-20,-11;-58,-3;-14,-8;-9,-20;-15,-89;70,-7;18,3;5,18;11,13;40,7;25,-2;-2,20;18,19;1,11;22,12;4,10;1,9;-12,16;-12,1;-18,-12;-11,21;-3,58;4,19;43,17;12,13;1,60;-22,55;1,27;-34,85;-25,7;-37,-28;-8,-17;-27,-2;-9,-24;-53,-16;-21,-19"]],["นนทบุรี",13.893,100.407,["14136,100309;-6,24;-16,17;-32,-12;-21,-1;-61,26;-39,111;-12,20;-1,58;-100,-30;-25,-25;-25,-9;1,-152;96,-46;34,-4;51,8;49,-30;51,16;36,3;18,16;2,10"]],["ปทุมธานี",14.034,100.625,["14261,100871;-15,25;-32,16;-193,2;-71,-9;-13,-68;-17,-174;22,-78;7,-91;37,-85;5,-29;12,-20;41,-20;32,-3;38,13;-3,147;12,31;-10,26;10,49;6,16;36,37;96,215"]],["พระนครศรีอยุธยา",14.402,100.522,["14177,100221;50,34;23,-1;77,21;56,7;26,-2;35,-22;42,-4;11,47;-6,31;5,39;13,43;-9,9;-55,5;2,20;-7,24;15,27;90,-1;22,-5;66,20;53,3;-8,11;-1,15;-14,21;-7,31;-67,-20;-40,33;0,42;21,58;-1,43;-8,20;-31,0;-14,-15;-31,13;-37,-8;-35,3;-33,29;-57,-11;-2,28;-14,13;-65,1;-77,-167;-36,-37;-16,-65;10,-26;-12,-31;3,-147;16,-17;6,-24;-2,-10;-18,-16;40,0;11,-6;10,-56"]],["อ่างทอง",14.633,100.357,["14486,100254;2,-12;24,-25;52,-20;8,1;19,19;21,-12;22,15;21,5;30,-9;26,4;43,-10;19,6;17,16;7,36;-11,36;8,34;-22,17;-22,34;1,27;-21,16;-5,45;-17,10;-22,29;-53,-3;-66,-20;-22,5;-90,1;-15,-27;7,-24;-2,-20;55,-5;9,-9;-13,-43;-5,-39;6,-31;-11,-47"]],["ลพบุรี",15.115,100.944,["15302,101300;-27,-2;-35,-19;-152,2;-2,30;-16,26;-9,44;-21,15;-32,9;-102,49;-42,-5;-57,-100;-42,-20;-24,-43;-11,-8;11,-48;9,-12;6,-25;31,-10;18,-33;34,-18;14,-48;-11,-45;-29,-48;-30,-6;-33,-31;0,-38;19,-14;14,-27;52,-4;28,-27;19,-1;1,-8;-14,-51;-24,-6;-9,-22;-18,-2;-56,-34;-61,-101;-45,-25;9,-37;12,-15;1,-15;30,-40;17,-10;26,16;85,-16;31,-25;51,-17;12,0;20,17;26,8;56,-12;13,-11;8,0;28,16;28,26;26,11;32,0;28,38;34,6;33,25;23,31;33,28;119,126;27,6;34,-10;-32,136;13,52;3,49;-38,56;-15,13;-2,37;-31,45;-3,26;12,42;-6,36;-26,18;-29,5;-12,8;-30,37"]],["สิงห์บุรี",14.975,100.343,["14906,100209;4,-9;12,-6;33,18;-1,55;12,16;34,23;16,-10;11,-28;24,6;9,23;19,6;-7,-14;40,-17;17,21;29,2;10,14;-10,35;-20,10;-19,-2;-24,13;-35,78;-15,-6;-13,11;-56,12;-26,-8;-20,-17;-12,0;-51,17;-31,25;-91,14;-20,-14;5,-45;20,-15;0,-28;22,-34;22,-17;-8,-34;11,-36;-7,-36;35,-20;23,11;55,2;7,-2;-4,-14"]],["ชัยนาท",15.105,100.013,["14924,100140;22,-23;17,-65;-5,-10;-21,3;-6,-6;-22,-69;13,-99;30,-74;9,-71;12,5;26,-6;16,13;5,15;27,36;41,20;11,-13;64,-42;37,-18;46,-7;25,-11;22,6;24,40;-15,99;-17,25;9,46;-1,66;-11,41;-18,10;-1,7;8,17;1,-15;15,-1;29,13;24,-1;28,-17;16,-21;11,-3;6,8;-2,17;21,3;2,60;-48,51;-20,42;-19,20;-47,32;-120,46;-10,-14;-21,1;-13,-6;-12,-18;-40,17;7,14;-19,-6;-6,-19;-21,-11;-9,3;-8,26;-16,10;-34,-23;-12,-16;1,-55;-31,-72"]],["สระบุรี",14.491,100.909,["14756,101193;-174,14;-40,-20;-62,56;-11,-9;-30,-6;-43,-23;-22,1;-23,-25;-3,-19;18,-14;15,-23;2,-41;25,-25;-32,-3;-28,-18;-21,-1;-40,-49;14,-19;-6,-20;-29,2;-16,-6;-36,-33;32,-16;14,-19;1,-11;-19,-43;65,-1;14,-13;2,-28;57,11;33,-29;35,-3;37,8;31,-13;14,15;31,0;8,-20;1,-43;-22,-66;-1,-25;7,-16;22,-11;13,-15;15,2;88,34;70,110;56,34;18,2;9,22;24,6;14,51;-1,8;-19,1;-28,27;-52,4;-14,27;-19,14;0,38;33,31;30,6;29,48;11,45;-14,48;-34,18;-18,33;-31,10"]],["ชลบุรี",13.299,101.278,["12640,100978;-42,-4;21,-48;6,0;11,15;17,-6;10,-17;-10,-18;6,-11;-6,-31;21,13;0,-20;27,14;7,-28;63,31;-8,24;31,24;17,4;29,-7;80,-48;9,3;19,24;34,8;-5,8;5,11;21,15;23,-1;31,-22;17,-5;14,-23;10,-5;103,67;55,-11;38,-22;44,20;21,49;59,4;19,-14;26,10;2,19;10,18;14,8;21,27;28,-3;9,4;3,31;11,16;2,16;24,18;3,14;-21,50;-18,78;-22,22;-31,18;-40,48;1,39;-28,20;-21,29;-2,13;9,24;-16,31;-66,40;-29,45;-12,30;-44,44;-59,35;-19,3;-22,-21;-16,-4;14,-33;3,-23;-21,-48;-8,-9;-28,-4;-13,-12;-17,-27;5,-37;-37,-37;7,-31;-22,-38;31,-33;19,-30;3,-23;-23,-35;29,-90;-16,-21;-11,0;-17,15;-11,-7;-3,-14;9,-58;-5,-12;-22,-18;-23,22;-66,6;-17,-10;-22,-26;-39,-10;-40,-47;-40,-4;-22,-11;-61,-14;-30,4"]],["ระยอง",12.812,101.402,["12698,101789;8,-23;2,-62;-6,-18;-42,-26;-9,-18;2,-61;-3,-8;-18,-2;-1,-5;8,-57;-7,-44;-7,-22;-10,-10;-18,-4;-1,-11;46,-95;18,-74;21,-161;-5,-21;-19,-35;-8,-43;-9,-11;9,-4;21,0;61,14;29,13;33,2;40,47;39,10;32,33;66,-1;16,-6;14,-18;22,18;5,12;-9,58;3,14;11,7;17,-15;11,0;16,21;-29,90;23,35;-3,23;-19,30;-31,33;22,38;-7,31;37,37;-5,37;7,13;20,25;35,8;25,54;-3,23;-14,33;-24,-6;-75,26;-7,6;-6,22;-15,10;-25,-11;-25,4;-10,9;4,22;-9,14;-45,18;-7,19;-52,4;-75,-11;-13,-16;-18,0;-34,-14"]],["จันทบุรี",12.812,102.139,["12995,102490;-10,-3;-16,-20;-15,12;-26,-14;-46,14;-38,4;-56,24;-42,-12;-13,-23;-5,-30;-52,-45;-47,-1;-14,6;-14,-7;-25,17;-10,0;0,-11;27,-37;-36,-34;-18,0;-49,18;-41,-16;-31,18;-17,26;-10,-2;-33,-18;9,-4;9,-15;-11,-13;-8,14;-12,7;-17,-14;-12,-21;2,-18;23,-8;45,2;41,18;-7,-12;-27,-15;0,-7;24,-6;23,6;-14,-28;2,-14;12,-6;-6,-21;-14,13;-21,-5;15,27;-11,7;-20,5;-11,-5;-15,20;-31,10;-20,-8;18,-37;62,-61;25,-43;9,2;45,-39;24,-15;20,6;-11,8;-2,13;8,-14;19,21;14,6;0,-7;-14,-12;7,-15;13,21;-1,-51;9,-5;20,21;-6,-55;-8,0;-33,34;-1,21;-55,-7;66,-48;7,-36;-4,-12;44,0;25,-11;-22,-16;-54,14;40,-48;14,-7;-6,20;16,-4;4,-23;57,-37;18,-19;25,-41;34,14;18,0;13,16;75,11;52,-4;7,-19;45,-18;9,-14;-4,-22;10,-9;25,-4;25,11;15,-10;8,-25;84,-29;36,10;22,21;13,59;51,73;1,16;-17,11;0,9;52,22;26,47;38,40;-53,19;-20,20;-85,0;-19,10;21,38;12,51;53,42;-3,18;-22,12;-17,21;-7,22;2,17;41,21;21,34;13,9;-136,53;-34,20;-52,45;-45,26;-11,17"]],["ตราด",12.393,102.541,["12045,102765;-42,22;-50,10;-87,46;-100,71;-40,11;-57,4;-23,-15;20,-8;75,1;29,-14;88,-68;45,-48;64,0;45,-10;28,-17;112,-118;9,-2;-2,24;16,-13;29,-36;17,1;-19,-44;-18,-5;-93,15;-31,14;-11,-4;8,-28;34,-4;23,-18;35,-58;47,-124;2,-14;-18,-12;14,-34;9,-4;18,4;50,-25;19,-2;-7,27;8,25;16,21;17,16;23,8;11,-4;33,18;10,2;17,-26;31,-18;41,16;49,-18;18,0;36,34;-27,37;0,11;10,0;25,-17;14,7;14,-6;42,-1;59,50;3,27;13,23;-11,-12;-15,-5;-43,1;-16,7;-11,16;-19,57;-21,30;-76,76;-21,32;-33,8;-14,13;-17,33;-13,11;-20,3;-36,-34;-19,-11;-183,-28;-39,8;-94,65","11708,102564;2,26;-25,16;-37,2;-29,-16;-7,0;0,14;-23,-11;-26,3;6,-13;22,-13;14,-42;21,14;54,-14;72,20;8,5;-5,9;-11,4;-23,2;-13,-6","12043,102400;-59,43;-17,-2;-6,-13;42,-49;-32,-3;-2,-27;12,-38;-20,7;14,-28;82,4;10,-9;65,-29;0,14;21,-20;-7,61;-22,32;-26,23;-55,34"]],["ฉะเชิงเทรา",13.634,101.419,["13463,100981;33,15;-25,-33;-3,-12;0,-62;10,-48;21,19;53,16;9,24;27,2;8,17;37,28;25,-7;34,-85;12,-6;73,45;36,30;34,-27;108,8;13,40;6,121;-6,75;-46,16;-45,-14;-15,11;-11,-1;1,12;12,16;11,30;-10,31;6,22;-11,90;-90,195;-20,16;27,14;5,11;-26,68;0,32;6,7;29,6;10,53;-28,32;-36,14;-16,16;-4,14;6,44;-60,14;-30,30;-45,-3;-6,24;6,43;-8,6;-36,6;-38,-3;-13,-6;-6,-37;-18,-5;-34,8;-28,24;-71,18;-38,-40;-26,-47;-52,-22;0,-9;17,-11;-1,-16;-51,-73;-13,-59;19,-3;59,-35;44,-44;12,-30;29,-45;66,-40;16,-31;-9,-24;2,-13;21,-29;28,-20;-1,-39;40,-48;31,-18;22,-22;18,-78;21,-58;-27,-24;-2,-16;-11,-16;-3,-31;-9,-4;-28,3;-21,-27;-14,-8;-10,-18;-2,-19"]],["ปราจีนบุรี",14.108,101.594,["13850,101155;27,-12;45,14;69,-22;6,3;15,44;42,45;6,42;-9,22;13,34;16,1;54,-25;11,0;21,12;59,79;43,5;2,6;-13,20;-2,16;14,57;9,16;32,3;54,-33;25,-50;36,-23;1,30;17,14;18,30;-27,34;-7,25;8,51;-3,27;-116,133;8,7;24,5;11,34;-2,33;7,34;29,24;-2,9;-30,28;1,11;17,19;-15,27;-19,0;-50,-34;-14,-1;-29,16;-66,88;-55,-8;-40,-44;-24,-10;-11,-11;-4,-36;-16,-31;-15,-6;-56,4;-32,-41;-96,-14;-9,7;-12,39;-47,6;-14,-3;-32,-29;-6,-44;4,-14;16,-16;36,-14;28,-32;-10,-53;-29,-6;-6,-7;0,-32;26,-68;-5,-11;-27,-14;20,-16;90,-195;11,-90;-6,-22;10,-31;-25,-56"]],["นครนายก",14.225,101.21,["14347,101165;4,16;23,25;22,-1;43,23;30,6;11,9;-5,18;25,14;3,8;-11,26;-16,13;-51,87;-40,28;-18,43;-57,35;-32,-3;-9,-16;-14,-57;2,-16;13,-20;-2,-6;-43,-5;-59,-79;-21,-12;-11,0;-54,25;-13,0;-9,-10;-7,-25;9,-26;-8,-43;-40,-40;-15,-44;-29,3;6,-75;-6,-121;-13,-40;66,9;193,-2;36,33;16,6;29,-2;6,20;-14,19;27,38;19,14;15,-2;28,18;32,3;-25,25;-2,41;-34,40"]],["สระแก้ว",13.859,102.384,["14165,102914;-33,-3;-61,-35;-50,-6;-85,-97;-32,-19;-72,-25;-30,-23;-40,-7;-20,-24;-48,-101;-24,-32;-21,-1;-44,57;-38,-85;-5,-61;7,-81;-4,-39;-24,-19;-45,17;-90,4;-61,-7;-72,2;-13,-9;-21,-34;-37,-16;-6,-22;7,-22;17,-21;22,-12;3,-18;-53,-42;-12,-51;-21,-31;2,-12;59,-9;43,4;32,-25;112,-32;28,-24;20,-7;32,4;6,37;13,6;38,3;36,-6;8,-6;-6,-43;3,-18;7,-8;41,5;30,-30;60,-14;32,29;54,1;12,-15;7,-28;9,-7;96,14;32,41;56,-4;15,6;16,31;4,36;11,11;24,10;40,44;55,8;-28,33;-22,68;6,17;29,1;14,20;-16,27;-27,11;-3,42;-11,18;2,15;16,13;10,43;-10,36;9,33;-14,27;2,34;-11,10;-34,1;-11,16;5,31;7,3;8,-15;13,3;8,28;21,26;-12,15;15,21;-16,23;-4,61;12,52;21,53;-10,56;10,39"]],["นครราชสีมา",14.892,102.103,["14480,101243;62,-56;40,20;174,-14;-26,85;11,8;27,46;39,17;52,95;17,10;38,-1;141,-67;9,-11;6,-38;16,-26;2,-30;152,-2;35,19;27,2;-33,70;-53,32;-1,24;39,139;21,35;36,38;29,87;41,77;8,35;-9,42;51,21;12,11;31,53;52,-12;27,4;12,6;28,42;66,36;-27,38;-12,7;28,34;27,14;7,14;20,0;24,16;11,-3;8,16;0,28;6,11;6,-6;7,6;-13,7;2,19;32,36;22,46;-1,9;-26,17;-17,20;-31,5;-15,26;-22,24;21,84;-11,88;12,16;-8,54;9,30;-45,25;-12,40;-21,28;-93,9;-35,30;-6,38;7,25;0,28;-10,23;-12,4;-18,19;1,29;-16,18;-18,4;-18,-20;7,-21;-44,-22;-12,6;-7,32;-9,10;-8,-2;-9,-20;-10,-4;-41,4;-72,-3;-15,9;-8,-2;-12,-15;-7,-26;7,-23;-28,-65;-79,-74;-28,4;-19,-14;-43,-16;-32,-47;-11,-34;-2,-52;18,-49;9,-48;-10,2;-21,33;-38,-11;-25,6;-35,22;-9,1;-14,-9;-9,-38;2,-25;25,-22;8,-25;13,-16;-81,23;-22,18;-35,-1;-63,27;-23,-1;-58,-23;-14,1;-68,29;-35,44;-20,13;-28,9;-37,-5;-21,17;-51,8;-12,16;-24,-5;-51,-26;-62,8;-21,-26;-8,-28;-13,-3;-8,15;-7,-3;-2,-40;11,-8;31,0;10,-6;-1,-38;14,-27;-9,-28;10,-41;-10,-43;-16,-13;-3,-11;12,-22;3,-42;25,-9;18,-24;-9,-22;-12,-5;-19,2;-8,-10;2,-24;19,-52;96,-123;34,-15;65,38;13,-4;11,-17;2,-8;-17,-19;-1,-11;30,-28;2,-9;-29,-24;-7,-34;2,-33;-11,-34;-24,-5;-8,-7;116,-133;3,-27;-8,-51;7,-25;27,-34;-18,-30;-17,-14;-1,-30;51,-87;16,-13;11,-26;-3,-8;-25,-14;5,-18"]],["บุรีรัมย์",14.699,102.971,["14239,103017;-20,-29;-18,-54;-16,-15;-20,-5;-9,-30;9,-65;-21,-53;-12,-52;4,-61;16,-23;-15,-21;12,-15;62,-8;51,26;24,5;12,-16;51,-8;21,-17;37,5;28,-9;20,-13;35,-44;68,-29;14,-1;58,23;23,1;63,-27;35,1;22,-18;81,-23;-13,16;-8,25;-25,22;-2,25;9,38;14,9;9,-1;35,-22;25,-6;38,11;21,-33;10,-2;-9,48;-18,49;2,52;11,34;32,47;43,16;19,14;28,-4;79,74;28,65;-7,23;7,26;12,15;8,2;15,-9;72,3;41,-4;10,4;9,20;8,2;9,-10;7,-32;12,-6;44,22;-7,21;23,22;25,-16;5,-14;-2,-23;18,-19;12,-4;8,-20;3,-27;-8,-29;6,-38;35,-30;60,-7;33,-2;-19,29;16,51;47,20;79,7;14,14;12,36;-63,63;-27,2;-23,-31;-9,-1;-49,46;-15,22;-28,8;-26,33;-19,2;-8,-9;-10,-1;-30,36;-30,-6;-14,-10;-9,3;-14,16;7,15;-7,0;0,6;7,0;0,7;-56,21;5,23;-27,21;2,17;-13,4;-10,19;-11,5;10,13;-10,24;3,10;15,12;23,51;-12,25;5,15;-5,0;-1,8;-10,-12;-8,10;0,17;18,11;0,-6;6,0;-6,19;-7,15;-18,13;-3,15;-12,3;-50,-20;-12,-18;-52,-17;-77,5;-26,10;-22,-8;-28,14;-31,-26;-69,3;-23,-24;-43,-23;-62,-82;-35,-26;-32,1;-59,-15;-37,-19;-27,-6;-17,-16;-64,-2;-84,26;-41,-14;-67,0;-29,-125;-17,-33;-57,-68"]],["สุรินทร์",14.935,103.588,["14365,103794;21,-119;44,-4;14,-24;-6,-20;-23,-10;-11,-21;18,-46;-3,-17;-47,-83;13,-27;-32,-60;-2,-89;-9,-31;67,0;41,14;84,-26;64,2;17,16;27,6;37,19;59,15;32,-1;35,26;62,82;43,23;23,24;69,-3;31,26;28,-14;22,8;26,-10;77,-5;52,17;12,18;50,20;12,-3;3,-15;18,-13;7,-15;6,-19;-6,0;0,6;-18,-11;0,-17;8,-10;10,12;1,-8;5,0;-5,-15;12,-25;-23,-51;-15,-12;-3,-10;10,-24;-10,-13;11,-5;10,-19;13,-4;-2,-17;27,-21;-5,-23;56,-21;0,-7;-7,0;0,-6;7,0;-7,-15;14,-16;9,-3;14,10;30,6;-32,115;-48,112;26,74;18,34;-11,75;28,49;2,23;-16,42;-10,146;24,60;0,28;8,13;-2,8;-15,3;-11,12;-2,32;-14,-6;-5,9;7,31;-13,1;-6,9;-2,64;-6,11;-38,15;-17,-3;-24,-40;-38,-23;-17,-16;-6,-16;-28,11;-32,-12;-38,-5;-26,21;-66,14;-11,9;-35,-1;-17,-14;-22,-6;-13,-16;-20,-8;-36,-29;-60,-25;-25,12;-29,71;-18,8;-56,0;-76,54;-29,0;-81,-16;-90,16;-97,-16;-12,-45;22,-27;-2,-54;-23,-17;-2,-18;28,-61;-3,-30"]],["ศรีสะเกษ",14.825,104.418,["14411,104838;27,-50;2,-16;-30,-44;-3,-15;23,-12;4,-8;-24,-25;9,-58;-9,-15;-42,-32;-8,-20;14,-50;-17,-40;21,-128;21,-54;2,-24;-23,-46;4,-12;9,-6;13,3;0,-9;-38,-36;0,-13;14,-18;-23,-64;97,16;90,-16;81,16;29,0;76,-54;56,0;18,-8;29,-71;25,-12;60,25;36,29;20,8;13,16;22,6;10,11;20,6;22,-2;11,-9;66,-14;26,-21;38,5;32,12;28,-11;8,18;53,37;17,34;14,10;48,-16;6,-11;2,-64;16,6;44,36;15,20;47,31;25,37;8,13;-36,17;-28,5;-24,23;-109,80;-25,41;-6,44;-18,34;0,14;-30,17;-9,33;-20,31;-1,32;-12,33;3,21;-11,23;16,24;-5,47;-12,13;17,3;-1,10;-56,41;-9,1;-7,-13;-7,9;-4,25;-13,-2;-18,-14;-6,-11;8,-15;-8,-6;-82,7;-24,-6;-56,4;-44,30;-8,42;-28,47;-38,17;-26,-15;-17,3;-91,46;-21,32;-47,19;-3,-8;12,-24;-11,-22;-17,-11;-73,-17;-13,5;-28,25;-31,9;-14,0;-27,-19;-5,4;0,31;-41,30;-8,-2;3,-18;18,-31;-3,-29"]],["อุบลราชธานี",15.014,105.016,["14214,105047;10,-22;20,-17;57,-32;68,3;12,-5;12,-58;8,2;33,-20;8,-10;0,-31;5,-4;33,19;39,-9;28,-25;13,-5;73,17;17,11;9,14;1,16;-12,19;7,5;47,-21;18,-30;91,-46;17,-3;26,15;38,-17;28,-47;8,-42;44,-30;56,-4;24,6;82,-7;8,6;-8,15;6,11;18,14;13,2;4,-25;7,-9;7,13;9,-1;56,-41;1,-10;-17,-3;12,-13;5,-47;-16,-27;11,-20;-3,-21;12,-33;1,-32;20,-31;5,-19;65,21;37,-3;-12,-12;22,-33;37,-9;29,13;65,9;-2,21;6,16;3,51;23,27;25,-7;-25,85;0,28;7,12;30,23;17,1;16,-19;13,19;-12,24;-59,51;-1,35;-6,18;-56,25;-6,23;6,29;-29,18;-7,11;3,14;12,14;25,13;29,6;48,-7;26,4;125,45;36,25;30,12;60,-2;40,38;24,-4;28,-24;43,6;55,56;41,16;-45,130;-4,52;-28,116;-9,17;-8,2;-7,-6;-14,-31;-26,-25;-36,-1;-37,12;-82,39;-16,11;-19,25;-2,77;-14,44;-28,44;-39,28;-47,10;-52,-10;-62,-25;-82,-12;-37,-51;-14,-47;-13,-20;-22,-9;-18,6;-10,16;-4,20;4,39;-26,7;-26,-1;-42,-60;-42,-41;-55,-19;-23,0;-16,8;-4,22;-25,24;0,23;-20,3;-41,30;-9,12;-5,27;-13,-9;-25,-40;-19,-10;-32,17;-22,-8;-2,-25;-21,-1;-20,7;-10,-22;-41,-13;-22,2;-28,14;-76,-9;-66,14;-30,-2;-27,-13;-69,-61;-40,-18;-13,-48;-29,-33;13,-40;-35,-26;-18,-85;-16,-29;-99,-54;-17,-54"]],["ยโสธร",16.023,104.324,["15318,104379;17,-33;4,-45;29,-47;109,-80;24,-23;28,-5;36,-17;18,23;24,59;95,-55;6,-11;-6,-18;44,9;42,-4;35,-20;24,-40;-27,2;-10,-18;-12,-46;23,-6;12,13;14,-3;8,4;12,20;32,-25;13,-2;14,7;52,3;6,27;-5,50;6,11;54,9;36,-17;16,4;15,18;8,28;28,28;26,54;73,44;12,16;-1,20;6,13;65,30;13,16;9,24;-7,74;4,27;-27,24;-7,38;-56,28;-37,44;2,25;20,13;4,10;-24,23;-19,100;-7,11;-21,-2;-15,-13;-34,-182;-25,-40;-18,-13;-65,-28;-24,-23;-34,-10;-46,-38;-34,-8;-32,1;-22,-17;-100,-15;-33,16;-53,3;-5,17;-22,3;-9,7;-16,41;-21,8;-8,-3;-21,-30;-1,-46;-6,-16;2,-21;-65,-9;-29,-13;-14,1;-19,4;-23,31;-1,11;10,7;-37,3;-65,-21;7,-18;26,-11;0,-10"]],["ชัยภูมิ",16.014,101.877,["15806,102332;-4,-24;-17,-31;-32,-36;-2,-19;13,-7;-7,-6;-6,6;-6,-11;0,-28;-8,-16;-11,3;-24,-16;-20,0;-7,-14;-27,-14;-28,-34;12,-7;27,-38;-66,-36;-28,-42;-12,-6;-27,-4;-52,12;-31,-53;-12,-11;-51,-21;9,-42;-8,-35;-41,-77;-29,-87;-36,-38;-21,-35;-39,-139;1,-24;53,-32;33,-70;45,42;67,31;86,1;57,-9;79,12;63,19;15,-9;6,-30;19,-22;14,-5;99,-3;36,35;71,23;8,-6;12,-36;36,-14;61,-5;101,22;24,-2;33,22;9,-2;16,-16;23,14;76,17;26,23;22,1;36,40;33,21;12,4;28,-3;33,47;7,0;12,-13;14,-2;34,3;7,12;14,6;18,-9;24,4;4,13;-10,31;32,42;-20,30;5,31;-5,32;-29,33;15,26;-28,38;18,46;-25,76;-1,42;-11,14;-46,19;-16,34;-43,35;-14,22;-4,101;5,26;-16,37;-18,18;-20,42;-5,22;6,27;-14,23;5,19;15,4;-1,13;-28,9;-22,35;-9,1;-155,-48;-74,-55;-39,-21;-57,-63;-24,13;-29,66;-22,26;-4,15;-10,5;-8,-10;-68,-17;-44,-30;-14,-3;-33,5;-11,-5"]],["อำนาจเจริญ",15.858,104.766,["16294,104988;-17,27;-19,11;-67,3;-50,13;-36,37;-9,28;-41,-16;-55,-56;-43,-6;-28,24;-24,4;-40,-38;-60,2;-30,-12;-36,-25;-125,-45;-26,-4;-48,7;-29,-6;-25,-13;-12,-14;-3,-14;7,-11;29,-18;-6,-29;6,-23;56,-25;6,-18;1,-35;68,-64;3,-11;-13,-19;-16,19;-17,-1;-30,-23;-7,-12;0,-28;41,-126;9,-7;22,-3;5,-17;53,-3;33,-16;96,15;22,16;70,8;46,38;34,10;24,23;78,37;30,44;36,186;7,7;27,4;1,22;20,52;55,76;27,25"]],["บึงกาฬ",18.157,103.752,["18441,103387;-19,83;2,28;-9,51;-15,58;-22,32;-25,57;-9,89;-23,47;-35,26;-3,16;4,12;28,24;13,19;5,22;-2,24;-13,25;-19,19;-84,49;-120,54;-76,81;-20,-32;1,-46;-25,-7;-19,14;-46,2;-44,-23;-2,-14;16,-27;54,-26;-11,-38;-56,-18;-34,23;-32,-1;-6,-14;-12,-3;-15,-24;18,-30;16,-5;11,-14;36,1;2,-5;-9,-12;3,-7;29,5;-3,-18;-14,-16;18,-14;-10,-19;3,-32;-7,-5;-17,6;4,-18;24,-25;10,1;12,15;24,-1;12,-15;15,1;-7,-12;-27,-10;26,-36;14,-42;11,-6;3,-22;10,-13;17,-3;17,18;7,-26;26,-24;2,-15;18,-29;2,-35;-18,-28;-26,1;-17,-13;-10,-12;-3,-19;27,-34;25,-43;35,-37;40,-7;30,15;19,32;23,10;30,-12;13,-30;4,-30;16,-10;19,10;26,-3;39,-57;20,-6;24,10;36,39;10,24;15,80"]],["หนองบัวลำภู",17.239,102.311,["16944,102676;-113,-48;-61,-16;-9,-49;29,-42;8,-50;-8,-50;30,-84;32,-16;5,-11;22,-15;10,-20;0,-29;-32,-51;20,-55;8,-69;68,-36;9,11;16,40;22,23;17,41;5,1;36,-40;29,-8;16,-12;44,-113;27,-24;24,-8;45,33;32,3;48,42;44,-3;37,-31;37,-5;10,19;1,72;31,49;26,16;17,0;57,-20;31,26;4,14;-9,25;30,39;1,11;-31,106;13,28;-5,5;-55,0;-22,10;-44,7;-72,37;-38,10;-43,-8;-18,4;-9,7;-7,36;-10,8;-15,2;-31,-13;-14,1;-8,17;-27,20;17,55;0,35;-15,-16;-23,-8;-16,-25;-8,-34;-12,-9;-14,2;-77,43;-112,120"]],["ขอนแก่น",16.576,102.683,["16843,101985;18,32;5,29;19,25;-8,69;-20,55;32,51;2,17;-12,32;-22,15;-5,11;-32,16;-27,73;-4,21;9,40;-4,35;-9,29;-24,24;8,51;62,18;130,56;77,9;37,24;-32,13;-29,57;-38,45;-7,1;-11,-11;-18,8;-29,-1;-37,8;4,52;-11,22;-22,21;-4,23;72,158;-28,21;-31,-10;-28,4;12,23;25,10;-10,23;-31,10;-17,-1;-26,-7;-25,-17;-138,-6;-29,-31;-55,-27;-27,-24;-11,-38;-26,-25;-22,-77;-24,14;-19,-2;-45,-32;-44,-22;-26,-35;-19,-13;-54,0;-48,14;-50,3;-44,-8;-27,12;-13,23;-37,16;-66,-4;-65,30;-44,0;-32,9;-12,-36;-14,-14;-79,-7;-47,-20;-14,-35;1,-27;37,-46;9,-37;27,-20;19,-4;3,-8;-10,-26;8,-54;-12,-16;11,-88;-8,-47;-13,-32;41,-59;27,-1;17,-20;26,-17;11,5;33,-5;14,3;58,37;54,10;8,10;10,-5;4,-15;22,-26;29,-66;24,-13;57,63;39,21;69,53;145,48;24,1;20,-33;32,-15;-3,-12;-13,-1;-5,-19;14,-23;-6,-27;5,-22;20,-42;18,-18;16,-37;-5,-26;4,-101;14,-22;43,-35;16,-34;40,-16;16,-14;2,-45;25,-76;-18,-46;28,-38;55,36;41,4;30,80;52,85;-5,29"]],["อุดรธานี",17.451,102.882,["16874,102845;2,-12;64,-3;18,-8;11,11;7,-1;38,-45;29,-57;30,-10;0,-6;-35,-21;-73,-8;-21,-9;126,-131;63,-32;14,-2;14,12;6,31;16,25;23,8;15,16;0,-35;-17,-55;27,-20;8,-17;14,-1;31,13;15,-2;10,-8;7,-36;9,-7;18,-4;43,8;38,-10;72,-37;44,-7;22,-10;55,0;5,-5;-13,-28;12,-27;18,-90;-30,-39;9,-25;-4,-14;-31,-26;39,-30;69,-23;-32,-14;1,-12;79,-17;34,8;11,12;53,7;141,-28;15,14;59,17;36,3;-29,31;0,25;-22,12;-11,19;-13,-3;-20,12;2,9;18,17;6,25;-11,9;-8,29;-50,84;-21,12;-15,28;-25,27;-18,10;-27,4;-20,16;-9,19;-24,-4;-32,24;-8,77;-62,70;-68,-3;-10,43;-14,9;-1,6;7,52;-3,19;7,16;17,24;38,12;38,60;26,14;13,-3;30,6;38,-16;52,36;26,0;2,19;-10,46;-54,33;6,16;37,29;8,21;12,10;-22,23;-17,30;-12,9;-10,24;-23,24;9,14;31,10;12,9;25,59;-6,12;-34,23;-7,12;22,45;12,47;-18,-5;-12,15;-4,-16;3,-13;-43,-8;-6,-5;-27,12;-9,17;-11,4;-27,2;-29,-8;-84,2;-16,-27;2,-22;-6,-11;-63,-31;-16,-16;-66,-20;-50,22;-16,-16;-61,-29;-42,26;-14,66;-34,64;-2,37;15,24;-13,11;-28,53;-27,33;3,19;-4,11;-45,37;-9,23;-60,6;-3,-7;46,-36;10,-31;-26,-52;-30,-24;-48,2;-37,-24;-56,-3;-39,-30;-36,-16;24,-13;27,1;24,-24;22,-49;11,-51;14,-21;12,-42;-10,-59;6,-36;-45,-29;-72,-158;4,-23;22,-21;11,-22;-4,-44"]],["เลย",17.41,101.517,["17555,100938;-7,44;-21,37;-31,30;-34,83;34,32;15,3;12,35;69,45;87,110;6,27;31,20;5,-22;8,6;5,44;17,21;-31,15;26,15;19,20;27,53;18,-22;10,30;9,7;39,7;-14,22;31,20;10,16;17,93;128,37;19,8;15,16;-12,16;-10,39;-21,39;6,20;172,167;5,8;-2,28;-32,1;-17,-13;-10,-16;-13,-7;-147,-34;-15,-14;-141,28;-53,-7;-11,-12;-34,-8;-73,13;-8,6;1,10;30,12;-3,5;-64,20;-39,30;-57,20;-17,0;-32,-22;-25,-43;-1,-72;-10,-19;-37,5;-37,31;-44,3;-48,-42;-32,-3;-45,-33;-24,8;-27,24;-44,113;-16,12;-29,8;-36,40;-5,-1;-17,-41;-22,-23;-16,-40;-9,-11;-68,36;-19,-25;-5,-29;-18,-32;5,-29;-52,-85;-30,-80;-7,-59;15,-13;31,5;28,-9;56,4;31,-6;12,-4;28,-26;86,-40;-7,-19;-34,-22;-12,-40;8,-20;45,-22;30,-60;-9,-29;9,-33;-6,-12;4,-41;-9,-25;14,-16;37,-94;-8,-16;-25,-1;-38,-23;-6,-13;-2,-23;-6,-8;-16,-2;-24,7;-61,-9;-8,-15;-13,-8;-3,-33;22,-8;18,-30;25,11;28,-15;18,14;55,6;38,14;54,9;34,20;29,6;40,-24;7,-31;22,-15;10,-19;21,-16;2,-69;7,-13;21,-5;36,8;42,-8;32,-18;24,19;29,4;16,21;19,11"]],["หนองคาย",17.755,102.754,["18135,103089;17,38;15,12;54,12;29,17;30,118;15,10;-24,4;-19,-10;-16,10;-4,30;-13,30;-30,12;-23,-10;-19,-32;-30,-15;-40,7;-35,37;-25,43;-27,34;-9,-13;5,-23;-6,-19;-11,1;-32,20;-12,-10;-31,15;-14,0;-14,-7;-12,-47;-22,-45;7,-12;34,-23;6,-12;-25,-59;-12,-9;-31,-10;-9,-14;23,-24;10,-24;12,-9;17,-30;22,-23;-12,-10;-8,-21;-37,-29;-6,-16;54,-33;10,-46;-2,-19;-26,0;-52,-36;-38,16;-30,-6;-13,3;-26,-14;-38,-60;-38,-12;-17,-24;-7,-16;3,-19;-7,-52;1,-6;14,-9;10,-43;68,3;62,-70;8,-77;32,-24;24,4;9,-19;20,-16;27,-4;18,-10;25,-27;15,-28;21,-12;50,-84;8,-29;11,-9;-6,-25;-18,-17;-2,-9;20,-12;13,3;11,-19;22,-12;0,-25;29,-31;65,21;10,16;17,13;32,-1;-2,47;-10,18;-48,20;-28,41;-30,24;-43,50;-14,30;2,29;-45,46;-16,34;-7,36;0,86;-16,32;-40,12;-74,-17;-28,66;-3,22;40,-15;15,5;25,64;33,37;30,58;11,6;8,15;40,102;-28,65;7,18;45,35;76,-7;23,14;6,13;-6,-4"]],["มหาสารคาม",15.915,103.188,["16643,103163;-6,33;-11,4;-25,-18;-55,12;-60,-18;-51,22;-37,-20;-25,4;-7,9;-3,27;17,61;22,19;-32,13;-7,31;-54,29;-16,18;-13,28;-24,7;-12,-2;-35,26;-17,5;0,10;17,13;1,50;-80,-50;-25,-7;-27,-1;-36,13;-63,1;-54,14;-27,-17;-32,-10;-154,-33;-6,-13;5,-46;-10,-22;-17,-16;-56,-24;-25,-18;-7,2;-10,18;-18,3;-10,8;-19,39;-13,14;7,23;-1,21;-8,12;-13,4;-83,-24;-26,-74;48,-112;32,-115;24,-33;13,-3;11,10;19,-2;26,-33;28,-8;15,-22;49,-46;9,1;23,31;27,-2;63,-63;32,-9;44,0;65,-30;66,4;37,-16;8,-17;16,-13;24,-6;36,9;50,-3;48,-14;54,0;19,13;26,35;44,22;45,32;19,2;24,-14;22,77;26,25;3,23;16,25;46,30;28,11;29,31;27,0"]],["ร้อยเอ็ด",15.96,103.827,["16469,103868;-27,61;-3,41;6,39;-4,31;-37,6;-8,13;49,106;0,12;-10,15;-2,52;15,39;23,14;1,7;-6,4;-129,21;-7,4;-7,23;-62,-28;-8,-11;-1,-27;-11,-13;-78,-49;-21,-49;-28,-28;-18,-42;-15,-9;-42,18;-54,-9;-6,-11;5,-50;-6,-27;-52,-3;-14,-7;-13,2;-32,25;-12,-20;-8,-4;-14,3;-12,-13;-23,6;12,46;10,18;27,-2;-24,40;-35,20;-42,4;-44,-9;6,18;-6,11;-95,55;-24,-59;-40,-51;-7,-17;-51,-36;-15,-20;-44,-36;-16,-6;6,-9;13,-1;-7,-31;5,-9;14,6;2,-32;11,-12;15,-3;2,-8;-8,-13;0,-28;-24,-60;10,-146;16,-49;-5,-26;-25,-39;12,-66;-19,-43;74,24;22,-4;10,-25;-8,-31;13,-14;19,-39;10,-8;18,-3;10,-18;7,-2;25,18;56,24;17,16;10,31;-5,37;6,13;10,3;144,30;32,10;27,17;54,-14;63,-1;36,-13;52,8;80,50;10,23;3,9;-18,9;-4,21;5,18;17,1;-27,27;-1,13;7,14;-6,7;6,7;21,-14;-6,34;13,0;0,7;-9,25;29,8;17,12;37,4;25,-25;22,-4;21,-16;10,-1;75,101;9,19;3,43"]],["กาฬสินธุ์",16.622,103.679,["16826,103131;4,-6;24,-1;31,10;28,-21;37,23;8,6;-6,36;10,59;-12,42;-14,21;-11,51;-22,49;-24,24;-27,-1;-24,13;36,16;42,31;53,2;37,24;51,-1;27,23;21,36;5,16;-7,26;-43,39;-28,-1;1,45;-62,86;-9,8;-36,-4;-24,13;-23,38;-25,12;-34,62;-30,31;7,12;28,8;2,16;13,9;13,28;11,8;-11,38;-10,16;-76,59;-90,52;-18,-5;-31,4;-90,55;-95,6;2,-52;10,-15;0,-12;-49,-106;8,-13;37,-6;4,-31;-6,-39;3,-41;26,-57;-2,-47;-9,-19;-75,-101;-10,1;-21,16;-22,4;-25,25;-37,-4;-17,-12;-29,-8;9,-25;0,-7;-13,0;6,-34;-21,14;-6,-7;6,-7;-7,-14;1,-13;27,-27;-17,-1;-5,-18;4,-21;18,-9;-14,-34;0,-48;-20,-17;55,-37;12,2;24,-7;13,-28;16,-18;54,-29;7,-31;30,-9;2,-7;-24,-19;-15,-58;3,-27;7,-9;25,-4;37,20;51,-22;60,18;55,-12;25,18;11,-4;6,-33;33,5;78,1;32,20;36,5;31,-10;10,-19;-2,-7;-23,-7;-12,-20"]],["สกลนคร",17.358,103.845,["17981,103419;11,21;1,15;10,12;17,13;28,1;16,26;-2,35;-18,29;-2,15;-26,24;-7,26;-17,-18;-17,3;-10,13;-3,22;-11,6;-14,42;-26,36;27,10;7,12;-15,-1;-12,15;-24,1;-12,-15;-10,-1;-24,25;-4,18;17,-6;7,5;-3,32;10,19;-18,14;12,11;6,20;-3,4;-27,-6;-3,7;9,12;-2,5;-33,-2;-14,15;-16,5;-18,32;15,22;12,3;6,14;-45,13;3,17;-23,12;-3,11;-30,9;-16,-5;-12,9;-30,-18;-11,-27;-48,17;-30,-11;-37,-4;-43,-24;-81,39;-9,11;-8,34;4,4;18,0;-18,37;24,15;5,9;-6,67;17,85;-1,104;-63,2;-17,11;-67,6;-27,11;-39,-27;-31,-12;-51,-5;-43,-38;-28,2;-18,30;-15,0;-12,-11;-33,-59;-42,-21;-12,-27;-27,-37;-9,-42;6,-60;-35,-16;-20,-20;-5,-28;10,-16;11,-38;-11,-8;-13,-28;-13,-9;-2,-16;-28,-8;-7,-12;30,-31;34,-62;25,-12;23,-38;24,-13;36,4;9,-8;62,-86;-1,-45;13,-2;12,12;54,-3;6,-3;9,-23;45,-37;4,-11;-3,-19;27,-33;28,-53;13,-11;-15,-24;2,-37;34,-64;16,-69;45,-23;18,15;40,16;14,14;50,-22;46,11;20,9;16,16;61,29;8,13;-2,22;16,27;84,-2;29,8;27,-2;11,-4;9,-17;27,-12;6,5;43,8;-3,13;6,16;10,-15;32,12;14,0;31,-15;12,10;32,-20;11,-1;6,19;-5,19"]],["นครพนม",17.223,104.628,["18019,104203;-145,67;-17,18;-38,65;-85,56;-34,13;-34,30;-26,29;-84,174;-29,48;-77,54;-21,32;-56,27;-133,2;-68,-8;-147,-65;-22,-5;-92,10;-55,17;-37,-9;-14,-23;-14,0;-29,12;-12,-7;1,-15;20,-40;9,-5;41,1;6,-14;7,-71;-19,-67;35,-34;-8,-20;20,-34;-12,-28;21,-49;-2,-23;-16,-37;4,-17;11,-19;28,-29;27,37;12,27;42,21;33,59;12,11;15,0;18,-30;28,-2;43,38;51,5;31,12;39,27;27,-11;67,-6;17,-11;57,-1;6,-4;1,-88;-16,-93;5,-72;-5,-9;-24,-15;18,-37;-18,0;-5,-8;14,-38;85,-42;43,24;37,4;30,11;48,-17;11,27;34,18;8,-9;16,5;30,-9;3,-11;23,-12;-3,-14;4,-6;41,-10;32,1;34,-23;56,18;12,34;-36,25;-19,5;-16,27;0,11;46,26;46,-2;19,-14;25,7;-1,46;20,32"]],["มุกดาหาร",16.564,104.531,["16819,104758;-21,-1;-93,22;-90,-26;-43,-5;-43,7;-18,10;-14,18;-43,72;-32,24;-69,29;-59,80;-27,-25;-55,-76;-20,-52;-1,-22;7,-11;19,-100;24,-23;-4,-10;-20,-13;-2,-25;37,-44;56,-28;7,-38;27,-24;-4,-27;7,-74;-9,-24;-13,-16;7,-23;136,-25;6,-4;-1,-7;-23,-14;-15,-39;95,-6;90,-55;31,-4;18,5;90,-52;76,-59;5,28;8,11;47,25;-6,60;9,42;-28,29;-11,19;-4,17;16,37;2,23;-21,49;12,28;-20,34;8,20;-35,34;19,67;-7,71;-6,14;-41,-1;-9,5;-22,49;6,12;7,1;29,-12;14,0;14,23"]],["เชียงใหม่",18.837,98.697,["20062,99296;40,145;39,46;12,22;-15,17;-17,39;-11,-5;-18,-24;-11,-32;-24,3;-33,45;-7,35;-9,3;-52,-10;-41,-27;19,-19;27,-8;12,-25;-3,-21;5,-31;-18,-29;-44,-14;-23,-20;-28,4;-21,21;-27,6;-7,-24;-9,-10;-28,-15;-41,-9;-20,-13;-8,-28;-18,-13;-22,-34;-20,-10;-39,15;-9,22;-33,11;-17,14;-16,-5;-28,-24;-36,20;-30,-2;-63,20;-33,-9;-68,19;-22,-4;-19,-18;-50,-9;-61,19;-61,54;-58,16;-23,-29;-31,8;-47,-10;-18,-33;-22,-12;-6,23;-22,2;-49,16;-28,-2;-18,-15;-48,-16;-30,8;-27,-17;-6,3;-10,26;-26,-2;-21,-22;-31,-6;-5,-7;9,-20;58,-80;11,0;10,12;17,1;17,-7;8,-16;23,-19;21,-3;0,-40;-25,-36;-4,-34;-20,-25;14,-22;-1,-15;-139,-84;-44,-93;-42,-59;-12,-59;-8,-16;-22,9;-35,-18;-29,16;-25,-23;-11,-3;-12,35;-36,65;-16,12;-65,7;-29,16;-64,2;-78,-14;-32,12;1,29;-5,11;-111,35;-27,19;-81,-12;-17,-17;-14,-42;42,-88;-1,-41;-25,-55;-12,-6;-24,-2;-36,-38;-29,5;-17,11;-19,-1;-23,-15;-15,-53;-41,-20;-53,-1;-39,31;-28,-2;-32,-14;-19,22;-29,1;-22,-5;-16,-37;-8,-64;-19,-39;1,-17;53,-75;38,3;33,-9;21,-16;28,21;20,-21;63,11;16,-3;47,-18;6,-18;-3,-22;7,-5;69,2;29,34;18,8;22,-57;11,-12;50,-22;11,13;18,1;13,16;19,-2;16,-13;13,-20;61,-51;38,-54;47,-18;49,12;13,10;10,19;10,2;16,-2;40,-20;54,3;26,-16;76,27;16,-15;24,-4;50,53;42,19;-2,28;13,9;11,-6;22,-45;55,-43;58,3;39,-18;25,10;64,-1;44,12;7,-22;53,-15;61,28;48,12;53,-16;50,24;41,-14;26,30;41,11;14,27;1,18;-23,43;-17,16;-25,12;-18,24;-41,30;-10,18;-4,73;-20,38;30,26;-12,62;13,37;5,33;12,21;46,18;23,-4;44,-27;36,-35;82,22;69,-6;28,-13;22,8;74,8;16,-7;19,-24;28,-2;17,-15;49,-10;24,-37;32,-30;42,-5;1,11;-24,26;-7,18;17,15;16,50;29,26;7,17;18,108;44,59;-23,44;-39,32;4,15;24,36;15,39;33,27;25,8;62,-10;27,15;37,-8;69,11;34,19;26,37;17,44;6,41;-21,78;-41,60"]],["ลำพูน",18.133,98.998,["18530,99315;-29,-4;-8,-8;-2,-40;-15,-27;-110,-73;-15,-1;-31,-16;-18,-29;-32,-15;4,-18;-6,-31;-16,-32;-10,-6;-39,11;-28,18;-23,2;-17,11;-79,6;-61,31;-41,-1;-15,17;-26,3;-7,22;-48,43;-12,-1;-4,-17;-28,7;2,-42;-9,-17;-35,14;-25,-17;-20,-23;-29,-2;-19,-19;-45,-4;-19,-7;-6,-13;2,-25;31,-46;-2,-51;-22,-22;-39,-5;-15,-13;-31,-11;-32,-41;-17,-50;1,-52;17,-8;62,0;46,-13;18,7;10,-7;14,-1;12,6;10,32;10,9;14,0;58,-36;1,41;-23,55;-15,21;-2,20;12,34;14,15;80,15;31,-20;111,-35;5,-11;-2,-26;12,-10;21,-5;78,14;64,-2;29,-16;72,-10;45,-74;12,-35;11,3;25,23;29,-16;35,18;22,-9;8,16;12,59;42,59;44,93;139,84;1,15;-14,22;20,25;4,34;25,36;0,40;-21,3;-23,19;-8,16;-17,7;-17,-1;-10,-12;-14,2;-64,98"]],["ลำปาง",18.63,99.571,["19430,99687;-78,11;-29,12;-29,-8;-65,7;-68,27;-45,28;-50,17;-15,42;-29,18;-22,4;-3,37;-14,55;-43,27;-61,96;-23,13;-20,-2;-13,5;1,21;-12,24;-20,10;-15,0;-47,-23;-60,10;-40,-8;-19,12;-16,2;-29,-9;1,-20;-13,-29;-14,-8;-50,-6;-85,-48;-23,-37;-93,-57;-14,-42;-34,-27;-21,-27;-75,-52;-30,-4;-44,-34;-31,-57;-17,-20;0,-11;13,-24;-6,-15;-30,-10;-58,-72;-120,-109;-43,-31;-12,-63;-35,3;-54,44;-1,22;24,37;2,28;26,27;-16,6;-39,-3;-36,-23;-34,2;-5,-7;2,-19;-8,-7;-28,-3;-10,14;-28,6;-18,-19;-46,-6;-23,12;-10,14;-38,-8;-20,22;-9,20;-35,6;-27,-22;-43,0;-29,-15;-25,-52;7,-14;43,-29;7,-31;63,-39;33,-8;28,2;13,-9;3,-31;-5,-14;-12,-11;-21,-7;-28,-30;21,-40;0,-21;12,-19;4,-26;12,-22;29,-28;40,2;58,17;53,-8;32,-14;15,1;-1,29;10,13;59,7;19,19;29,2;20,23;25,17;35,-14;10,25;-5,32;6,3;24,-8;4,17;7,3;51,-42;12,-27;23,-1;15,-17;41,1;61,-31;79,-6;17,-11;23,-2;28,-18;39,-11;10,6;16,32;6,31;-4,18;32,15;18,29;31,16;15,1;110,73;15,27;-1,31;11,17;29,4;12,11;24,2;16,19;17,6;14,-1;10,-26;6,-3;30,18;19,-10;18,3;69,31;86,-18;2,-19;9,-4;22,18;11,24;9,6;40,7;31,-8;9,6;14,23;8,37;62,60;5,37;34,13;18,14;26,2;10,-20;82,13;56,25;67,3;37,-14;23,4;24,14;22,2;31,24;5,17;-7,11;-32,13;-8,19;-12,10;-19,3"]],["อุตรดิตถ์",17.719,100.531,["18372,101074;-36,72;-13,9;-32,-25;-45,-2;-27,12;-15,19;-9,4;-71,-21;-71,23;-13,-7;-29,-46;-77,-46;-39,-58;-10,-7;-55,-1;-12,-5;-14,-28;-6,-2;-18,11;-16,-17;-38,2;-21,-7;-17,-44;3,-10;16,-12;-3,-16;-26,-23;-32,-15;-42,-56;-46,-29;-27,-29;-19,-43;-54,-68;-37,-28;-19,-73;1,-8;14,-11;-1,-43;-34,-96;-13,-14;4,-22;-6,-20;-26,-31;-30,-16;-60,14;-12,-3;-42,-53;-5,-14;9,-26;-37,-130;13,-25;-11,-27;44,1;45,-13;18,10;19,23;34,12;53,-1;17,-12;14,-3;10,24;18,11;36,-15;41,-46;20,-9;5,-13;30,-22;15,3;12,21;15,13;64,10;29,-8;48,-46;28,-1;23,-25;-2,26;-19,32;29,35;19,11;9,43;-4,25;25,68;65,86;25,18;8,32;-4,20;-60,44;36,24;53,9;17,17;15,35;-5,13;6,21;1,59;11,7;1,28;21,27;-11,36;-3,58;-10,18;-1,72;61,82;49,24;17,24;9,2;15,-12;27,29;8,3;15,-8;23,14;122,155"]],["แพร่",18.058,99.926,["18815,100353;-20,-4;-13,19;-32,6;-10,23;-13,-3;-29,-23;-25,-4;-30,12;-10,27;-16,-14;-37,-6;-30,14;-56,10;-7,10;7,20;0,45;-17,19;-2,26;-14,9;-34,3;-65,-24;-19,-20;-41,-2;-21,9;-54,-31;-63,-17;-14,-9;-19,-43;-103,19;-12,-2;-15,-35;-17,-17;-53,-9;-33,-19;-3,-5;64,-49;-6,-42;-45,-44;-51,-73;-21,-60;4,-25;-9,-43;-19,-11;-29,-35;21,-40;-8,-106;-17,-31;-41,-23;-16,-18;10,-19;18,-9;47,-47;20,-62;-8,-42;-14,-29;-92,-83;-2,-28;-24,-37;4,-28;51,-38;35,-3;12,63;43,31;120,109;58,72;30,10;6,15;-13,24;0,11;17,20;31,57;44,34;30,4;75,52;21,27;34,27;14,42;93,57;23,37;85,48;50,6;14,8;13,29;-1,20;37,9;27,-14;40,8;60,-10;47,23;15,0;20,-10;19,42;-13,42;5,37;-8,111"]],["น่าน",18.826,100.837,["19614,100880;-3,123;-34,65;-10,28;-2,29;10,52;15,31;-12,30;-18,13;-37,6;-29,-5;-22,-14;-19,-45;-36,-15;-41,-6;-29,6;-8,24;-13,9;-17,-1;-83,20;-59,-3;-39,9;-78,82;-29,8;-40,-42;-47,-17;-41,-34;-18,-8;-79,4;-66,-23;-18,5;-23,24;-15,5;-32,-18;-25,-28;-17,-33;-43,-6;-51,-81;-30,-9;-28,-29;-20,-6;-36,21;-20,23;-122,-155;-23,-14;-15,8;-8,-3;-27,-29;-21,12;-20,-26;-49,-24;-61,-82;1,-72;10,-18;3,-58;11,-36;-21,-27;-1,-28;-11,-7;0,-54;-6,-30;4,-9;12,2;103,-19;19,43;14,9;63,17;49,29;10,1;16,-8;37,1;23,21;45,19;42,4;24,-8;4,-29;16,-15;1,-49;-7,-20;7,-10;56,-10;30,-14;37,6;16,14;10,-27;30,-12;25,4;29,23;13,3;10,-23;32,-6;13,-19;9,0;37,12;95,59;6,12;2,33;25,35;13,1;8,-6;5,-33;5,-2;51,18;0,30;-22,44;0,19;6,1;26,-20;30,11;15,41;29,29;11,-13;36,-9;29,0;39,-16;66,13;14,-3;5,-21;14,-13;-10,-17;8,-24;23,-15;24,-2;30,33;39,21;13,23;10,0;22,-15;18,11;15,21;1,26;-30,82;-30,38;55,55;70,57;7,15"]],["พะเยา",19.187,100.16,["19724,100390;-24,17;-66,12;-49,37;-48,6;-23,30;-19,57;1,18;12,8;-22,15;-10,0;-13,-23;-39,-21;-26,-32;-24,0;-31,22;-4,18;10,17;-14,13;-5,21;-14,3;-66,-13;-39,16;-29,0;-36,9;-11,13;-5,-2;-24,-27;-15,-41;-30,-11;-26,20;-6,-1;0,-19;22,-44;0,-30;-51,-18;-5,2;-5,33;-8,6;-13,-1;-25,-35;-2,-33;-6,-12;-95,-59;-26,-8;8,-111;-5,-37;13,-42;-19,-42;12,-24;-1,-21;13,-5;20,2;23,-13;61,-96;40,-22;17,-60;4,-39;21,-2;29,-18;15,-42;50,-17;45,-28;68,-27;65,-7;29,8;29,-12;78,-11;2,19;24,40;27,163;-9,11;-11,2;-40,-11;-24,1;-13,21;4,26;38,45;5,13;5,30;-8,34;22,6;24,51;26,2;19,16;15,-2;19,14;22,-2;35,18;23,35;1,45;25,29;9,44;54,53"]],["เชียงราย",19.961,99.906,["20445,99937;-9,15;-27,13;-22,21;-6,37;-8,13;-29,19;-26,44;-35,-2;-19,6;-16,14;-9,18;0,18;15,15;39,-1;20,42;36,12;24,19;19,30;8,37;-10,37;-21,20;-119,58;-32,25;-27,14;-12,25;-14,10;-15,33;18,18;-61,4;-40,-8;-135,-50;-51,-9;-16,-10;-18,-36;-9,-7;-28,-10;-46,-37;-18,-5;-22,11;-48,-45;-8,-12;-10,-46;-20,-18;-3,-50;-25,-37;-39,-17;-19,2;-16,-13;-15,2;-19,-16;-26,-2;-24,-51;-22,-6;8,-34;-5,-30;-5,-13;-38,-45;-6,-19;15,-28;24,-1;40,11;11,-2;9,-11;-27,-163;-24,-40;-2,-19;19,-3;12,-10;8,-19;32,-13;7,-15;-5,-13;-35,-26;-18,0;-27,-15;-28,-2;-29,13;-67,-3;-56,-25;-82,-13;-10,20;-26,-2;-18,-14;-34,-13;-5,-37;-62,-60;-8,-37;58,-16;61,-54;61,-19;50,9;19,18;22,4;68,-19;33,9;63,-20;30,2;36,-20;28,24;16,5;17,-14;33,-11;9,-22;39,-15;20,10;22,34;18,13;8,28;20,13;41,9;28,15;9,10;7,24;27,-6;21,-21;28,-4;23,20;44,14;18,29;-5,31;3,21;-12,25;-27,8;-19,19;41,27;52,10;10,-6;10,-38;34,-41;19,-1;25,52;18,9;11,-33;18,-23;18,12;25,5;16,-7;33,-33;77,-20;37,-36;17,-9;6,19;-37,63;-24,77;1,38;-15,34;18,56;9,79;15,17;68,34;18,40;10,59"]],["แม่ฮ่องสอน",18.404,97.891,["19808,98046;-31,27;-4,13;4,25;-11,21;-34,40;-14,41;-41,6;-12,19;5,25;20,44;-2,133;18,38;-42,5;-32,30;-24,37;-49,10;-17,15;-28,2;-12,16;-19,14;-78,-7;-22,-8;-28,13;-69,6;-82,-22;-36,35;-41,26;-26,5;-41,-15;-17,-24;-5,-33;-13,-37;12,-62;-30,-26;20,-38;8,-83;47,-38;18,-24;25,-12;17,-16;22,-39;0,-22;-14,-27;-41,-11;-22,-28;-41,12;-49,-24;-47,15;-29,-2;-91,-37;-53,15;-7,22;-44,-12;-64,1;-25,-10;-39,18;-58,-3;-55,43;-22,45;-11,6;-13,-9;2,-28;-42,-19;-50,-53;-24,4;-16,15;-76,-27;-26,16;-54,-3;-40,20;-16,2;-10,-2;-10,-19;-13,-10;-49,-12;-47,18;-38,54;-61,51;-13,20;-16,13;-19,2;-13,-16;-18,-1;-11,-13;-50,22;-11,12;-22,57;-13,-60;-38,-45;-1,-79;-56,-123;-13,-17;-6,-55;-14,-16;124,-139;26,-16;35,-3;30,-33;25,-10;35,-31;3,23;48,-13;62,34;26,34;84,-34;9,-26;29,5;55,-15;96,-66;9,3;7,15;15,7;33,-5;27,-64;-5,-13;-48,-19;-15,-14;27,-42;42,-33;69,-10;38,-25;80,-39;30,-28;-9,38;-46,28;-6,10;1,83;18,38;44,70;6,19;-1,53;13,56;52,14;80,-19;78,-8;37,-13;34,3;13,-4;49,-57;12,-4;38,45;54,14;19,11;46,62;29,21;96,2;19,-8;39,-41;11,4;4,30;20,8;36,-23;61,-16;43,33;38,42;15,7;23,-8;38,-1;13,9;5,37;29,62;31,31;6,29;30,6;55,-9;65,13;14,7;5,21"]],["นครสวรรค์",15.694,100.25,["15060,100443;35,-78;27,-14;16,3;17,-6;13,-39;120,-46;47,-32;25,-28;14,-34;48,-51;-2,-60;26,-12;60,-73;8,-19;-7,-18;14,-29;44,-36;70,-16;-1,-17;-10,-18;1,-11;14,-34;37,-41;2,-38;-14,-37;-30,-35;-14,-38;-36,-29;-20,-36;-1,-49;36,-45;25,-50;29,-11;63,-124;20,-15;19,-26;18,-39;-3,-41;31,-1;26,-32;42,-9;30,29;4,25;23,26;9,45;-4,15;-43,59;20,29;-1,19;8,26;-8,49;2,18;-14,38;2,8;19,16;1,58;-36,75;-13,10;-68,23;-15,18;3,11;40,54;66,28;27,5;94,58;57,69;47,7;78,36;39,11;41,-1;61,52;-12,15;-23,14;-45,9;-8,-4;-20,2;-54,14;-35,46;-26,1;-39,26;-62,21;-57,29;-30,48;2,22;-17,24;-3,18;4,18;27,3;5,12;-10,40;2,23;-14,44;5,40;-2,46;7,15;0,22;19,60;-6,62;-15,52;0,38;-39,7;-10,22;-19,15;-59,-3;-61,12;-58,22;-22,-10;-38,13;-32,-29;-50,-15;-27,-42;-18,-7;-34,10;-27,-6;-119,-126;-33,-28;-23,-31;-33,-25;-34,-6;-28,-38;-32,0;-26,-11;-28,-26;-21,-10"]],["อุทัยธานี",15.27,99.528,["14944,99616;20,-74;17,-25;20,-99;33,-10;17,-58;21,-27;-20,-28;-52,-15;-8,-31;20,-62;-1,-25;11,-28;-10,-61;21,-17;46,-57;23,-8;37,2;82,-13;13,16;32,20;99,24;28,16;21,-4;42,3;33,12;24,-23;31,-2;10,3;18,27;54,31;56,7;41,15;47,-4;3,41;-18,39;-19,26;-20,15;-63,124;-29,11;-25,50;-37,52;2,42;20,36;36,29;14,38;30,35;14,37;-2,38;-37,41;-14,34;-1,11;12,32;-17,10;-54,9;-44,36;-14,29;7,18;-3,10;-65,82;-26,12;-19,-1;-1,-23;-10,-4;-22,24;-28,17;-24,1;-29,-13;-15,1;-1,15;-8,-21;19,-13;11,-41;1,-66;-9,-46;17,-25;15,-102;-24,-37;-22,-6;-25,11;-46,7;-37,18;-64,42;-11,13;-10,-2;-31,-18;-27,-36;-5,-15;-16,-13;-26,6;-12,-5;32,-69;-1,-12;-7,-17;-38,6;-3,-18"]],["กำแพงเพชร",16.401,99.51,["16688,99904;-56,-11;-46,24;-4,24;-26,59;-22,20;-38,12;-128,-54;-30,17;-61,-52;-41,1;-39,-11;-78,-36;-43,-5;-54,-64;-34,-24;-67,-41;-27,-5;-72,-33;-4,-14;-33,-46;26,-25;44,-11;26,-15;20,-49;15,-23;3,-33;-3,-28;-21,-20;14,-42;-2,-18;8,-49;-8,-26;1,-19;-20,-29;43,-59;4,-15;-9,-45;-23,-26;-4,-25;-30,-29;34,-4;23,5;28,-16;43,5;10,-8;5,-20;12,-12;98,-19;65,15;14,-3;18,-17;50,-8;120,17;14,-2;17,-15;41,-9;19,15;-4,23;4,27;-9,29;5,32;29,50;22,16;5,45;13,18;31,13;47,-9;30,2;21,21;30,12;20,15;61,2;13,18;16,10;35,3;39,16;-22,41;14,53;1,78;-20,24;-35,6;-11,8;-83,137;4,158;-48,53"]],["ตาก",17.004,98.844,["16850,98525;43,-16;13,-25;44,-9;62,-39;28,-36;6,-20;1,-49;5,-18;13,-13;22,-14;13,9;8,-1;0,-26;8,-2;21,13;15,-23;49,-35;23,-35;88,-93;47,2;14,-6;19,-40;13,-14;42,-17;58,-35;27,-49;23,-26;14,16;6,55;13,17;56,123;1,79;38,45;13,60;-18,-8;-29,-34;-55,-3;-21,6;3,22;-8,20;-45,16;-16,3;-63,-11;-20,21;-28,-21;-21,16;-33,9;-38,-3;-51,71;-3,21;19,39;8,64;16,37;22,5;29,-1;19,-22;32,14;28,2;39,-31;53,1;41,20;15,53;23,15;19,1;17,-11;29,-5;39,40;30,4;28,57;-58,36;-14,0;-10,-9;-10,-32;-12,-6;-14,1;-10,7;-18,-7;-46,13;-62,0;-17,8;-1,52;20,55;31,39;29,8;15,13;36,4;17,11;12,25;-2,38;-31,46;-23,0;-38,16;-47,5;-50,-17;-45,0;-7,14;-17,12;-12,22;-4,26;-12,19;0,21;-21,40;28,30;21,7;12,11;5,14;-3,31;-13,9;-28,-2;-33,8;-63,39;-109,-3;-36,9;-24,-25;-33,-18;-45,3;-57,-13;-27,9;-10,29;-26,25;-6,13;-39,-16;-35,-3;-16,-10;-13,-18;-61,-2;-20,-15;-30,-12;-21,-21;-30,-2;-47,9;-13,-3;-18,-10;-11,-15;-7,-48;-22,-16;-29,-50;-5,-32;9,-29;-4,-27;4,-23;-19,-15;-41,9;-23,16;-128,-16;-50,8;-23,19;-26,0;-44,-14;-96,16;-14,10;-7,22;-12,11;-43,-5;-28,16;-23,-5;-65,9;-11,4;-26,32;-78,5;-41,-15;-56,-7;-54,-31;-22,-29;-37,1;-24,23;-33,-12;-42,-3;-21,4;-28,-16;-99,-24;-32,-20;-13,-16;32,-42;22,-45;37,-18;50,-41;47,-29;24,-30;34,-10;26,-40;6,-3;7,10;10,-2;102,-66;22,-56;19,-23;16,-41;60,-1;101,31;84,-5;57,15;70,-37;9,9;-10,34;5,29;29,25;36,15;10,21;-7,78;-17,25;9,24;34,28;44,2;20,6;50,41;104,19;19,0;24,-18;32,-42;34,-3;-16,-21;-58,-17;-23,-13;-47,-61;-43,-30;-12,-16;14,-19;87,-21;29,-13;11,-1;31,12;18,-8;89,-68;31,4;19,-6;18,-15;23,-35;19,-14;39,-12;22,-29;18,-2;19,8;17,12;14,30;23,16;17,-27;26,-1;5,8;-12,24"]],["สุโขทัย",17.244,99.701,["17161,99969;5,-19;-3,-34;-8,-2;-33,13;-14,24;-27,14;-39,46;-42,75;-31,41;-13,5;-31,-9;-16,8;-13,-12;1,-54;-6,-32;-34,-11;8,-66;-83,-37;-30,-31;-18,5;-10,39;-8,7;-15,-6;-13,-29;48,-53;-4,-158;83,-137;11,-8;35,-6;20,-24;-1,-78;-14,-53;28,-54;26,-25;10,-29;27,-9;57,13;45,-3;33,18;17,21;12,4;31,-9;109,3;-7,31;-43,29;-6,19;24,47;29,15;43,0;27,22;35,-6;9,-20;20,-22;38,8;10,-14;18,-11;51,5;18,19;28,-6;10,-14;23,2;13,8;0,24;37,0;36,23;34,4;21,-7;66,56;14,29;8,42;-4,20;-18,45;-45,44;-18,9;-10,19;16,18;41,23;19,37;6,82;-23,25;-28,1;-48,46;-36,9;-57,-11;-15,-13;-12,-21;-15,-3;-30,22;-5,13;-20,9;-41,46;-36,15;-18,-11;-10,-24;-14,3;-17,12;-53,1;-34,-12;-19,-23;-18,-10;-45,13;-44,-1;-5,-14"]],["พิษณุโลก",16.975,100.49,["17708,100956;-53,-23;-59,-47;-22,0;-12,16;-7,36;-19,-11;-16,-21;-29,-4;-29,-19;-27,18;-42,8;-36,-8;-21,5;-7,13;-2,69;-21,16;-10,19;-22,15;-7,31;-40,24;-29,-6;-34,-20;-54,-9;-38,-14;-55,-6;-18,-14;-28,15;-25,-11;-18,30;-22,8;-1,-31;-45,-38;-11,-21;-46,-46;-9,-32;-24,-4;-16,12;-47,9;-19,11;-18,-18;-8,-34;-18,-18;-49,-19;-49,7;-62,-39;-28,-10;-9,-25;-28,-44;-7,-23;-33,-10;-32,-25;81,-86;26,-1;57,-24;16,-8;11,-16;-9,-71;9,-42;-20,-83;8,-23;-10,-8;-6,-19;35,-12;-7,-13;46,-7;10,-21;-27,-62;-54,-57;-17,-83;38,-12;22,-20;26,-59;4,-24;39,-22;21,-2;42,11;13,29;11,7;12,-8;10,-39;11,-6;15,5;12,21;10,6;83,37;-8,66;34,11;6,32;-1,54;9,11;20,-7;31,9;16,-7;70,-114;39,-46;27,-14;14,-24;33,-13;8,2;3,20;-5,37;16,37;-13,25;34,116;3,22;-9,18;5,14;42,53;12,3;60,-14;30,16;26,31;6,20;-4,22;13,14;34,96;1,43;-14,11;-1,8;19,73;37,28;54,68;19,43;27,29;46,29;42,56;32,15;26,23;3,16;-16,12;-3,10;7,28;13,18"]],["พิจิตร",16.232,100.374,["16594,100237;-10,18;-46,7;7,13;-35,12;6,19;10,8;-8,23;20,83;-9,42;9,65;-11,22;-73,32;-26,1;-81,86;-85,29;-29,-4;-64,-49;-21,-10;-51,4;-43,-8;-24,77;-40,60;-18,3;-41,-15;0,-38;15,-52;6,-62;-19,-60;0,-22;-7,-15;2,-46;-5,-40;14,-44;-2,-23;10,-40;-5,-12;-27,-3;-4,-30;20,-30;-2,-22;30,-48;57,-29;62,-21;39,-26;26,-1;35,-46;54,-14;20,-2;8,4;45,-9;59,-46;134,54;17,83;54,57;27,65"]],["เพชรบูรณ์",16.259,101.21,["16766,101791;-41,-4;-25,-13;-30,-23;-15,-23;29,-36;5,-32;-5,-31;20,-30;-32,-42;10,-31;-7,-16;-21,-1;-18,9;-14,-6;-7,-12;-34,-3;-14,2;-12,13;-7,0;-33,-47;-28,3;-12,-4;-33,-21;-36,-40;-22,-1;-26,-23;-76,-17;-23,-14;-16,16;-9,2;-33,-22;-24,2;-110,-22;-52,5;-34,12;-14,38;-8,6;-71,-23;-29,-32;-18,-4;-99,7;-24,27;-4,27;-15,9;-63,-19;-79,-12;-57,9;-86,-1;-78,-40;-34,-33;30,-37;12,-8;29,-5;26,-18;6,-36;-12,-42;3,-26;31,-45;2,-37;15,-13;38,-56;-3,-49;-13,-52;32,-136;18,7;27,42;50,15;32,29;38,-13;22,10;58,-22;61,-12;64,1;14,-13;10,-22;9,-4;30,-3;55,15;18,-19;26,-44;21,-75;46,6;46,-5;26,11;52,43;22,10;19,0;85,-29;32,25;33,10;7,23;28,44;9,25;28,10;62,39;49,-7;49,19;18,18;8,34;18,18;19,-11;47,-9;16,-12;24,4;9,32;46,46;11,21;45,38;4,64;13,8;5,13;64,11;24,-7;16,2;6,8;2,23;6,13;38,23;25,1;8,16;-37,94;-14,16;9,25;-4,41;6,12;-9,33;9,29;-30,60;-45,22;-8,20;12,40;34,22;7,19;-86,40;-28,26;-12,4;-31,6;-56,-4;-28,9;-27,-5;-12,3;-7,10;7,59"]],["ราชบุรี",13.496,99.613,["13212,99186;18,4;71,-17;28,14;98,1;155,-36;133,1;9,-6;7,57;36,47;-7,26;9,20;-19,45;32,106;17,25;-29,26;-15,38;4,11;31,33;7,36;23,57;-5,123;8,10;35,14;9,18;72,30;5,21;-18,52;-22,9;-25,0;-35,10;-44,-10;-26,4;-33,-6;-23,18;-5,10;6,16;22,28;-3,9;-16,9;-25,1;-5,32;-8,7;-46,-2;-8,-2;-31,-26;-95,-11;2,-28;-14,-35;19,-49;-4,-10;-47,-22;-40,-2;-40,-19;-52,-14;5,-94;-21,-61;-40,-35;-56,-4;-16,-29;-8,-53;6,-53;-19,-26;10,-25;-9,-21;14,-42;12,-14;22,-51;-22,-26;-40,-5;-23,-42;3,-8;31,-15;35,-69"]],["กาญจนบุรี",14.332,99.297,["15326,98534;29,26;47,9;51,-2;149,-23;73,0;-16,41;-22,30;-13,43;-108,72;-10,2;-7,-10;-6,3;-26,40;-34,10;-24,30;-47,29;-50,41;-37,18;-22,45;-32,42;-82,13;-37,-2;-25,10;-44,55;-21,17;10,61;-11,28;1,25;-18,51;6,42;-25,17;-63,13;-20,-3;-26,-24;-28,6;-6,9;2,25;-68,60;10,31;-11,24;-21,7;-21,-9;-32,23;9,46;28,24;68,15;-11,56;17,29;1,29;-9,20;-116,107;-16,35;-5,24;-19,23;-15,-3;-18,-18;-44,45;-13,-10;-30,-56;-181,-7;-39,6;-50,-2;-37,-12;-40,-43;-12,-2;-59,9;-4,16;-13,13;-21,9;-27,-4;-12,5;-20,14;-10,22;-23,9;-14,19;-11,3;-6,-11;-72,-30;-9,-18;-40,-19;-4,-39;6,-89;-23,-57;-7,-36;-31,-33;-4,-11;15,-38;29,-26;-17,-25;-32,-106;19,-45;-9,-20;7,-26;-36,-47;-7,-57;39,-38;16,-8;48,-11;43,0;12,-10;6,-19;27,-13;35,-41;41,-22;37,-32;41,-8;16,-10;27,-63;88,-118;24,-23;46,-24;-2,-37;28,-26;9,-30;17,-21;56,-45;139,-70;11,-25;60,-22;20,-13;113,-121;84,-54;20,-8;19,4;20,-17;57,0;67,-31;13,0;29,13;21,-5;32,-31;23,-8;73,31;42,-14;-2,38;8,18;63,50;-1,35;-27,52;-4,22;22,3;16,-18;14,7;12,15;34,-2;27,78;-20,40;-15,15;-22,4"]],["สุพรรณบุรี",14.43,100.034,["14955,100212;-33,-18;-15,11;3,18;-7,2;-55,-2;-23,-11;-35,20;-17,-16;-19,-6;-43,10;-26,-4;-30,9;-21,-5;-22,-15;-21,12;-19,-19;-8,-1;-52,20;-24,25;-2,12;-42,4;-41,24;-76,-7;-77,-21;-23,1;-50,-34;-23,-50;-13,-13;0,-135;5,-37;-36,-59;-44,-48;-4,-67;21,-9;13,-13;4,-16;66,-9;45,45;37,12;50,2;39,-6;181,7;30,56;13,10;44,-45;18,18;15,3;19,-23;5,-24;16,-35;116,-107;9,-20;-1,-29;-17,-29;11,-56;-68,-15;-28,-24;-9,-46;32,-23;21,9;21,-7;11,-24;-10,-31;68,-60;-2,-25;11,-11;23,-4;26,24;12,3;71,-13;23,-18;54,16;20,28;-21,27;-17,58;-33,10;-20,99;-17,25;-20,74;3,18;38,-6;8,24;-32,74;-9,71;-30,74;-13,99;22,69;6,6;18,-4;8,4;-17,72;-22,23;31,72"]],["นครปฐม",13.917,100.072,["14177,100221;-10,56;-11,6;-76,-3;-51,-16;-49,30;-51,-8;-34,4;-96,46;-48,-9;-21,5;-8,-10;-18,-49;-13,1;-10,-9;-18,0;-6,-48;18,-27;3,-79;6,-32;8,-7;3,-27;6,-7;21,1;19,-14;-25,-35;-1,-18;30,-24;29,7;26,-4;44,10;78,-16;14,-21;9,-44;11,-3;14,-19;23,-9;10,-22;20,-14;12,-5;27,4;4,67;44,48;36,59;-5,37;0,135;13,13;23,50"]],["สมุทรสาคร",13.566,100.225,["13491,100401;-1,-45;-8,-19;35,-62;-19,-10;-21,-28;-51,-148;29,-12;49,-39;95,11;31,26;54,4;-9,111;-18,27;4,42;5,8;12,-3;13,10;13,-1;18,49;8,10;-81,17;-9,5;-4,15;-15,16;-61,20;-52,7;-17,-11"]],["สมุทรสงคราม",13.404,99.974,["13426,100089;-23,-50;-36,-17;5,-21;-6,15;-33,-10;-11,-12;-12,-31;-18,-2;-4,-15;-15,-17;1,-26;-35,-8;8,-22;22,-15;39,6;20,-5;52,14;40,19;40,2;50,24;1,8;-19,49;14,35;-2,28;-49,39;-29,12"]],["เพชรบุรี",12.873,99.596,["12567,99405;23,-11;27,-50;36,-34;13,-33;37,-10;14,-43;18,-10;57,-3;41,-36;41,-7;40,-15;42,14;20,-2;19,-14;43,-58;20,-5;46,15;67,-1;17,12;12,59;12,13;-35,69;-31,15;-3,8;23,42;40,5;22,26;-22,51;-12,14;-14,42;9,21;-10,25;19,26;-6,53;8,53;16,29;56,4;33,27;28,69;-5,94;-20,5;-39,-6;-22,15;-9,19;36,11;-1,26;15,17;4,15;-33,6;-41,32;-65,75;-57,14;-39,16;-33,-11;-58,-40;-119,-29;-57,-36;-80,-23;-74,-4;-8,-42;-1,-94;-47,-66;4,-44;-8,-41;-18,-39;-13,-10;7,-29;20,-21;14,-59;0,-41;-19,-70"]],["ประจวบคีรีขันธ์",12.305,99.727,["12126,99466;3,-14;18,-3;27,23;13,2;41,-18;39,-2;42,-27;74,-6;62,-30;21,-4;42,17;59,1;21,89;-15,77;-21,25;-7,29;13,10;18,39;8,41;-4,44;47,66;1,94;8,42;-96,20;-63,-4;-22,4;-72,30;-14,1;-15,-8;-84,-21;-29,26;-48,11;-13,-4;-27,-28;-36,-7;-45,-26;-104,-100;-43,-24;-46,-8;-36,14;-5,-3;-6,-21;-7,-3;-49,7;-23,-6;-12,6;-4,-37;-27,-28;-187,-110;-83,-16;-76,-33;-30,-24;-58,-3;-62,20;-19,0;-16,-17;20,-7;-1,-16;-11,-17;-25,-21;-29,-12;-40,2;-54,17;-42,-12;-8,-42;-33,-50;1,-72;8,-29;-7,-44;11,-40;36,-72;34,-13;9,11;39,23;13,31;8,7;90,30;60,45;63,28;56,48;59,14;61,50;20,9;80,4;17,9;10,16;7,65;9,12;86,64;90,23;9,-2;17,-36;31,-31;22,-7;61,19;20,1;17,-7;13,-14;6,-19;14,-16;28,4;78,24;9,-4;3,-19;-18,-57"]],["นครศรีธรรมราช",8.374,99.782,["9312,99772;-4,10;15,21;-12,12;-16,39;-21,-1;-16,7;-32,18;7,8;-75,0;-20,5;-36,25;-64,3;-37,14;-21,-14;-101,12;-16,-5;-31,13;-194,20;-32,8;-27,17;-33,57;-120,57;-8,6;-17,35;-12,5;-3,14;11,28;104,-21;14,-34;8,20;-22,30;-52,39;-132,51;-198,32;-180,39;-13,-63;-52,-124;-72,-25;22,-85;25,-27;22,-5;15,-11;18,-43;-19,-144;-19,-19;-9,-45;-6,-7;12,-8;39,-4;71,17;14,-10;5,-11;-11,-119;-26,-15;-17,-23;-17,-7;-15,-17;-27,-8;-3,-6;-4,-28;17,-41;1,-63;39,-31;14,-32;14,-12;17,12;24,6;33,-13;16,-20;50,-24;30,11;31,-5;44,24;80,1;14,-5;28,-35;57,-37;52,15;42,30;64,-4;2,10;-19,27;-1,13;26,37;16,39;38,39;35,2;32,40;30,6;32,27;23,6;38,-4;56,6;3,20;9,9;58,31;3,18;-14,16;11,20;0,17;15,32;7,5;24,-6;6,25;12,15;75,17;-8,21;9,15;55,-1;6,-7;5,-26;30,-20;74,24;56,-4;29,21"]],["กระบี่",8.133,98.984,["7655,99257;16,-13;15,-38;19,-13;39,-55;23,-7;0,-7;-34,-2;-27,-10;-14,-21;7,-35;24,-23;66,-5;26,-14;32,42;12,6;66,8;-20,-20;-1,-22;39,-28;13,-32;20,-8;31,0;24,-31;20,-11;-8,-19;-22,-11;-18,-44;4,-15;38,-16;7,-13;-17,-11;-11,-19;23,-5;21,-18;147,-3;39,-17;-28,-14;0,-6;73,-4;9,-7;-23,-48;3,-17;-7,0;0,-7;65,2;35,40;26,-5;45,16;22,-12;82,-2;15,37;14,9;40,4;6,21;42,22;-2,18;-27,29;-3,49;-22,19;-14,27;-21,20;-20,10;-28,-29;-22,-14;-43,23;-58,-17;-23,7;-48,3;-27,9;9,33;-9,59;11,33;26,26;-8,64;-10,16;-12,40;1,30;19,55;-21,15;-28,35;-91,1;-44,-24;-42,4;-13,-10;-49,20;-23,24;-33,13;-24,-6;-17,-12;-14,12;-23,8;-32,-14;-36,-36;-8,-2;-27,18;-30,6;-39,23;-54,-29;-39,-55","7644,99035;-35,41;-36,0;-36,10;-58,31;-12,-17;13,-23;24,-20;58,-26;61,-4;14,-6;7,14","7657,99124;-50,0;-11,-7;-2,-8;29,-39;40,-25;12,22;-6,38;-12,19"]],["พังงา",8.577,98.394,["8369,98649;11,6;17,-51;-22,-5;-15,-47;-24,-26;-5,-16;12,-10;0,-6;-18,-7;11,-21;-13,0;2,-20;-8,-18;-11,-6;-12,31;-78,10;-41,-17;-27,-21;16,-13;0,-6;-15,-4;-12,-11;14,-16;34,-18;10,-26;15,-7;6,-31;10,-12;58,-3;29,-16;93,-20;128,-43;22,-1;25,12;-41,13;-25,24;20,6;34,-33;82,20;22,-1;53,-19;34,31;91,11;34,22;39,9;51,32;5,8;-6,31;22,-6;39,33;-17,-49;8,-9;26,-3;11,12;1,24;8,16;32,-11;60,-43;45,-6;-9,18;26,31;10,-19;15,0;47,24;47,14;12,34;-4,13;-37,39;-18,52;-13,5;-48,0;-25,-21;-29,-8;-26,3;-16,-16;-64,6;-14,-15;-84,24;-2,-13;-18,-31;-15,-8;-33,8;-17,-6;-7,3;-10,43;-29,37;-48,34;-3,27;-6,5;-80,-2;-17,-19;-21,-11;-6,-21;-12,-5;-29,37;3,41;15,37;-19,51;-40,-4;-14,-9;-15,-37;-82,2;-22,12;-45,-16;-26,5;-12,-17","9380,97872;24,-32;8,-5;13,9;4,13;-9,11;-30,8;-10,-4","8105,98541;-26,46;-16,15;-28,8;-109,2;-22,-8;1,-16;34,-17;47,-8;7,5;3,12;19,2;17,-8;5,-19;34,-18;52,-9;-18,13","8171,98638;-81,-17;16,-41;13,-10;6,5;5,22;17,-5;45,32;-6,12;-15,2","9145,98296;-28,21;-41,6;-21,-21;-6,7;-13,-35;1,-20;12,-14;101,8;10,25;-15,23","9425,97870;17,-20;19,3;12,19;-6,23;-14,5;-14,-5;2,-25;-16,0","9004,98288;-26,23;-20,-4;-81,-36;2,-9;39,-11;22,5;57,-4;16,9;-9,27"]],["ภูเก็ต",7.971,98.347,["7904,98419;13,13;-15,8;-15,0;-12,-8;-10,-32;-15,-5;-35,3;17,-36;1,-18;-47,-11;-15,-10;-3,-14;9,-17;79,-11;34,-13;14,17;13,-4;11,-27;26,20;20,-8;29,15;66,-7;61,16;62,-9;-7,15;1,16;-16,18;-61,14;10,16;-36,46;16,17;-3,9;-13,7;-17,-1;-39,-19;-34,0;-20,-21;-37,4;-32,17"]],["สุราษฎร์ธานี",9.005,99.011,["9791,99145;-126,28;-67,39;-55,11;-77,42;-74,59;-2,-33;-13,-2;-20,-34;-21,-19;-16,-6;-42,4;-46,21;-13,96;-26,27;8,97;19,27;50,19;12,15;-7,58;27,78;14,17;-4,45;9,6;-1,13;-8,19;-29,-21;-56,4;-78,-23;-7,11;-19,8;-5,26;-6,7;-52,3;-12,-17;8,-21;-75,-17;-12,-15;-6,-25;-24,6;-7,-5;-15,-32;0,-17;-11,-20;14,-16;-3,-18;-58,-31;-9,-9;-3,-20;-56,-6;-38,4;-23,-6;-32,-27;-30,-6;-32,-40;-35,-2;-38,-39;-16,-39;-26,-37;1,-13;20,-34;-67,1;-42,-30;-45,-15;-20,5;-26,20;-19,-55;-1,-30;12,-40;10,-16;8,-64;-26,-26;-11,-33;9,-59;-10,-30;28,-12;48,-3;23,-7;58,17;43,-23;22,14;25,29;23,-10;25,-24;10,-23;22,-19;5,-53;28,-32;-5,-17;-35,-14;-8,-12;-1,-11;19,-51;-15,-37;-3,-41;25,-34;14,-1;8,24;21,11;17,19;80,2;6,-5;3,-27;48,-34;29,-37;10,-43;7,-3;17,6;33,-8;15,8;18,31;2,13;84,-24;14,15;49,-8;18,4;13,14;26,-3;26,6;35,24;49,-3;13,-20;37,24;9,14;12,42;-19,19;12,63;22,5;6,-20;38,-1;0,23;16,6;13,-10;10,3;8,22;56,50;17,23;27,-7;12,-16;19,-1;30,21;53,15;-1,19;47,97;-9,33;13,61;-4,29;5,10;23,19;29,48;4,43","9542,99699;-21,4;-8,-22;6,-13;23,31","9586,100070;-11,16;-14,5;-11,-11;-86,-19;-14,-29;-21,-6;-3,-7;-8,-72;57,-10;19,-11;18,15;54,-15;12,10;3,23;-17,85;3,18;19,8","9796,100035;-20,32;-34,12;-77,11;55,-102;12,5;11,-3;22,-19;37,17;-6,47"]],["ระนอง",9.517,98.58,["10351,98747;149,43;20,1;63,-14;27,-25;13,-4;66,19;75,63;6,38;18,11;-12,18;-20,12;-6,13;-8,2;-49,-18;-17,18;-7,16;-18,4;-14,17;-34,15;-38,-21;-29,12;-24,-19;-6,-15;-20,-19;-30,-11;-39,2;-20,14;-13,25;-31,9;-52,-26;-9,-13;-36,3;-48,-23;-20,2;-62,42;-57,-8;-21,-15;-31,-12;-11,-12;-5,-25;-10,-14;-47,-34;3,-29;-9,-18;-40,-38;-41,-12;-24,-21;-10,-22;-37,-37;-23,-6;-86,29;-15,-3;-36,66;-25,23;-19,1;-12,16;-13,0;-10,8;-77,-74;-8,-22;-10,-3;-13,10;-16,-6;0,-23;-38,1;-6,20;-22,-5;-12,-63;19,-19;-12,-42;-9,-14;-37,-24;10,-35;41,-46;-12,-40;34,7;54,28;88,18;28,14;-21,30;38,44;10,-3;0,-34;20,-11;8,-20;17,9;14,18;0,10;20,14;31,-20;1,16;8,3;19,-19;6,6;-16,31;2,13;18,5;19,17;12,-45;-15,-7;0,-6;35,0;8,8;5,26;10,13;45,28;-34,-34;2,-9;15,-10;11,-17;17,8;30,28;-11,11;5,16;6,-6;11,15;10,5;10,-18;28,20;10,39;10,2;3,-20;-6,-3;14,-10;20,4;91,58;77,28;44,23;86,18;37,15;22,1","9768,98412;-35,5;-27,-19;22,-13;14,5;33,22;-7,0"]],["ชุมพร",10.381,99.076,["10945,99055;52,22;16,16;26,48;-34,13;-36,72;-11,40;7,44;-8,29;-1,72;33,50;8,42;-30,-9;-23,2;-62,19;-16,-3;1,-9;11,-9;-1,-33;-7,-18;-68,-8;-90,-60;-31,-1;-6,-30;-12,-17;-32,-25;-68,-14;-17,-10;-11,-33;-21,-2;-6,25;-36,-24;-15,-4;-13,7;-32,42;-48,-4;-7,-7;-1,-22;-12,-22;21,-11;13,-23;-10,-39;-11,-9;-54,6;-15,11;-56,56;-3,11;5,19;-19,-13;-4,-41;-108,-49;-27,1;-51,26;-12,-3;-10,-14;-12,-4;-45,7;-78,0;-18,7;-21,-20;-38,-7;-4,-43;-29,-48;-23,-19;-5,-10;4,-29;-13,-61;9,-33;-47,-97;4,-15;-9,-8;-47,-11;-30,-21;25,-23;32,-64;19,1;93,-29;22,10;31,33;10,22;24,21;41,12;40,38;8,15;-4,27;6,10;43,29;10,14;5,25;11,12;31,12;21,15;57,8;62,-42;20,-2;48,23;36,-3;9,13;52,26;31,-9;13,-25;20,-14;39,-2;30,11;20,19;6,15;24,19;29,-12;38,21;34,-15;14,-17;18,-4;7,-16;17,-18;54,18;41,-45;21,13;5,13;-6,29;16,40;8,8;43,8;43,-10;21,7;19,15;-13,53"]],["สงขลา",6.812,100.568,["6689,100228;0,-16;10,-13;46,11;54,-16;48,16;38,3;22,-23;16,-56;9,-14;62,-47;51,-8;18,-19;29,-15;44,41;44,83;2,27;17,51;9,51;24,14;18,44;26,7;34,30;-44,6;-21,42;-11,-25;-11,-10;-12,4;-12,15;-28,13;-11,13;-3,29;-20,29;-1,25;9,36;35,33;44,-4;-241,180;-16,19;-15,43;10,23;-81,98;-24,50;1,70;-12,-1;-48,-26;-65,-2;-23,13;-56,11;-16,38;-42,5;-12,-3;-107,-74;-12,-54;-22,-44;-39,-12;-64,2;-22,-10;-18,-34;-1,-53;17,5;40,-18;59,-5;19,-10;13,-23;3,-31;6,-8;37,-4;0,-17;-46,-65;-2,-17;37,-114;31,-50;2,-57;7,-23;19,-38;17,-20;138,-55;4,-31;-11,-15","7939,100342;-462,98;-143,61;-105,66;-34,7;2,-26;45,-48;17,-28;-1,-28;10,-18;26,13;76,-17;9,-14;149,-2;38,-16;13,-31;-5,-33;-56,-36;13,-17;26,-4;20,7;21,34;18,13;39,4;53,-6;50,-14;30,-18;7,-19;-3,-20;-11,-39;-9,-10;6,-17;19,-22;5,-32;72,25;52,124;13,63"]],["สตูล",6.858,99.963,["6699,100199;9,-11;-5,-15;-8,-6;-74,-11;-55,11;-26,-21;-60,-2;-38,-17;38,-19;5,-18;48,14;7,-10;-3,-13;-30,-18;60,-62;31,-10;4,-7;-8,-20;12,-1;17,11;38,-13;4,-24;28,-9;32,-37;38,-23;13,-16;-6,-27;38,-15;14,-13;32,-86;23,-25;58,4;7,24;19,-7;13,-26;39,5;14,-7;33,16;22,22;44,31;4,-2;0,37;12,41;-25,0;-23,13;-22,32;-3,14;16,16;48,20;5,9;-69,61;-12,23;6,34;-7,10;-23,13;-39,4;-62,47;-9,14;-16,56;-22,23;-38,-3;-48,-16;-54,16;-46,-11","6575,99248;-9,12;-5,-2;-24,-41;-4,-22;6,-21;15,-16;-4,18;21,20;4,18;0,-8;0,42","6517,99672;-16,-2;-9,-11;18,-12;42,-13;31,-34;14,3;26,21;34,0;14,18;47,9;6,6;-51,24;-49,-1;-66,24;-25,-4;-8,-24;-8,-4"]],["ตรัง",7.57,99.647,["7130,99746;7,-5;-21,-48;7,-15;12,-6;36,0;-34,-58;14,-3;5,-27;41,-26;47,-18;22,5;12,22;29,18;69,19;0,-7;-54,-28;-20,-19;9,-25;16,-4;43,4;14,-4;1,-13;-34,-17;-65,-3;-6,-17;10,-26;17,-24;5,-29;9,-14;63,-41;16,9;69,-2;34,-14;4,-34;21,13;93,-16;-5,-25;18,-21;9,15;12,-5;39,55;48,28;9,0;43,-25;23,-3;27,-18;62,48;14,4;23,-8;-14,32;-39,31;-1,63;-17,47;7,28;27,8;15,17;17,7;17,23;28,18;9,116;-14,20;-76,-16;-39,4;-102,48;-59,12;-34,26;-17,-5;-12,-19;-42,0;-44,28;-38,2;-30,27;-101,29;-17,18;-30,8;-40,32;-30,5;-19,-8;-71,26;-114,81;-7,-28;13,-29;69,-61;-5,-9;-48,-20;-16,-16;3,-14;22,-32;23,-13;25,0;-12,-41;0,-37","7266,99405;-9,14;-6,27;-12,8;-4,-37;-41,-34;8,-5;50,0;24,8;-10,19"]],["พัทลุง",7.473,100.062,["7772,100201;-53,-56;-19,-2;-84,12;-102,30;-35,40;-117,54;-19,24;-10,67;-23,9;-34,-30;-26,-7;-18,-44;-24,-14;-9,-51;-17,-51;-2,-27;-44,-83;-44,-41;85,-66;71,-26;19,8;30,-5;40,-32;30,-8;17,-18;101,-29;30,-27;38,-2;50,-30;36,2;12,19;22,4;29,-25;59,-12;90,-40;6,7;9,45;19,19;19,144;-18,43;-15,11;-22,5;-25,27;-27,117;-19,22;-6,17"]],["ปัตตานี",6.739,101.381,["6858,101068;4,123;18,41;22,12;-6,34;-11,14;-9,25;0,34;42,-23;27,-65;10,29;-6,29;-44,64;-27,103;-36,69;-10,9;-258,157;3,-45;19,-12;22,-5;11,-20;-5,-13;4,-13;-7,-25;-11,-9;-8,1;-18,24;-8,2;-21,-6;-9,-23;-3,-16;7,-13;41,-27;5,-9;-26,-52;2,-37;-22,-87;11,-13;34,-20;27,3;54,-10;-9,-13;-42,-23;-23,-28;-7,-27;7,-54;25,-32;27,-58;56,-11;23,-13;15,-1;50,3;48,26;12,1"]],["ยะลา",6.143,101.218,["6237,100833;23,-11;39,2;1,53;18,34;22,10;41,-4;53,8;19,20;24,84;107,74;54,-2;-38,58;-4,59;6,16;23,28;42,23;9,13;-54,10;-27,-3;-43,28;-3,9;13,32;10,51;-2,37;26,52;-51,44;1,21;9,23;-15,12;-9,-3;-88,-75;-7,-51;-20,-48;-151,-30;-40,-3;-25,-22;-44,18;-24,35;-47,16;-18,28;-15,8;-77,-2;-25,12;-41,-2;-16,5;-42,-107;-41,-74;-7,-39;-16,-31;-88,-24;-32,-28;-28,-47;-9,-28;8,-17;50,-26;22,-19;15,-23;5,-38;62,-34;106,50;11,17;11,39;18,8;148,15;20,-7;29,-34;23,0;16,14;15,22;24,2;33,-9;5,-13;-10,-46;5,-17;27,-32;-4,-19;-28,-26;-5,-19;12,-55;-11,-22"]],["นราธิวาส",6.178,101.727,["6258,102073;-53,-6;-78,4;-32,-11;-83,-101;-30,-24;-42,-15;-81,-7;-35,-44;-26,-14;-18,-30;-40,-25;-2,-16;12,-21;32,-23;4,-13;-25,-40;5,-21;17,-16;45,-19;28,3;10,-29;40,-26;5,-21;-18,-58;16,-5;41,2;25,-12;77,2;15,-8;18,-28;36,-8;15,-12;20,-31;41,-18;28,22;40,3;151,30;20,48;7,51;15,16;76,61;21,-11;29,4;23,-25;14,9;7,25;-4,13;5,13;-11,20;-22,5;-19,12;-3,45;-73,49;-36,36;-63,101;-106,111;-38,53"]]],"nb":[["อินโดนีเซีย",4.4,96.9,["3500,97032;106,-110;76,-38;61,-106;4,-218;32,-80;342,-282;15,-73;69,-60;21,-55;306,-284;96,-109;10,-52;36,8;23,-46;130,-101;211,-77;85,-69;27,19;42,-8;39,-42;51,-17;11,-33;119,55;134,-57;27,16;1,67;81,152;-52,79;28,65;-54,186;-65,126;-98,42;-100,125;-89,307;-7,67;18,37;-28,102;17,117;55,143;-18,66;11,79;-35,101;-92,153;106,270;-10,29;-169,138;-183,245;-101,54;-155,44;-88,-10;-7,51;16,13;-22,29;1,48;-109,138;-213,-10;-42,-80;-62,-7;69,84;-97,43;-1,100;-33,71;-41,31;-4,50;-57,37;-29,82;-111,34;-79,86;-54,161;-171,290","3875,108396;-191,-78;-36,-134;48,-90;52,31;9,40;35,22;-7,37;-53,56;60,-18;21,-17;43,-183;156,-77;233,240;-34,25;-80,7;-140,139;-55,8;-47,-42;-14,34","4772,108005;-81,-12;0,-56;81,68","5628,95177;-20,14;-13,-35;27,-47;42,33;-36,35","5711,95115;-20,18;-22,-11;15,-27;-28,-34;76,0;13,-46;12,43;-46,57","5896,95342;-54,41;-35,0;21,-28;-49,-17;28,-65;96,-59;2,34;-48,36;39,58"]],["มาเลเซีย",4.9,101.6,["6258,102073;-61,91;6,23;15,-20;16,11;-1,22;-56,138;-305,183;-75,105;-72,43;-239,359;-265,194;-414,226;-257,21;-62,-18;-182,45;-89,-48;-34,7;-67,-60;-166,39;14,-22;-29,-17;-133,-17;-44,-39;-133,48;-91,75;-29,-14;-5,29;0,-2381;122,-55;67,-107;67,-48;31,-74;64,33;-12,-60;44,-76;101,-3;35,165;21,-9;-19,-84;79,-12;65,-88;-10,-45;97,-18;67,-50;241,81;12,-49;39,-3;59,72;-4,-62;77,-10;15,39;35,-16;6,-41;55,1;21,-27;-3,-56;35,17;16,-69;161,-77;43,44;84,24;37,-14;42,14;101,-53;108,5;85,-34;85,-7;10,42;15,-21;117,11;202,-27;208,-101;70,-73;90,-38;61,-10;124,40;129,0;1,107;-138,55;-36,58;-9,80;-68,164;48,99;-37,4;-41,72;-178,27;-1,77;37,64;-32,49;5,59;-57,7;-54,-36;-49,41;-148,-15;-40,-64;-106,-50;-62,34;-20,61;-80,62;52,90;105,37;124,309;-55,76;-90,32;20,61;-46,73;119,113;123,22;113,125;163,13","5451,100310;-33,33;-155,-54;6,-105;189,-5;-14,32;24,63;-17,36","6242,99786;52,51;-103,-11;-19,-20;52,-39;18,19","6364,99901;-32,15;-41,-50;33,-41;-63,-96;92,-10;10,-60;73,-14;-16,126;50,71;-80,71;-26,-12"]],["จีน",22.7,101.5,["23500,109500;-1842,0;6,-35;-18,35;-166,0;-14,-28;33,0;-44,-34;-1,-94;26,-23;-37,-22;-11,-60;54,0;-69,-24;22,-66;-35,7;-2,-17;35,-89;43,10;30,83;93,-7;0,-90;41,21;-35,-75;6,-64;56,-31;14,-42;55,10;27,59;-7,-63;41,15;-20,-21;34,6;0,-81;-14,41;-56,23;-29,-27;42,-11;-32,-26;-40,54;-42,-13;0,40;-18,-11;15,-63;-25,-48;-13,6;47,-34;0,41;42,0;-21,-13;17,-26;58,12;-41,-42;28,-34;7,34;11,-37;64,31;-20,-21;27,-14;-48,-6;14,-21;-42,14;-6,-35;48,14;-7,-27;32,-10;77,65;28,-42;-23,-34;57,13;0,-20;-47,-27;6,-21;-21,14;-13,-34;-21,6;7,-28;82,15;-27,-20;-52,-9;-78,56;-48,-14;0,-28;-21,42;-20,-27;-7,27;-21,0;48,28;-48,-14;28,34;-20,12;-36,-18;1,-35;-14,21;-34,-14;-14,-38;26,8;-5,16;20,-14;-27,-28;-34,8;13,-81;25,17;-17,25;40,12;7,-28;41,55;-7,-61;35,14;-26,-38;24,-48;29,3;-44,-30;-52,17;0,-22;-41,-13;-7,21;-37,-30;-44,-73;88,42;37,-26;18,11;-1,-32;-40,4;-27,-34;-14,-110;-25,5;11,-80;-28,49;-13,-29;-21,11;0,59;-16,-64;-38,-46;54,20;162,-179;10,-67;-40,-73;-9,-139;-27,-32;14,-40;35,-4;21,-31;-53,-78;119,-75;-3,-101;81,-106;15,-63;34,-16;47,34;35,-12;-10,-89;51,-55;7,-83;33,-53;-46,-54;7,-22;124,19;98,-32;32,23;86,-29;36,-92;93,-15;157,50;15,31;-41,38;10,34;165,67;28,44;25,-1;1,-60;70,-63;-15,-57;42,-28;30,-94;-36,-30;-34,-203;21,-28;71,-25;28,-70;0,-133;-43,-38;-4,-85;-23,-22;139,-164;16,-138;96,-24;39,-54;78,-48;19,-66;74,-66;-46,-58;-66,-35;13,-45;-35,-95;-78,-126;10,-65;-44,-9;-34,-63;-162,26;-106,-123;5,-91;-16,-22;29,-34;-91,-105;-59,-109;56,-103;82,4;-32,-154;-73,-63;-192,-39;-20,-25;96,-124;196,-189;-31,-57;-67,-43;-60,4;-60,-47;37,-56;71,-44;49,-2;50,-92;-119,-65;-62,-103;-69,0;-52,-98;-56,-15;47,-126;123,-71;116,-245;-20,-51;49,-20;24,-48;-24,-42;-64,-31;-11,-39;-41,28;-134,-131;-84,-35;15,-53;-28,-58;31,-21;18,-91;-17,-103;-51,-24;27,-50;90,-63;-17,-66;-33,-34;-81,-11;-88,-43;0,-50;-32,-35;-69,46;-86,-7;-122,52;-37,67;-115,77;-98,-22;-28,26;-41,1;-23,48;-38,-10;-17,-58;-56,12;-194,-33;-63,97;-34,11;-28,-63;-45,7;-17,-49;55,-63;-13,-73;48,2;19,-66;-21,-137;-46,-88;17,-49;53,-35;69,-2;57,26;31,-62;132,16;33,-33;44,20;83,-46;65,-9;2,-50;-51,-76;-53,-158;-142,-131;-47,-82;-14,-165;64,-58;11,-57;-102,-155;101,-97;70,5;56,48;29,-61;2,-85;35,-47;108,-32;134,48;56,-32;27,8;9,-94;-37,-27;49,-82;-28,-55;46,-50;22,-95;17,-100;-28,-109;36,-164;22,-22;15,31;16,-16;156,85;52,-1;102,115;114,-3;136,-47;30,51;82,55;74,-1;-22,102;40,20;63,-45;45,3;11,-90;62,-69;-73,-117;39,-23;14,-139;50,-29;19,-167;119,52;25,-14;2,-44;43,37;39,0;60,-26;7,-54;26,-17","18207,109500;-3,-35;25,35;30,0;-14,-7;44,-53;17,-222;-18,-55;73,-27;8,-145;118,-195;18,-101;50,-21;165,20;129,-70;95,32;158,-41;54,48;-6,20;60,-19;18,-42;58,10;42,45;50,10;11,76;117,161;-14,21;22,-4;83,67;53,149;75,54;-14,96;46,-32;30,32;7,-34;-69,-110;80,4;64,82;29,6;24,49;-30,17;-31,92;12,31;-39,21;18,35","21021,109101;21,-10;23,32;-33,5;-11,-27"]],["เวียดนาม",15.6,107.9,["14705,107520;99,-29;83,67;70,-96;68,-16;33,143;39,-9;39,36;61,11;3,27;69,10;74,-77;68,-14;9,-79;61,-7;28,-44;-13,-74;93,-53;56,-77;72,-13;56,-77;86,37;-3,50;63,140;91,69;59,-9;-5,-137;66,-60;47,-97;90,-34;40,-151;39,-11;72,-70;-3,-20;89,8;26,-17;1,-24;-109,-81;22,-71;66,-30;77,-1;27,-68;45,-31;330,-16;-25,-28;32,-86;72,-16;109,-89;50,5;58,-26;4,-25;-44,-38;12,-37;137,-166;228,-199;51,-97;147,-79;34,-39;110,1;163,-130;54,-9;21,-57;-51,-44;45,-71;57,-2;-4,-57;58,-70;59,-3;88,-83;127,34;34,55;83,-56;38,-193;42,-47;18,-163;100,-154;72,-58;15,-85;65,-58;56,-95;-3,-49;46,-13;36,-50;47,-111;-5,-64;69,-80;6,-45;91,105;22,85;58,23;13,29;75,-18;41,-55;81,-16;-29,88;35,47;19,93;-51,66;30,85;-82,126;4,108;118,62;66,129;57,12;19,-61;41,25;75,93;12,75;72,-5;9,20;59,-59;40,3;46,-89;-24,-128;16,-34;67,0;21,32;40,-8;73,-105;-3,-144;29,-72;95,85;-23,51;24,47;110,72;56,-123;62,-39;7,-64;121,-110;0,-58;38,-27;31,-102;-2,-35;-51,-46;-62,-226;-103,-30;-21,-48;-50,7;-15,-38;76,-98;19,-89;64,-49;-27,-92;79,-233;173,-100;28,-63;73,-26;24,-37;61,-1;28,-87;50,74;83,9;62,34;-25,-68;150,124;162,-26;-33,-101;117,-21;15,-19;-155,-55;-23,-101;171,-26;72,-34;57,-113;37,-12;26,17;41,-61;55,-33;128,-182;60,-53;93,-35;28,46;-15,53;84,35;121,124;54,-21;23,51;72,36;-20,73;-49,20;20,51;-116,245;-123,71;-47,126;56,15;52,98;69,0;62,103;119,65;-50,92;-49,2;-71,44;-37,56;60,47;60,-4;67,43;31,57;-196,189;-96,124;20,25;192,39;73,63;32,154;-82,-4;-56,103;59,109;91,105;-29,34;16,22;-5,91;106,123;162,-26;34,63;44,9;-10,65;78,126;35,95;-13,45;76,45;36,66;-62,32;-31,82;-78,48;-39,54;-96,24;-16,138;-139,164;23,22;4,85;43,38;0,133;-28,70;-71,25;-21,28;34,203;36,30;-30,94;-42,28;15,57;-70,63;-1,60;-25,1;-28,-44;-165,-67;-10,-34;41,-38;-15,-31;-157,-50;-93,15;-36,92;-86,29;-32,-23;-98,32;-124,-19;-7,22;46,54;-33,53;-7,83;-51,55;10,89;-35,12;-47,-34;-34,16;-15,63;-81,106;3,101;-119,75;53,78;-21,31;-35,4;-14,40;27,32;-3,80;50,165;-17,54;-153,159;-43,-61;84,-20;7,-28;-20,-14;16,-5;-42,-27;39,-9;-34,-6;27,-54;-13,-15;-13,37;-36,-3;-7,-24;-40,-13;0,-80;-33,-6;5,-28;-41,7;-6,-34;-42,-17;11,-37;44,-32;-50,5;30,-112;-41,28;-15,-76;-34,-6;-48,-7;-6,34;-103,-34;-54,20;-36,-163;-13,20;-41,-34;-7,-48;28,-83;82,83;-35,-65;28,-4;-25,-17;25,-10;-34,-7;34,-20;-34,13;20,-41;-48,28;-21,-25;41,-147;-82,89;-2,-41;30,-28;-28,14;-27,-20;55,-35;-6,-27;25,-34;19,49;49,-23;5,-67;-24,-13;14,-76;-14,41;0,-27;-47,20;-20,79;-56,-11;21,-26;-21,-18;-34,44;-45,5;4,-31;-62,61;-68,27;35,-39;-22,-50;7,-54;-38,40;-32,-65;35,-51;-68,38;-54,-106;6,61;-69,0;-41,-61;11,75;-66,-10;-6,-24;-101,33;-11,-11;45,-45;-1,-39;-17,51;-59,21;-20,-189;-15,7;-136,-129;-48,-62;35,6;-56,-27;-27,-69;68,0;-68,-23;34,-59;-74,-69;-131,-27;13,-14;-34,-48;7,62;-13,-6;-46,-28;0,-28;-133,-48;22,-1;-7,-27;-15,1;21,13;-35,14;-151,-6;-20,-42;-123,38;-44,-37;-4,-29;-124,-6;-43,-93;-79,-31;-76,22;-55,82;-21,-14;21,-28;-28,14;-3,31;-38,32;-123,-1;9,19;87,-6;-12,19;-153,43;-83,53;-38,36;-2,34;-69,28;-126,133;-17,-17;7,73;-62,105;-71,75;-18,8;-15,-48;0,34;-41,7;41,13;24,75;-51,-7;-123,97;-68,-89;-171,62;5,-49;49,-74;7,-90;-41,144;-12,-46;-20,-3;-16,29;20,-14;10,22;-30,87;-213,131;-134,129;-248,348;-69,9;-100,83;-51,-62;7,48;33,26;-321,419;66,-161;-5,-31;-65,121;4,30;-28,41;-14,-27;7,55;-31,-14;-24,14;23,34;-140,144;7,-44;-74,15;-35,84;34,42;41,-8;-34,82;27,31;-109,51;25,-42;-26,2;-19,150;-69,-62;-29,1;-47,55;18,30;-53,5;-33,-35;19,52;-12,9;112,-12;4,-22;35,20;-27,72;20,14;-20,17;-35,-34;7,-48;-111,13;-98,109;-17,8;-12,-21;12,35;-134,45;-218,164;-11,64;-35,-15;4,-39;-31,0;-17,24;51,44;-45,7;-58,69;-62,0;21,48;28,-32;34,25;21,-14;0,27;-55,12;-38,44;-50,4;-36,65;-27,-49;-21,21;7,-14;-55,-12;-2,-36;-32,36;27,12;-167,33;-141,63;-2,-20;-122,100;-126,2;-25,-27;15,13;-114,52;-98,10;-76,55;-70,0;-88,48;35,-41;-11,-25;-53,52;-183,41;-45,41;-117,-3;-3,-34;135,-19;-85,-30;-29,38;-55,-34;-99,23;-54,56;-39,-10;117,-75;-16,-9;-122,77;14,27;-43,-10;-15,36;-58,-33;24,-34;30,27;24,-55;-92,-13;-40,75;-22,-20;-33,7;0,-35;-62,35;67,10;-14,14;-156,-11;-220,158;-61,-7;-7,-27;34,7;-54,-69;-134,52;-35,51;-17,-21;-68,0;47,-46;35,19;34,-21;-13,-27;-35,0;21,-34;52,48;85,-31;-151,-154;-96,0;-7,14;48,13;-5,17;-64,-12;-44,61;-47,1;-35,47;-45,-49;108,-112;-4,-28;-21,13;6,-20;-41,27;4,19;-98,46;-42,-37;14,-28;-28,34;-48,14;-7,-41;0,20;-56,23;-28,-17;-59,11;-84,66;-57,-21;-39,28;8,-69;137,-6;102,-33;11,-9;-17,-14;-135,45;-55,-26;-26,-45;-66,-5;-6,31;44,42;-83,-1;-49,39;-166,-107;14,-69;54,-24;-5,-23;-90,20;0,-28;-69,16;-130,-22;-34,-54;21,-114;-43,-63;-106,-46;11,-73;-40,-125;-100,-59;-30,-103;-69,-24;-41,-45;39,-41;-34,-153;-50,-40;-169,-68;22,-79;-29,-95;-122,-243;-68,-70;-48,-177;-76,-62;27,-82;29,27;43,-41;4,-116;27,0;-34,-28;27,-6;-20,-35;45,42;81,-1;31,-21;-7,15;25,-2;43,-40;-44,27;-38,-9;-13,23;-41,-14;-19,16;5,-29;76,-7;-58,-7;-45,27;-55,-47;134,-21;51,-61;-22,-53;50,-43;-6,-38;-16,-11;-54,35;-82,-39;-18,-44;18,-33;-27,13;-56,-75;49,-14;-35,2;-16,33;37,41;-41,14;0,20;35,24;0,27;-75,47;-108,3;32,-369;-160,376;-47,-7;-56,-54;-5,-33;35,-7;-52,-28;-20,15;-38,-35;7,-58;78,-122;162,-109;41,-68;-47,57;-59,19;-120,94;-139,234;-54,-27;41,-6;-58,-25;-3,-51;82,-83;69,-109;255,-250;5,-32;-39,45;-75,35;-258,283;-111,62;-12,37;-90,1;-64,-32;-38,-59;1,-100;83,-135;324,-317;53,-114;-260,254;-207,124;-71,14;-52,-42;-19,26;-30,-2;-240,-654;-128,-131;-189,-93;-52,-56;-19,-75;-107,-83;-68,-245;37,-133;57,112;39,-2;-14,79;34,51;-19,-56;13,-54;16,0;18,76;62,-7;-38,-105;47,-42;119,37;801,45;113,36;3,77;79,85;3,32;-79,26;96,-6;139,-104;5,-102;130,-129;-5,-65;-78,-56;0,-38;117,-24;35,-37;-14,-15;89,-38;19,26;29,0;-41,-55;2,-16;40,-3;8,43;100,73;-13,207;16,80;100,77;83,136;170,-56;63,67;-33,20;-30,155;-45,65;124,92;-22,64;75,279;-188,126;10,30;58,22;-76,87;-53,159;158,-55;44,9;7,57;78,-28;33,-46;-31,-27;121,-98;42,-89;49,-13;22,-43;153,28;104,-19;40,-63;38,15;37,53;-19,76;127,81;-45,209;-48,50;13,80;-28,72;100,-28;102,41;106,-45;5,48;-23,32;21,31;-2,197;95,70;15,181;196,200;29,59;23,108;-76,73;1,23;90,98;129,43;133,8;194,-29;71,-49;81,-21;37,15;33,-21;348,147;129,-3;194,-90;90,-71;201,-12;18,-76;118,-35;119,39;103,-7;80,35;2,56;25,22;92,40;137,27;27,-12","9621,106211;-35,81;-25,-1;-26,-47;25,5;50,-52;-45,30;7,-30;189,-104;-140,118","10269,106724;-25,35;-17,-35;69,-212;-27,212","10465,107172;-39,39;7,-21;-110,-103;68,-8;26,71;48,22","10439,106936;-34,41;-34,-89;134,0;16,40;-14,20;-68,-12","10532,106909;-7,-19;38,-36;45,17;23,-17;3,34;-36,41;-55,-7;33,-27;-44,14","12221,109328;-20,21;-14,-42;41,-62;-7,83","8740,106663;-3,-24;-38,17;-4,-54;-39,1;-1,-25;27,-18;24,11;61,87;-27,5","9891,106498;-53,46;0,-23;101,-99;-48,76","10371,104082;-123,3;-152,-52;-88,18;22,-40;204,-54;87,-100;50,-11;-5,88;85,71;-80,77","10460,106874;7,-54;-35,40;-27,-20;59,-69;103,-19;34,34;65,-34;-52,96;-55,-8;-44,32;-20,-32;-35,34","20800,107080;14,-14;-38,-6;11,-28;-55,41;7,-13;-35,-14;22,0;0,-28;6,21;14,-7;7,-34;-21,7;13,-20;92,-72;40,44;-35,48;15,31;-26,7;-31,65;0,-28","20880,106840;-58,42;-32,-8;7,-26;80,-28;-35,0;17,-49;72,14;-16,40;-35,15","20910,107525;-96,-61;69,7;27,54","21020,107745;-34,48;6,-20;-35,-2;-19,-33;45,21;37,-14","21020,107533;15,25;-111,-46;-27,-117;68,97;55,13;-7,15;28,13;-21,0","21116,107621;-133,-41;3,-21;130,62","21212,107581;5,25;-24,-16;-33,-66;-64,-53;-48,-82;12,-16;137,45;8,32;71,5;-45,68;-32,10;13,48","21360,107813;-52,-102;52,102","21390,107869;14,129;-36,-54;-19,-103;25,32;2,-46;14,42","10552,108943;-49,18;12,-31;37,13","12602,109393;-44,7;56,-88;14,57;-26,24","20826,107370;-27,14;12,-34;32,-9;-17,29","20888,107382;-21,8;-9,-22;25,-35;5,49","21025,107826;8,30;-45,-38;37,8"]],["กัมพูชา",12.6,104.9,["14705,107520;-27,12;-137,-27;-92,-40;-25,-22;-2,-56;-80,-35;-103,7;-119,-39;-118,35;-18,76;-201,12;-90,71;-194,90;-129,3;-348,-147;-33,21;-37,-15;-81,21;-71,49;-194,29;-133,-8;-106,-35;-113,-106;-1,-23;76,-73;-23,-108;-29,-59;-196,-200;-15,-181;-95,-70;2,-197;-21,-31;23,-32;-5,-48;-106,45;-102,-41;-100,28;28,-72;-13,-80;48,-50;45,-209;-127,-81;19,-76;-37,-53;-38,-15;-40,63;-104,19;-153,-28;-22,43;-49,13;-42,89;-121,98;31,27;-33,46;-78,28;-7,-57;-44,-9;-158,55;53,-159;76,-87;-58,-22;-10,-30;188,-126;-75,-279;22,-64;-124,-92;45,-65;30,-155;33,-20;-63,-67;-138,55;-55,-24;-60,-111;-100,-77;-16,-80;13,-207;-112,-97;72,-107;-7,-65;59,-12;30,-36;-20,-43;5,-118;33,-143;72,-73;39,-7;-95,-3;-60,-42;-9,-54;28,-65;-54,45;-8,-123;55,-18;-1,-36;62,-68;110,65;14,122;60,-11;44,44;50,0;135,-62;34,15;27,-71;43,-20;29,-51;3,-30;-27,-7;13,-27;-62,-21;-1,22;-205,-68;-12,-50;61,-75;-55,-54;-14,-42;17,-54;18,13;35,-44;215,22;69,-29;3,-31;53,21;42,55;-13,19;15,-1;40,-12;-2,-40;91,-36;-14,21;27,45;-34,44;83,-34;-41,-27;36,-49;87,-6;14,-21;-62,-7;-14,-55;28,-20;13,20;-20,28;34,-21;52,12;-11,49;48,-54;-35,-20;65,17;18,36;-13,45;20,18;-12,-29;19,-33;-21,-41;116,-89;-116,76;-144,-14;76,-41;23,15;97,-15;100,-71;312,-151;183,28;75,42;174,-173;51,-103;59,-8;68,29;140,-42;68,25;141,-108;138,-54;221,2;45,-17;24,19;2,181;38,85;44,-57;21,1;92,157;174,74;85,97;180,64;112,184;40,245;32,60;-13,27;47,83;-15,63;39,41;-13,34;-44,4;-18,149;-28,61;25,35;2,54;-22,27;35,109;-14,31;38,36;-26,24;23,46;-44,206;17,40;-14,50;59,67;-9,58;24,25;-27,20;33,59;-59,202;-80,2;-87,71;17,54;99,54;16,29;-76,13;-160,141;-2,84;56,111;-61,84;10,26;-26,101;-77,43;-87,113;-6,169;64,13;73,67;121,-73;51,-64;140,-38;-18,64;25,26;-3,109;30,31;90,26;-45,76;21,113;33,26;25,-9;0,49;40,-13;26,40;-78,32;-83,163;-116,100;23,89;-16,38;115,93;-34,52;27,52;68,50;2,39;47,14;54,53;-56,128;89,37;73,68","10515,103784;-31,22;-30,-11;27,-52;33,17;1,24","10731,103297;-24,21;-34,-41;89,-79;16,47;-47,52","11358,103037;-85,6;-18,-35;150,-27;21,8;-9,35;-59,13","11502,103030;-34,21;-42,-21;88,-34;15,13;-27,21","10584,103334;-32,-21;61,-24;4,31;-38,-7;5,21"]],["ลาว",19.2,102.6,["22398,102119;-93,35;-60,53;-128,182;-55,33;-41,61;-26,-17;-37,12;-57,113;-72,34;-171,26;23,101;155,55;-15,19;-117,21;33,101;-162,26;-150,-124;25,68;-62,-34;-83,-9;-50,-74;-28,87;-51,-5;-34,43;-66,21;-35,68;-186,115;-66,218;27,92;-64,49;-19,89;-76,98;15,38;50,-7;21,48;103,30;62,226;51,46;2,35;-31,102;-38,27;0,58;-121,110;-7,64;-62,39;-56,123;-110,-72;-24,-47;23,-51;-95,-85;-29,72;3,144;-73,105;-40,8;-21,-32;-67,0;-16,34;24,128;-46,89;-40,-3;-59,59;-9,-20;-72,5;-12,-75;-75,-93;-41,-25;-19,61;-57,-12;-66,-129;-118,-62;-4,-108;82,-126;-30,-85;51,-66;-19,-93;-35,-47;29,-88;-81,16;-41,55;-75,18;-13,-29;-58,-23;-22,-85;-91,-105;-6,45;-69,80;5,64;-47,111;-36,50;-46,13;3,49;-56,95;-65,58;-15,85;-72,58;-100,154;-18,163;-42,47;-38,193;-83,56;-34,-55;-127,-34;-88,83;-59,3;-58,70;4,57;-57,2;-45,71;51,44;-21,57;-54,9;-163,130;-110,-1;-34,39;-147,79;-51,97;-228,199;-137,166;-12,37;44,38;-4,25;-58,26;-50,-5;-109,89;-72,16;-32,86;25,28;-330,16;-45,31;-27,68;-77,1;-66,30;-22,71;109,81;-1,24;-26,17;-89,-8;3,20;-72,70;-39,11;-40,151;-90,34;-47,97;-66,60;5,137;-59,9;-91,-69;-63,-140;3,-50;-86,-37;-56,77;-72,13;-56,77;-93,53;13,74;-28,44;-61,7;-9,79;-68,14;-74,77;-69,-10;-3,-27;-61,-11;-39,-36;-39,9;-33,-143;-68,16;-70,96;-83,-67;-99,29;-73,-68;-89,-37;56,-128;-54,-53;-47,-14;-2,-39;-88,-80;-7,-22;34,-52;-111,-81;12,-61;-29,-49;16,-43;106,-86;83,-163;78,-32;-26,-40;-40,13;0,-49;-25,9;-43,-51;-11,-88;45,-76;-90,-26;-30,-31;-15,-204;-129,43;-51,64;-121,73;-73,-67;-64,-13;6,-169;87,-113;77,-43;26,-101;-10,-26;61,-84;-47,-83;-13,-86;78,-107;109,-69;55,-4;82,232;136,92;222,-19;51,35;41,-6;24,33;32,-17;57,59;14,-39;61,-33;29,-69;39,-8;55,19;84,101;52,-6;0,-59;28,-22;86,127;196,47;47,-10;67,-72;16,-121;35,-36;119,-51;36,1;55,60;41,-185;70,-179;156,-43;76,-107;101,-53;57,-90;61,-17;133,31;298,-39;169,70;201,6;154,-113;139,-251;153,-99;55,-83;135,-59;86,-89;204,-103;32,-44;-3,-46;-45,-55;55,-73;15,-105;62,-147;26,-152;-15,-90;-70,-73;-68,61;-38,-127;-83,-29;-41,-68;-90,2;-45,-35;21,-83;-40,-102;-107,-180;-55,10;31,-88;74,17;40,-12;39,-188;100,-155;58,-65;48,-20;14,-93;-177,-175;37,-114;-162,-61;-17,-93;-41,-36;14,-22;-39,-7;-19,-37;-18,22;-72,-88;31,-15;-22,-65;-13,16;-31,-20;-93,-137;-130,-115;86,-150;26,-96;126,68;185,47;168,164;71,-23;71,21;51,-35;77,27;41,-73;64,-52;82,48;47,77;43,6;58,74;72,-29;66,23;79,-4;146,101;107,-90;198,-25;50,-39;77,21;41,59;53,3;43,-47;-25,-83;46,-122;3,-123;-132,-127;60,-120;-1,-26;-45,-40;29,-93;221,-95;92,52;43,53;186,59;101,4;-18,-18;41,-68;199,-117;10,-37;-27,-67;-60,-31;-20,-42;-54,-14;25,-50;98,-3;260,73;140,102;66,90;-20,172;69,115;-3,-118;32,-16;62,11;24,28;35,-14;27,83;105,63;153,36;-15,67;18,59;205,306;33,2;-18,28;-132,-16;-39,64;-49,-28;-69,2;-67,51;64,258;-19,66;-48,-2;13,73;-54,49;16,63;45,-7;8,45;30,19;33,-23;37,-78;34,-7;177,32;56,-12;17,58;38,10;23,-48;41,-1;28,-26;98,22;115,-77;37,-67;122,-52;86,7;69,-46;32,35;0,50;88,43;81,11;46,58;4,42;-24,30;-89,58;-4,25;51,24;17,103;-18,91;-31,33"]],["เมียนมา",19.6,96.3,["23500,94500;0,4293;-26,17;-7,54;-60,26;-39,0;-43,-37;-2,44;-25,14;-119,-52;-19,167;-50,29;-14,139;-39,23;73,117;-62,69;-11,90;-45,-3;-63,45;-40,-20;22,-102;-74,1;-82,-55;-30,-51;-136,47;-114,3;-102,-115;-52,1;-156,-85;-16,16;-15,-31;-22,22;-36,164;28,109;-17,100;-22,95;-46,50;28,55;-49,82;37,27;-9,94;-27,-8;-56,32;-134,-48;-108,32;-35,47;-2,85;-29,61;-56,-48;-70,-5;-101,97;102,155;-11,57;-64,58;14,165;47,82;142,131;53,158;56,90;-7,36;-65,9;-83,46;-92,-17;-114,-154;-106,-188;12,-90;-153,-36;-105,-63;-27,-83;-35,14;-24,-28;-62,-11;-32,16;3,118;-69,-115;20,-172;-131,-154;-149,-62;-230,-50;55,-63;14,-50;58,-49;-28,-99;-83,-51;-27,-135;69,-231;-180,105;-42,-16;-52,-69;-40,-145;60,-118;-21,-105;-60,-56;-220,-16;-72,-102;58,-91;-44,-59;-25,-125;-62,-91;31,-44;-42,-251;53,-25;85,-188;-164,-17;-71,-159;-89,-7;-81,-75;-97,39;-35,-42;-58,49;-96,-2;-75,-83;-73,-25;-38,-45;-74,65;-229,37;-52,-14;-18,-128;-62,-108;-1,-83;52,-38;9,-38;-259,135;-27,42;68,46;-27,64;-33,5;-31,-25;-96,66;-84,10;-9,26;-84,34;-88,-68;-48,13;-3,-23;-90,74;-49,9;-186,224;-100,52;-32,54;-61,4;-175,186;-29,-11;0,26;-43,6;-36,118;-136,91;-43,16;12,-24;-19,-11;-40,28;-26,-43;-54,-18;-121,105;-50,2;-89,68;-176,31;-14,19;102,107;97,51;-34,3;-56,60;-123,-19;-148,-77;15,-127;-75,-61;-4,-72;-70,37;-265,-44;-357,20;-29,-26;37,-19;20,-40;-23,-72;-64,-26;-40,8;34,-102;-63,-50;-6,-56;-42,14;-73,-31;-55,39;-63,-8;-183,52;-84,54;-113,121;-230,130;-64,53;-46,69;2,37;-70,47;-115,181;-135,72;-80,83;-91,11;-64,52;-485,37;-30,-17;-29,-71;-133,-9;-62,72;-62,-12;-197,71;-14,43;-37,10;-90,126;-110,-16;-279,87;-58,-22;12,90;-115,-24;-50,56;-103,-13;-57,69;-90,-23;-86,-64;-26,-93;-117,-22;-299,-185;-90,-30;-111,-136;-52,-22;3,-63;-124,-18;-15,-82;-120,-125;-66,-19;-40,29;-83,13;-149,-43;-127,-51;-237,-153;211,-53;166,38;88,-34;105,1;73,-32;85,-4;17,39;-39,30;48,-7;-14,42;110,34;14,34;10,-45;21,-4;37,66;-14,25;19,39;57,8;27,-27;37,29;53,-15;3,-31;31,-18;24,66;113,35;81,-37;35,5;3,-29;55,17;11,60;68,-21;10,-36;110,18;40,16;-5,65;31,6;-14,69;29,-15;32,-94;71,43;25,-17;-89,-41;-25,-56;-40,-9;-12,-29;46,-64;38,-4;24,26;11,-28;26,47;47,30;2,26;14,-13;-14,-145;28,29;13,86;44,56;34,1;66,-8;-4,-48;30,-31;42,-4;72,80;34,-7;-1,-40;-43,-66;48,-58;49,29;24,109;33,30;81,-102;57,11;26,94;20,-70;26,-17;64,28;3,22;50,-5;50,25;-2,-45;19,-3;14,34;10,-61;31,33;82,-17;41,-44;34,24;73,-30;160,-6;62,-78;49,-10;-14,-10;72,-20;57,13;-34,-20;76,-34;35,7;109,-90;96,-48;6,14;13,-57;138,9;151,-20;62,-42;-45,-13;-55,19;-40,-18;-56,19;-137,-20;-64,17;-84,-28;-40,19;14,-36;-21,-7;45,-14;24,21;68,0;7,18;20,-66;28,14;41,-34;25,6;-5,21;112,1;22,-29;86,-20;100,46;58,2;163,-116;66,-14;72,20;-21,-34;139,-52;26,11;43,-39;53,18;11,39;-72,85;151,-78;-47,-19;46,-34;-60,5;-14,-52;156,-55;103,18;34,-39;14,34;27,-13;151,28;14,-54;117,-43;54,35;14,34;349,-82;86,14;69,-36;105,-115;45,-7;63,51;146,31;123,-28;83,14;56,37;26,66;21,-27;-48,-83;-9,-207;-39,-53;196,-40;-28,-19;46,-56;71,-25;106,10;-42,-31;68,10;21,-36;91,15;74,-41;25,17;-17,60;12,27;22,-103;-50,-27;55,-31;55,10;5,-21;57,-20;27,-62;21,6;86,-117;72,-13;-69,-27;21,-14;-14,-20;-78,89;-32,0;-72,-62;-188,62;-90,-32;1,-44;-35,21;8,-48;-49,41;-95,-38;-9,-22;-19,12;-79,-85;-83,-37;-57,-63;-40,-180;89,-146;172,-64;38,9;36,52;3,-29;-44,-87;-122,70;-74,-6;-137,101;-73,-51;-44,-166;65,-112;-51,60;-26,1;-87,-88;-4,-38;39,9;-49,-68;35,7;-99,-92;0,-42;78,-31;-96,7;-178,-67;-226,-249;0,-105;17,-23;98,-5;147,81;120,-19;43,17;-41,-35;-123,15;-81,-45;-35,-45;26,-13;110,34;-85,-49;-132,-11;-9,-39;40,-48;76,-11;113,23;32,-9;-55,-21;41,-10;75,40;20,88;28,-90;-73,-65;-104,2;-165,-39;-42,-58;27,-129;56,49;20,-13;-27,-30;109,-18;90,89;-22,-35;111,-26;56,37;17,59;50,33;-31,-25;-14,-74;-46,-38;-63,-7;-56,21;-41,-23;-38,-59;-105,-66;-3,-62;54,-23;-16,-14;29,-21;96,131;145,62;-141,-89;-77,-90;-9,-48;27,-5;118,101;85,24;93,-22;95,40;8,27;112,-26;52,26;-17,-35;24,-20;-183,1;-106,-71;0,-25;101,48;-69,-46;20,-63;-117,-21;996,0;23,40;33,-31;58,10;8,26;24,1;-28,48;290,-34;-36,55;202,-71;44,-44","9797,98057;-2,-39;31,-3;2,31;-31,11","10520,98229;-38,-36;34,-3;4,39","10978,98430;24,21;-36,-11;12,-10","11782,97465;18,-21;-18,21","12772,97837;35,16;-32,15;-3,-31","10049,98296;-1,-22;-40,14;-48,-44;-27,-65;-87,-46;36,-16;78,10;94,108;-5,61","10121,98186;72,-7;-25,62;-50,-40;-76,-15;79,0","10495,97911;-16,-8;-35,41;-42,-34;18,-21;75,22","10891,98494;-58,59;-46,-26;7,-29;26,30;3,-28;68,-6","10885,97890;39,22;-5,40;-62,-43;-12,-25;40,6","10837,98268;-102,28;-42,-45;15,-19;33,2;5,22;22,-22;63,6;51,-41;17,-20;-14,-7;40,-25;-43,-47;6,-23;89,64;2,31;-19,34;-90,26;-33,36","10974,98528;-28,-20;28,-31;113,48;-71,20;-62,-3;20,-14","11248,98275;1,23;-18,-3;-16,-48;54,-27;7,61;-28,-6","11800,98278;-69,45;-26,-23;-196,-16;-41,-23;34,-27;-36,-32;-12,18;-5,-43;25,-12;14,34;47,-11;18,25;36,-10;36,37;41,-6;134,44","11804,98535;-45,21;-230,-21;55,-76;-17,-27;38,0;-1,-16;87,-37;17,27;43,-26;22,33;16,-42;15,164","11701,98055;-69,35;73,-78;12,16;45,-21;103,7;-48,0;-41,38;-47,6;6,24;-34,-27","11906,97664;-68,8;30,-29;38,21","11858,98254;51,11;-27,24;-29,-15;5,-20","11934,98268;-9,-22;43,-10;3,25;-37,7","11967,98604;-33,54;-2,-85;-41,-95;43,-18;54,11;27,-31;97,-1;-105,81;-40,84","12187,98096;12,36;-60,5;26,-20;-3,-40;59,-43;69,39;-5,35;-26,16;-72,-28","12365,98065;-55,-54;-41,-11;37,-18;4,-36;35,25;13,-5;-20,-28;40,17;25,63;-36,-13;-9,37;69,34;-44,29;-23,-17;5,-23","12496,98514;-72,0;-18,-18;19,-22;68,15;20,11;-17,14","12568,98254;-42,36;-31,-29;22,-31;51,24","12587,97823;8,27;-58,0;50,-27","12584,98466;-126,-10;-132,-106;12,-48;113,34;148,-33;88,13;-48,90;-52,-8;-57,27;57,13;17,13;-20,15","13085,98296;-11,40;-45,-34;-116,0;246,-63;45,3;10,19;-129,35","13859,97932;-75,-14;75,14","15566,97664;-62,0;62,0","15932,94828;-55,14;-80,-38;15,-79;119,82;15,16;-14,5","16222,94662;-50,5;-97,-37;-70,-60;-25,-70;140,19;126,124;-24,19","16415,97589;-192,-18;-23,-24;10,-30;44,-6;47,-52;63,26;85,-33;41,18;21,51;-27,85;-69,-17"]]]};
})();
