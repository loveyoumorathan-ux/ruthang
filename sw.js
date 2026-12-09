/* รู้ทาง 304 · keeps the whole app on the phone so it works with no signal in the mountains */
const CACHE = "rt304-4.77.0-1e6f447ef8";
const ASSETS = [
  "./index.html",
  "./app.css?v=4.77.0",
  "./data.js?v=4.77.0",
  "./app.js?v=4.77.0",
  "./manifest.webmanifest",
  "./fonts/chakra-petch-latin-500-normal.woff2",
  "./fonts/chakra-petch-latin-600-normal.woff2",
  "./fonts/chakra-petch-latin-700-normal.woff2",
  "./fonts/chakra-petch-thai-500-normal.woff2",
  "./fonts/chakra-petch-thai-600-normal.woff2",
  "./fonts/chakra-petch-thai-700-normal.woff2",
  "./fonts/ibm-plex-sans-thai-latin-400-normal.woff2",
  "./fonts/ibm-plex-sans-thai-latin-500-normal.woff2",
  "./fonts/ibm-plex-sans-thai-latin-600-normal.woff2",
  "./fonts/ibm-plex-sans-thai-thai-400-normal.woff2",
  "./fonts/ibm-plex-sans-thai-thai-500-normal.woff2",
  "./fonts/ibm-plex-sans-thai-thai-600-normal.woff2",
  "./icons/apple-touch-icon.png",
  "./icons/favicon-64.png",
  "./icons/icon-192.png",
  "./icons/icon-512.png",
  "./icons/maskable-512.png"
];

self.addEventListener("install", event => {
  event.waitUntil(caches.open(CACHE).then(c => c.addAll(ASSETS)).then(() => self.skipWaiting()));
});

self.addEventListener("activate", event => {
  event.waitUntil(
    caches.keys()
      .then(keys => Promise.all(keys.filter(k => k.startsWith("rt304-") && k !== CACHE).map(k => caches.delete(k))))
      .then(() => self.clients.claim())
  );
});

self.addEventListener("fetch", event => {
  const req = event.request;
  if (req.method !== "GET") return;
  const url = new URL(req.url);
  if (url.origin !== self.location.origin) return; // news links and other sites go straight to the network
  if (req.mode === "navigate") {
    event.respondWith(caches.match("./index.html").then(r => r || fetch(req)));
    return;
  }
  event.respondWith(
    caches.match(req).then(hit => hit || fetch(req).then(res => {
      if (res.ok && res.type === "basic") { const copy = res.clone(); caches.open(CACHE).then(c => c.put(req, copy)); }
      return res;
    }))
  );
});
