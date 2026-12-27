// Сторінка: спершу мережа (до 2,5 с), далі збережена копія. Текстури й зразки: спершу збережена копія.
const SHELL='primirka-shell',TEX='primirka-tex-1',FILES=['./','app.js','cat.js','manifest.json','f/c.woff2','f/l.woff2','f/wordmark.png','f/icon.svg','f/i192.png'];
self.addEventListener('install',e=>e.waitUntil(caches.open(SHELL).then(c=>c.addAll(FILES)).then(()=>self.skipWaiting())));
self.addEventListener('activate',e=>e.waitUntil((async()=>{for(const k of await caches.keys())if(k.startsWith('primirka-')&&k!==SHELL&&k!==TEX)await caches.delete(k);await self.clients.claim()})()));
self.addEventListener('fetch',e=>{
 const u=new URL(e.request.url);if(e.request.method!=='GET'||u.origin!==location.origin)return;
 if(/\/(t|s)\/[^/]+$/.test(u.pathname)){e.respondWith(caches.open(TEX).then(async c=>{const h=await c.match(e.request);if(h)return h;const r=await fetch(e.request);if(r.ok)await c.put(e.request,r.clone());return r}));return}
 e.respondWith(caches.open(SHELL).then(async c=>{
  const net=fetch(e.request.url,{cache:'no-cache'}).then(async r=>{if(r.ok)await c.put(e.request,r.clone());return r}),old=await c.match(e.request,{ignoreSearch:true});
  if(!old)return net;
  e.waitUntil(net.catch(()=>{}));
  return Promise.race([net.catch(()=>old),new Promise(r=>setTimeout(()=>r(old),2500))])}))});
