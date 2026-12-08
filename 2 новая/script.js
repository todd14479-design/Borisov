(() => {
"use strict";
/* ===== Константы (учебная модель) ===== */
const R = 6051.8, MU = 324858.6, V_VENUS = 35.02, START = 15 * R;
const ATMO = 250, TARGET = 2.0, ANIM_MS = 5500, MAX_LOG = 8;

/* ===== Физика: гипербола + Рунге — Кутта 4 ===== */
const deriv = s => { const r2 = s[0]*s[0] + s[1]*s[1], k = -MU / (r2 * Math.sqrt(r2)); return [s[2], s[3], k*s[0], k*s[1]]; };
const add = (s, k, h) => s.map((v, i) => v + k[i] * h);
function rk4(s, dt) {
  const k1 = deriv(s), k2 = deriv(add(s, k1, dt/2)), k3 = deriv(add(s, k2, dt/2)), k4 = deriv(add(s, k3, dt));
  return s.map((v, i) => v + dt * (k1[i] + 2*k2[i] + 2*k3[i] + k4[i]) / 6);
}
// side: +1 — впереди Венеры, -1 — позади. Венера в гелиосистеме движется вдоль +y, аппарат подлетает вдоль +x.
function flyby(vInf, alt, side) {
  const rp = R + alt, e = 1 + rp*vInf*vInf/MU, p = rp*(1 + e), h = Math.sqrt(MU*p), turn = 2*Math.asin(1/e);
  const nu = -Math.acos((p/START - 1)/e), k = MU/h;
  let x = START*Math.cos(nu), y = START*Math.sin(nu), vx = -k*Math.sin(nu), vy = k*(e + Math.cos(nu));
  const a = Math.atan2(e - 1/e, Math.sqrt(1 - 1/(e*e))), ca = Math.cos(a), sa = Math.sin(a);
  [x, y] = [x*ca + y*sa, -x*sa + y*ca]; [vx, vy] = [vx*ca + vy*sa, -vx*sa + vy*ca];
  if (side === 1) { y = -y; vy = -vy; }
  let s = [x, y, vx, vy], t = 0, path = 0, passed = false, minR = Math.hypot(x, y), ci = 0;
  const pts = [[x, y, vx, vy, 0, 0]];
  for (let i = 0; i < 40000; i++) {
    const r = Math.hypot(s[0], s[1]), dt = Math.min(60, Math.max(.5, .02*r/Math.hypot(s[2], s[3])));
    const n = rk4(s, dt); path += Math.hypot(n[0]-s[0], n[1]-s[1]); t += dt; s = n;
    const rn = Math.hypot(s[0], s[1]); pts.push([s[0], s[1], s[2], s[3], t, path]);
    if (rn < minR) { minR = rn; ci = pts.length - 1; }
    if (rn <= R) break;
    if (s[0]*s[2] + s[1]*s[3] > 0) passed = true;
    if (passed && rn >= START) break;
  }
  const crashed = alt <= 0, burned = !crashed && alt < ATMO, failed = crashed || burned;
  const used = failed ? pts.slice(0, ci + 1) : pts, ciU = Math.min(ci, used.length - 1);
  const stride = Math.max(1, Math.ceil(used.length / 450));
  const draw = used.filter((_, i) => i % stride === 0 || i === ciU || i === used.length - 1)
                   .map(q => ({ x: q[0]/R, y: q[1]/R, path: q[5], inc: used.indexOf(q) <= ciU }));
  const ox = vInf*Math.cos(turn), oy = -side*vInf*Math.sin(turn);
  const before = Math.hypot(vInf, V_VENUS), after = Math.hypot(ox, oy + V_VENUS), last = used[used.length - 1];
  return { pts: used, draw, ci: ciU, total: last[5], elapsed: last[4], vInf, side, e, alt: Math.max(0, minR - R),
    before, after, delta: after - before, outRel: Math.hypot(ox, oy), turn: turn*180/Math.PI, crashed, burned, failed };
}
function headAt(res, f) {
  const P = res.pts, target = f * res.total; let lo = 0, hi = P.length - 1;
  while (lo < hi) { const m = (lo + hi) >> 1; if (P[m][5] < target) lo = m + 1; else hi = m; }
  const b = P[lo], a = P[Math.max(0, lo - 1)], sp = b[5] - a[5], g = sp > 0 ? (target - a[5]) / sp : 0;
  return a.map((v, i) => v + (b[i] - v) * g);
}

/* ===== Интерфейс ===== */
const $ = id => document.getElementById(id);
const cv = $("scene"), ctx = cv.getContext("2d");
const speedEl = $("speed"), altEl = $("alt");
const fmt = (v, d = 2) => v.toLocaleString("ru-RU", { minimumFractionDigits: d, maximumFractionDigits: d }).replace("-", "−");
const sgn = (v, d = 2) => (v > 0 ? "+" : "") + fmt(v, d);
let side = 1, res = null, running = false, progress = 0, t0 = 0, log = [], runNo = 0, preview = null;
const cam = { yaw: -.6, pitch: .85, dist: 30 }, goal = { yaw: -.6, pitch: .85, dist: 30 };
const VIEWS = { "3d": [-.6, .85], top: [0, Math.PI/2], side: [-.35, .03] };
let W = 0, H = 0, dpr = 1, roll = .4;
const SZ = 1.0, $app = document.querySelector(".app");
const stars = Array.from({ length: 140 }, () => { const a = Math.random()*6.283, b = Math.acos(2*Math.random() - 1); return [Math.sin(b)*Math.cos(a), Math.sin(b)*Math.sin(a), Math.cos(b), .5 + Math.random()*1.2]; });

function resize() {
  dpr = Math.min(window.devicePixelRatio || 1, 2);
  const b = cv.getBoundingClientRect(); W = b.width; H = b.height;
  cv.width = Math.round(W*dpr); cv.height = Math.round(H*dpr); ctx.setTransform(dpr, 0, 0, dpr, 0, 0); kick();
}
// Проекция 3D → 2D: поворот вокруг оси z (yaw), наклон камеры (pitch), перспектива.
function rot(x, y, z) {
  const cy = Math.cos(cam.yaw), sy = Math.sin(cam.yaw), cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch), y1 = x*sy + y*cy;
  return [x*cy - y*sy, z*cp + y1*sp, y1*cp - z*sp];   // вправо, вверх, вглубь
}
function proj(x, y, z) {
  const r = rot(x, y, z), d = cam.dist + r[2], s = Math.min(W, H) * 1.05 / d;
  return { x: W/2 + r[0]*s, y: H*.5 - r[1]*s, d, s };
}
function line(a, b, col, w, dash) {
  ctx.beginPath(); ctx.moveTo(a.x, a.y); ctx.lineTo(b.x, b.y); ctx.strokeStyle = col; ctx.lineWidth = w;
  ctx.setLineDash(dash || []); ctx.stroke(); ctx.setLineDash([]);
}
function drawPath(pts, upTo, behind, col, w, dash, inc) {
  for (let i = 1; i < pts.length; i++) {
    const q = pts[i], p = pts[i-1];
    if (q.path > upTo + 1e-6 && p.path >= upTo) break;
    if (inc !== undefined && q.inc !== inc) continue;
    const A = proj(p.x, p.y, 0), B = proj(q.x, q.y, 0);
    if (((A.d + B.d) / 2 > cam.dist) !== behind) continue;
    line(A, B, col, w, dash);
  }
}
function drawSphere() {
  const c = proj(0, 0, 0), r = c.s, g = ctx.createRadialGradient(c.x - r*.4, c.y - r*.4, r*.1, c.x, c.y, r);
  g.addColorStop(0, "#ffe9a6"); g.addColorStop(.55, "#d99a3c"); g.addColorStop(1, "#4b2a10");
  const halo = ctx.createRadialGradient(c.x, c.y, r*.95, c.x, c.y, r*1.25);
  halo.addColorStop(0, "rgba(255,210,120,.45)"); halo.addColorStop(1, "rgba(255,210,120,0)");
  ctx.fillStyle = halo; ctx.beginPath(); ctx.arc(c.x, c.y, r*1.25, 0, 6.283); ctx.fill();
  ctx.fillStyle = g; ctx.beginPath(); ctx.arc(c.x, c.y, r, 0, 6.283); ctx.fill();
  // сетка меридианов и параллелей — видимая половина сферы
  const cp = Math.cos(cam.pitch), sp = Math.sin(cam.pitch), cy = Math.cos(cam.yaw), sy = Math.sin(cam.yaw);
  ctx.strokeStyle = "rgba(75,42,16,.35)"; ctx.lineWidth = 1;
  const seg = (fn) => { ctx.beginPath(); let on = false;
    for (let i = 0; i <= 48; i++) { const [x, y, z] = fn(i/48*6.283), y1 = x*sy + y*cy, vis = (y1*cp - z*sp) < 0;
      const P = proj(x, y, z); if (vis) { on ? ctx.lineTo(P.x, P.y) : ctx.moveTo(P.x, P.y); on = true; } else on = false; }
    ctx.stroke(); };
  for (let m = 0; m < 6; m++) { const a = m*Math.PI/6; seg(t => [Math.cos(t)*Math.cos(a), Math.cos(t)*Math.sin(a), Math.sin(t)]); }
  for (let l = -2; l <= 2; l++) { const z = l*.3, rr = Math.sqrt(1 - z*z); seg(t => [rr*Math.cos(t), rr*Math.sin(t), z]); }
}
/* ===== 3D-модель аппарата (грани + закраска по свету) ===== */
const hex = c => [1, 3, 5].map(i => parseInt(c.substr(i, 2), 16));
const SHAPE = (() => {
  const F = [], q = (c, ...v) => F.push([hex(c), v]);
  const G = "#e0aa43", G2 = "#b8832e", B = "#2f56c9", B2 = "#4a73e8", K = "#555566", Wt = "#eef0f7", bx = .5, by = .3, bz = .3;
  q(G, [bx,-by,bz], [bx,by,bz], [-bx,by,bz], [-bx,-by,bz]);   q(G2, [bx,-by,-bz], [-bx,-by,-bz], [-bx,by,-bz], [bx,by,-bz]);
  q(G, [bx,-by,-bz], [bx,by,-bz], [bx,by,bz], [bx,-by,bz]);   q(G2, [-bx,-by,-bz], [-bx,-by,bz], [-bx,by,bz], [-bx,by,-bz]);
  q(G, [-bx,by,-bz], [-bx,by,bz], [bx,by,bz], [bx,by,-bz]);   q(G2, [-bx,-by,-bz], [bx,-by,-bz], [bx,-by,bz], [-bx,-by,bz]);
  [1, -1].forEach(sd => [[.35, .8], [.85, 1.3], [1.35, 1.8]].forEach(([a, b], i) => q(i % 2 ? B2 : B, [-.4, sd*a, 0], [.4, sd*a, 0], [.4, sd*b, 0], [-.4, sd*b, 0])));
  const ring = Array.from({ length: 8 }, (_, i) => [.05 + .5*Math.cos(i*.7854), .5*Math.sin(i*.7854), .85]);
  ring.forEach((p, i) => q(Wt, [.05, 0, .3], p, ring[(i + 1) % 8]));   // антенна-тарелка
  [[0, 1], [1, 0]].forEach(([a, b]) => [1, -1].forEach(sg => {          // сопло
    const p = (x, u, v) => [x, a ? u : v, b ? u : v]; q(K, p(-.5, sg*.2, .2), p(-.5, sg*.2, -.2), p(-.9, sg*.32, -.32), p(-.9, sg*.32, .32)); }));
  return F;
})();
// place(wx, wy, wz) → {x, y, d}: положение вершины на экране. heading — курс (рад), roll — вращение вокруг оси.
function drawModel(heading, roll, place) {
  const ch = Math.cos(heading), sh = Math.sin(heading), cr = Math.cos(roll), sr = Math.sin(roll);
  const faces = SHAPE.map(([col, vs]) => {
    const P = vs.map(([x, y, z]) => { const y2 = y*cr - z*sr, z2 = y*sr + z*cr, w = [x*ch - y2*sh, x*sh + y2*ch, z2]; return { ...place(w[0], w[1], w[2]), w }; });
    const [a, b, c] = [P[0].w, P[1].w, P[2].w], u = [b[0]-a[0], b[1]-a[1], b[2]-a[2]], v = [c[0]-a[0], c[1]-a[1], c[2]-a[2]];
    let n = [u[1]*v[2]-u[2]*v[1], u[2]*v[0]-u[0]*v[2], u[0]*v[1]-u[1]*v[0]]; const l = Math.hypot(...n) || 1;
    n = rot(n[0]/l, n[1]/l, n[2]/l);
    return { P, col, k: .3 + .7*Math.abs(n[0]*-.4 + n[1]*.5 + n[2]*-.75), d: P.reduce((s, p) => s + p.d, 0) / P.length };
  }).sort((p, q) => q.d - p.d);                                   // дальние грани рисуем первыми
  faces.forEach(f => {
    ctx.beginPath(); f.P.forEach((p, i) => i ? ctx.lineTo(p.x, p.y) : ctx.moveTo(p.x, p.y)); ctx.closePath();
    ctx.fillStyle = "rgb(" + f.col.map(v => Math.round(v * f.k)).join(",") + ")"; ctx.fill();
    ctx.strokeStyle = "rgba(10,6,30,.45)"; ctx.lineWidth = .7; ctx.stroke();
  });
}
function drawInset() {
  const bs = Math.max(88, Math.min(132, Math.min(W, H) * .3)), x0 = W - bs - 10, y0 = 10, cur = res || preview; if (!cur) return;
  ctx.fillStyle = "rgba(12,7,30,.6)"; ctx.beginPath(); ctx.roundRect(x0, y0, bs, bs, 12); ctx.fill();
  ctx.font = "600 11px system-ui,sans-serif"; ctx.fillStyle = "#cfc8ea"; ctx.fillText("Аппарат", x0 + 9, y0 + 16);
  const h = res ? headAt(res, progress) : cur.pts[0], sc = bs * .19, cx = x0 + bs/2, cy = y0 + bs*.56;
  drawModel(Math.atan2(h[3], h[2]), roll, (x, y, z) => { const r = rot(x, y, z); return { x: cx + r[0]*sc, y: cy - r[1]*sc, d: r[2] }; });
}
function draw() {
  ctx.clearRect(0, 0, W, H);
  stars.forEach(s => { const P = proj(s[0]*400, s[1]*400, s[2]*400); if (P.d > 5 && P.x > 0 && P.x < W && P.y > 0 && P.y < H) { ctx.fillStyle = "rgba(255,255,255,.7)"; ctx.fillRect(P.x, P.y, s[3], s[3]); } });
  for (let i = -20; i <= 20; i += 5) {           // сетка плоскости пролёта
    line(proj(i, -20, 0), proj(i, 20, 0), "rgba(190,175,255,.13)", 1);
    line(proj(-20, i, 0), proj(20, i, 0), "rgba(190,175,255,.13)", 1);
  }
  const ringArc = behind => { let pr = null;     // кольцо порога 250 км (в плоскости пролёта)
    for (let i = 0; i <= 72; i++) { const t = i/72*6.283, qq = proj(1.041*Math.cos(t), 1.041*Math.sin(t), 0);
      if (pr && ((pr.d + qq.d) / 2 > cam.dist) === behind) line(pr, qq, "rgba(255,107,94,.55)", 1, [2, 3]); pr = qq; } };
  const a = proj(-9, -9, 0), b = proj(-9, -3, 0);  // стрелка движения Венеры
  line(a, b, "#ffffff", 2);
  const ang = Math.atan2(b.y - a.y, b.x - a.x);
  ctx.fillStyle = "#fff"; ctx.beginPath(); ctx.moveTo(b.x, b.y);
  ctx.lineTo(b.x - 10*Math.cos(ang - .45), b.y - 10*Math.sin(ang - .45)); ctx.lineTo(b.x - 10*Math.cos(ang + .45), b.y - 10*Math.sin(ang + .45)); ctx.fill();
  ctx.font = "600 12px system-ui,sans-serif"; ctx.fillStyle = "#e4defa"; ctx.fillText("Движение Венеры", a.x + 6, a.y + 14);

  const cur = res || preview;
  const upTo = res ? (res.total * progress) : 0;
  if (cur) {
    const full = !!res;
    const h = full ? headAt(cur, progress) : cur.pts[0], pp = proj(h[0]/R, h[1]/R, 0), probeBehind = pp.d > cam.dist;
    const drawProbe = () => {
      if (full && progress >= 1 && cur.failed) {
        const gl = ctx.createRadialGradient(pp.x, pp.y, 0, pp.x, pp.y, 26); gl.addColorStop(0, "rgba(255,90,70,.95)"); gl.addColorStop(1, "rgba(255,90,70,0)");
        ctx.fillStyle = gl; ctx.beginPath(); ctx.arc(pp.x, pp.y, 26, 0, 6.283); ctx.fill();
      }
      drawModel(Math.atan2(h[3], h[2]), roll, (x, y, z) => proj(h[0]/R + x*SZ, h[1]/R + y*SZ, z*SZ));
    };
    [true, false].forEach(behind => {
      if (!behind) drawSphere();
      ringArc(behind);
      if (full) { drawPath(cur.draw, upTo, behind, "#f2c94c", 3, null, true); drawPath(cur.draw, upTo, behind, "#2ee6d2", 3, null, false); }
      else drawPath(cur.draw, Infinity, behind, "rgba(242,201,76,.75)", 2, [6, 6], true);
      if (probeBehind === behind) drawProbe();
    });
    const cp = cur.draw.find(q => q.path >= cur.pts[cur.ci][5]) || cur.draw[0];
    const P = proj(cp.x, cp.y, 0), show = !full || progress >= .5;
    if (show) {
      ctx.strokeStyle = "#ff6b5e"; ctx.lineWidth = 2; ctx.beginPath(); ctx.arc(P.x, P.y, 9, 0, 6.283); ctx.stroke();
      const S = proj(0, 0, 0), L = Math.hypot(cp.x, cp.y) || 1, E = proj(cp.x/L, cp.y/L, 0);
      line(E, P, "rgba(255,107,94,.8)", 1.5, [3, 3]);
      ctx.fillStyle = "#fff"; ctx.fillText("H = " + fmt(cur.alt, 0) + " км", P.x + 12, P.y - 8);
    }
  } else drawSphere();
  drawInset();
}

/* ===== Камера и цикл отрисовки ===== */
let raf = 0;
function kick() { if (!raf) raf = requestAnimationFrame(frame); }
function frame(now) {
  raf = 0; let busy = false;
  ["yaw", "pitch", "dist"].forEach(k => { const d = goal[k] - cam[k]; if (Math.abs(d) > .002) { cam[k] += d * .18; busy = true; } else cam[k] = goal[k]; });
  if (running) {
    progress = Math.min(1, (now - t0) / ANIM_MS); const h = headAt(res, progress);
    roll += .04; goal.yaw += .0015; goal.dist = 30 - 11*Math.sin(Math.PI*progress);   // камера облетает и приближается к Венере
    $("tTime").textContent = fmt(h[4] / 3600, 2) + " ч";
    $("tSpeed").textContent = fmt(Math.hypot(h[2], h[3]), 2) + " км/с";
    $("tAlt").textContent = fmt(Math.max(0, Math.hypot(h[0], h[1]) - R), 0) + " км";
    if (progress >= 1) finish(); else busy = true;
  }
  draw(); if (busy) kick();
}

/* ===== Управление ===== */
const pointers = new Map(); let pinch = 0;
cv.addEventListener("pointerdown", e => { cv.setPointerCapture(e.pointerId); pointers.set(e.pointerId, e); });
cv.addEventListener("pointermove", e => {
  const p = pointers.get(e.pointerId); if (!p) return;
  if (pointers.size === 2) {
    pointers.set(e.pointerId, e); const [a, b] = [...pointers.values()], d = Math.hypot(a.clientX - b.clientX, a.clientY - b.clientY);
    if (pinch) zoom(pinch / d); pinch = d; return;
  }
  goal.yaw = cam.yaw += (e.clientX - p.clientX) * .008;
  if (e.pointerType === "mouse") goal.pitch = cam.pitch = Math.max(.02, Math.min(Math.PI/2, cam.pitch + (e.clientY - p.clientY) * .006));
  pointers.set(e.pointerId, e); setView(null); kick();
});
["pointerup", "pointercancel"].forEach(n => cv.addEventListener(n, e => { pointers.delete(e.pointerId); pinch = 0; }));
cv.addEventListener("wheel", e => { e.preventDefault(); zoom(Math.exp(e.deltaY * .001)); }, { passive: false });
cv.addEventListener("keydown", e => {
  const m = { ArrowLeft: () => goal.yaw -= .15, ArrowRight: () => goal.yaw += .15, ArrowUp: () => goal.pitch = Math.min(Math.PI/2, goal.pitch + .1),
    ArrowDown: () => goal.pitch = Math.max(.02, goal.pitch - .1), "+": () => zoom(.9), "-": () => zoom(1.1) }[e.key];
  if (m) { e.preventDefault(); m(); setView(null); kick(); }
});
function zoom(k) { goal.dist = Math.max(14, Math.min(70, goal.dist * k)); kick(); }
function setView(v) {
  document.querySelectorAll("[data-view]").forEach(b => b.classList.toggle("on", b.dataset.view === v));
  if (v) { [goal.yaw, goal.pitch] = VIEWS[v]; kick(); }
}
document.querySelectorAll("[data-view]").forEach(b => b.onclick = () => setView(b.dataset.view));
document.querySelectorAll("[data-zoom]").forEach(b => b.onclick = () => zoom(b.dataset.zoom > 0 ? 1.2 : .83));
document.querySelectorAll("[data-side]").forEach(b => b.onclick = () => {
  if (running) return; side = +b.dataset.side;
  document.querySelectorAll("[data-side]").forEach(x => { const on = x === b; x.classList.toggle("on", on); x.setAttribute("aria-pressed", on); });
  params();
});
speedEl.oninput = altEl.oninput = () => { if (!running) params(); };

function params() {
  const v = +speedEl.value, a = +altEl.value;
  $("speedOut").textContent = fmt(v, 1) + " км/с";
  $("altOut").textContent = a.toLocaleString("ru-RU") + " км";
  const z = $("zone");
  z.className = "zone " + (a < ATMO ? "bad" : "ok");
  z.textContent = a === 0 ? "Столкновение с поверхностью" : a < ATMO ? "Ниже 250 км: аппарат сгорит в атмосфере" : "Безопасная высота";
  res = null; progress = 0; preview = flyby(v, a, side);
  setBadge("", "Предпросмотр траектории");
  ["tTime", "tSpeed", "tAlt"].forEach(i => $(i).textContent = "—"); kick();
}
function setBadge(c, t) { const b = $("badge"); b.className = "badge " + c; b.textContent = t; }
function lock(on) { [speedEl, altEl, $("launch"), $("reset"), ...document.querySelectorAll("[data-side]")].forEach(e => e.disabled = on); }

function setPhase(p) {
  $app.dataset.phase = p; const i = ["setup", "flight", "result"].indexOf(p);
  document.querySelectorAll(".steps li").forEach((li, k) => { li.classList.toggle("on", k === i); li.classList.toggle("done", k < i); });
  if (innerWidth < 900) { if (p === "flight") cv.scrollIntoView({ behavior: "smooth", block: "start" }); if (p === "setup") scrollTo({ top: 0, behavior: "smooth" }); }
}
function startFlight() {
  if (running) return;
  res = flyby(+speedEl.value, +altEl.value, side); preview = null; progress = 0; running = true; t0 = performance.now(); roll = .4;
  lock(true); setBadge("run", "Полёт идёт…"); setView("3d"); setPhase("flight"); kick();
}
$("launch").onclick = $("rerun").onclick = startFlight;
$("skip").onclick = () => { if (running) { t0 = performance.now() - ANIM_MS - 10; kick(); } };
$("again").onclick = () => { setPhase("setup"); goal.dist = 30; setView("3d"); params(); };
$("reset").onclick = () => {
  if (running) return; speedEl.value = 10; altEl.value = 1000; side = 1;
  document.querySelectorAll("[data-side]").forEach(x => { const on = x.dataset.side === "1"; x.classList.toggle("on", on); x.setAttribute("aria-pressed", on); });
  ["bSun", "aSun", "bVen", "aVen", "dV", "turn", "hMin", "tFly"].forEach(i => $(i).textContent = "—");
  setOutcome("wait", "Результата пока нет", "Задай параметры и нажми «Запустить манёвр»."); params();
};
$("clearLog").onclick = () => { log = []; renderLog(); };

function setOutcome(c, t, p) { const o = $("outcome"); o.className = "outcome " + c; o.innerHTML = ""; const s = document.createElement("strong"), q = document.createElement("p"); s.textContent = t; q.textContent = p; o.append(s, q); }
function finish() {
  running = false; lock(false); goal.dist = 30; setPhase("result"); const r = res, abs = Math.abs(r.delta);
  $("bSun").textContent = fmt(r.before) + " км/с"; $("aSun").textContent = r.failed ? "—" : fmt(r.after) + " км/с";
  $("bVen").textContent = fmt(r.vInf) + " км/с"; $("aVen").textContent = r.failed ? "—" : fmt(r.outRel) + " км/с";
  $("dV").textContent = r.failed ? "—" : sgn(r.delta) + " км/с"; $("turn").textContent = r.failed ? "—" : fmt(r.turn, 1) + "°";
  $("hMin").textContent = fmt(r.alt, 0) + " км"; $("tFly").textContent = fmt(r.elapsed / 3600, 2) + " ч";
  let c, title, why, tag;
  if (r.crashed) { c = "bad"; tag = "Неудача"; title = "Неудача: столкновение с Венерой"; why = "Высота пролёта 0 км — аппарат упал на поверхность. Подними высоту минимум до 250 км."; }
  else if (r.burned) { c = "bad"; tag = "Неудача"; title = "Неудача: аппарат сгорел в атмосфере"; why = "Высота " + fmt(r.alt, 0) + " км ниже безопасных 250 км. Подними высоту пролёта."; }
  else {
    const dir = r.delta < 0 ? "Пролёт впереди Венеры тянет аппарат назад, поэтому он тормозится" : "Пролёт позади Венеры тянет аппарат вперёд, поэтому он разгоняется";
    const calc = " Скорость относительно Венеры не меняется (" + fmt(r.vInf) + " км/с), но её вектор повернулся на " + fmt(r.turn, 1) + "°. После сложения со скоростью Венеры скорость относительно Солнца изменилась с " + fmt(r.before) + " до " + fmt(r.after) + " км/с.";
    if (abs >= TARGET) { c = "ok"; tag = "Успех"; title = "Успех: |ΔV| = " + fmt(abs) + " км/с"; why = dir + "." + calc; }
    else { c = "mid"; tag = "Слабый эффект"; title = "Слабый эффект: |ΔV| = " + fmt(abs) + " км/с"; why = "Нужно не менее " + fmt(TARGET, 1) + " км/с. Опусти траекторию ниже и уменьши скорость — тогда поворот будет сильнее." + calc; }
  }
  setOutcome(c, title, why); setBadge(c === "ok" ? "ok" : c === "bad" ? "bad" : "", tag);
  log.unshift({ n: ++runNo, v: r.vInf, a: +altEl.value, s: r.side, d: r.failed ? null : r.delta, tag }); log = log.slice(0, MAX_LOG); renderLog();
  if (innerWidth < 900) $("outcome").scrollIntoView({ behavior: "smooth", block: "center" });
}
function renderLog() {
  const b = $("logBody"); b.innerHTML = "";
  if (!log.length) { b.innerHTML = '<tr><td colspan="6" class="empty">Запусков пока нет.</td></tr>'; return; }
  log.forEach(l => { const tr = document.createElement("tr");
    [l.n, fmt(l.v, 1) + " км/с", l.a.toLocaleString("ru-RU") + " км", l.s === 1 ? "Впереди" : "Позади", l.d === null ? "—" : sgn(l.d) + " км/с", l.tag]
      .forEach(t => { const td = document.createElement("td"); td.textContent = t; tr.append(td); }); b.append(tr); });
}

new ResizeObserver(resize).observe(cv);
params(); resize();
})();
