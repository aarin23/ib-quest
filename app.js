/* IB Quest v2: study map + question bank + Google Sheet sync. */
(() => {
"use strict";
const CAUSES = ["Concept gap", "Set-up / which formula", "Careless slip", "Calculator / GDC", "Command term / wording", "Diagram / labels", "Ran out of time"];
const TIPS = {"Concept gap":"rewatch the topic video, then redo 3 easy questions the same day.","Set-up / which formula":"before calculating, write the knowns, the unknown and the formula that links them.","Careless slip":"re-read the question and check units, signs and 3 s.f. before moving on.","Calculator / GDC":"drill the exact button sequence until it's automatic.","Command term / wording":"underline the command term (show, hence, justify) before writing.","Diagram / labels":"redraw the diagram from a blank page, fully labelled, in under a minute.","Ran out of time":"do timed sets at about 1 minute per mark."};
const TITLES = [[1,"Fresher"],[3,"Grinder"],[5,"Scholar"],[8,"Examiner"],[12,"Seven-seeker"],[16,"45-pointer"]];
const DAY = 864e5, BOX = [1,3,7,21,60], MPM = {math:1.1, phys:1.3, econ:2, bus:2};
const STATUS = {ns:["Not started","t-ns"], w:["Watched","t-w"], pg:["Practising","t-pg"], pd:["Practised","t-pd"], m:["Mastered","t-m"], k:["Confident ✓","t-m"], nq:["No questions yet","t-ns"]};
const $ = id => document.getElementById(id);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const safeUrl = u => /^https:\/\//.test(u || "") ? esc(u) : "";
const dkey = t => new Date(t).toLocaleDateString("sv");
const today = () => dkey(Date.now());

let B, SUB = {}, NODE = {}, QS = {}, ORDER = {}, PAPER = {}, HAVE = new Set(), GRP = {}, CASE = {};   // GRP: subtopic groups of videos inside a topic, each with its own real IB set
let L, ST, LIVE = null, P = null, route = "home", filt = {}, syncState = "off", tick = null;

/* ---------------- storage ---------------- */
const blank = () => ({ v: 2, attempts: [], pending: [], watched: {}, tests: [], sessions: [], testsDirty: false, set: { url: "", key: "", goal: 10, hard: false } });
function load() { try { const x = JSON.parse(localStorage.getItem("ibquest2") || "null"); if (x && x.v === 2) return Object.assign(blank(), x); } catch (e) {} return blank(); }
function store() { try { localStorage.setItem("ibquest2", JSON.stringify(L)); } catch (e) {} }

/* ---------------- derive state from the attempt log ---------------- */
function derive() {
  const s = { q: {}, xp: 0, days: {}, errors: [], nodeLast: {} };
  const atts = L.attempts.slice().sort((a, b) => a.ts - b.ts);
  for (const a of atts) {
    const f = a.mx ? a.sc / a.mx : 0;
    s.days[dkey(a.ts)] = (s.days[dkey(a.ts)] || 0) + 1;
    if (!NODE[a.n]) { if (QS[a.q]) a.n = QS[a.q].n; else if ((B.alias || {})[a.n]) a.n = B.alias[a.n][0]; }   // topic was split since this answer was saved
    s.nodeLast[a.n] = a.ts;
    const q = QS[a.q];
    if (q) {
      const o = s.q[a.q] || { n: 0, box: 0 };
      const wasDue = o.due && o.due <= a.ts;
      o.n++; o.sc = a.sc; o.mx = a.mx; o.ts = a.ts; o.r = f >= 1 ? "f" : f > 0 ? "p" : "m";
      if (f >= 1) { o.box = o.n === 1 ? 3 : o.box + 1; o.due = o.box > BOX.length ? null : a.ts + BOX[o.box - 1] * DAY; }
      else { o.box = 0; o.due = a.ts + DAY; }
      o.miss = a.miss || "";
      s.q[a.q] = o;
      const mult = [1, 1, 1.25, 1.5][q.d] * (a.mode === "mock" || a.mode === "exam" ? 1.5 : 1) * (wasDue && f >= 1 ? 1.2 : 1);
      s.xp += Math.round(a.mx * 10 * f * mult) + (f < 1 ? 3 : 0);
    } else { s.xp += Math.round(a.mx * 8 * f) + 3; }
    if (f < 1) s.errors.push(a);
  }
  ST = s;
}

/* ---------------- test scope: a test can start fresh, ignoring earlier ticks and attempts ---------------- */
let SCOPE = null; const SCACHE = {};
function qmapSince(since) {
  const q = {};
  for (const a of L.attempts.filter(a => a.ts >= since).sort((x, y) => x.ts - y.ts)) {
    if (!QS[a.q]) continue; const f = a.mx ? a.sc / a.mx : 0, o = q[a.q] || { n: 0, box: 0 };
    o.n++; o.sc = a.sc; o.mx = a.mx; o.ts = a.ts; o.r = f >= 1 ? "f" : f > 0 ? "p" : "m";
    if (f >= 1) o.box = o.n === 1 ? 3 : o.box + 1; else o.box = 0; o.miss = a.miss || ""; q[a.q] = o;
  }
  return q;
}
function scopeOf(t) {
  if (!t) return null;
  if (!t.since) return { t, q: ST.q, fresh: false };      // older test: own "confident" marks, normal progress
  const k = t.id + ":" + t.since + ":" + L.attempts.length, c = SCACHE[t.id];
  if (c && c.k === k) return c.s;
  const sc = { t, q: qmapSince(t.since), fresh: true }; SCACHE[t.id] = { k, s: sc }; return sc;
}
function inTest(t, fn) { const sv = SCOPE; SCOPE = scopeOf(t); try { return fn(); } finally { SCOPE = sv; } }
function SQ() { return SCOPE ? SCOPE.q : ST.q; }
function globalStat(nid) { const sv = SCOPE; SCOPE = null; try { return nodeStat(nid); } finally { SCOPE = sv; } }

/* ---------------- node logic ---------------- */
function rowKey(tab, topic) { return tab + "|" + topic; }
// Videos that turned out to be locked (members only). The sheet keeps its own row and tick; the app shows a free replacement.
// Keyed by the YouTube id of the locked video.
const VFIX = {
  "j0WWzE11F0s": { label: "B.1 Heat exchange and calorimetry: heat lost = heat gained, IB calorimeter problem [Dr. Brown, IB Physics]", u: "https://www.youtube.com/watch?v=TO8q5jr54Js&t=962s" },
};
const ytId = u => { const m = String(u || "").match(/(?:v=|youtu\.be\/)([\w-]{11})/); return m ? m[1] : ""; };
function fixVids(topic, v) {
  const hit = (v || []).map(x => VFIX[ytId(x.u)]).find(Boolean);
  return hit ? { label: hit.label, v: [{ t: "Video", u: hit.u }] } : { label: topic, v };
}
function rowsOf(nid) {
  const n = NODE[nid], tab = SUB[n.s].tab;
  return n.rows.map(r => {
    const k = rowKey(tab, r.topic), live = LIVE && LIVE[k];
    const done = SCOPE && SCOPE.fresh ? !!(SCOPE.t.ticks || {})[k] : k in L.watched ? L.watched[k] : live ? live.done : false;
    const f = fixVids(r.topic, live && live.v.length ? live.v : r.v);
    return { topic: r.topic, label: f.label, kind: r.kind, k, done, v: f.v };
  });
}
function nodeStat(nid) {
  const n = NODE[nid], qs = n.qs, rows = rowsOf(nid);
  const watchedN = rows.filter(r => r.done).length;
  let sc = 0, mx = 0, tsc = 0, tmx = 0, tried = 0, boxOk = true;
  const SQm = SQ();
  for (const q of qs) { mx += q.m; const o = SQm[q.id]; if (o) { tried++; sc += o.sc; tsc += o.sc; tmx += o.mx; if (o.box < 4) boxOk = false; } else boxOk = false; }
  const pct = mx ? sc / mx : 0, acc = tmx ? tsc / tmx : 0, all = qs.length > 0 && tried === qs.length;
  let st = "ns";
  if (!qs.length) st = rows.length && watchedN === rows.length ? "w" : "nq";
  else if (all && pct >= .9 && boxOk) st = "m";
  else if (all && pct >= .75) st = "pd";
  else if (tried) st = "pg";
  else if (watchedN) st = "w";
  const conf = tried ? (acc >= .9 ? 5 : acc >= .75 ? 4 : acc >= .5 ? 3 : acc >= .25 ? 2 : 1) : 0;
  if (SCOPE && (SCOPE.t.known || {})[nid]) return { st: "k", pct: 1, acc, tried, n: qs.length, watchedN, rowsN: rows.length, conf: 5, passed: true, known: true };
  return { st, pct, acc, tried, n: qs.length, watchedN, rowsN: rows.length, conf, passed: st === "pd" || st === "m" };
}
function prevNode(nid) { const o = ORDER[NODE[nid].s], i = o.indexOf(nid); for (let j = i - 1; j >= 0; j--) if (NODE[o[j]].qs.length) return o[j]; return null; }
function firstOpen(sid) { return ORDER[sid].find(n => NODE[n].qs.length && !nodeStat(n).passed) || null; }
function gate(nid) { if (SCOPE) return null; const p = prevNode(nid); if (!p || !NODE[nid].qs.length) return null; return nodeStat(p).passed ? null : p; }
function weakText(nid) {
  const out = [];
  for (const q of NODE[nid].qs) { const o = ST.q[q.id]; if (o && o.r !== "f" && o.miss) out.push(o.miss); }
  return out.join(" | ").slice(0, 300);
}
function due() { const now = Date.now(); return Object.keys(ST.q).filter(k => ST.q[k].due && ST.q[k].due <= now); }

/* ---------------- sheet sync ---------------- */
async function api(action, payload, get) {
  const { url, key } = L.set; if (!url || !key) throw new Error("Not connected");
  let r;
  if (get) r = await fetch(`${url}?action=${action}&key=${encodeURIComponent(key)}`);
  else r = await fetch(url, { method: "POST", body: JSON.stringify(Object.assign({ key, action }, payload)) });
  const j = await r.json(); if (!j.ok) throw new Error(j.error || "Sheet error"); return j;
}
function setSync(s, t) { syncState = s; const d = $("syncdot"); if (d) { d.className = "dot " + (s === "ok" ? "ok" : s === "err" ? "bad" : ""); $("synct").textContent = t || (s === "ok" ? "Synced" : s === "err" ? "Sync error" : s === "busy" ? "Syncing…" : "Not connected"); } }
async function pull() {
  if (!L.set.url) { setSync("off"); return; }
  setSync("busy");
  try {
    const j = await api("plan", {}, true);
    LIVE = {}; for (const r of j.rows) LIVE[rowKey(r.tab, r.topic)] = r;
    const have = new Set(L.attempts.map(a => a.id));
    for (const a of j.attempts) if (!have.has(a.id) && a.id) L.attempts.push(a);
    for (const k of Object.keys(L.watched)) if (LIVE[k] && LIVE[k].done === L.watched[k]) delete L.watched[k];
    if (j.tests.length) {   // merge by test: keep whichever copy was changed last, so a click never gets undone by an older sheet copy
      const mine = Object.fromEntries(L.tests.map(t => [t.id, t]));
      const merged = j.tests.map(t => mine[t.id] && (mine[t.id].upd || 0) >= (t.upd || 0) ? mine[t.id] : t);
      for (const t of L.tests) if (!j.tests.some(x => x.id === t.id) && L.testsDirty) merged.push(t);
      if (!L.testsDirty) L.tests = merged; else { const ids = new Set(L.tests.map(t => t.id)); L.tests = L.tests.map(t => merged.find(x => x.id === t.id) || t).concat(merged.filter(t => !ids.has(t.id))); }
    }
    migrateTests(); store(); derive(); setSync("ok"); push(); render();
  } catch (e) { setSync("err", "Sync error"); console.warn(e); }
}
let pushT = null, pushing = false, pushAgain = false, dirtyNodes = new Set(), watchQ = [];
function queuePush(nids) { (nids || []).forEach(n => dirtyNodes.add(n)); clearTimeout(pushT); pushT = setTimeout(push, 1200); }
async function push() {
  if (!L.set.url) return; if (pushing) { pushAgain = true; return; } pushing = true; setSync("busy");
  try {
    if (L.pending.length) { await api("attempts", { items: L.pending.slice() }); L.pending = []; store(); }
    const items = [];
    for (const nid of dirtyNodes) { const n = NODE[nid], s = nodeStat(nid); if (!s.tried) continue;
      items.push({ tab: SUB[n.s].tab, topics: n.match, firstOnly: n.s !== "math", confidence: s.conf, weak: weakText(nid), last: ST.nodeLast[nid] }); }
    for (const w of watchQ.splice(0)) items.push(w);
    if (items.length) await api("rows", { items });
    if (dirtyNodes.size || items.length) await api("topics", { rows: topicTable() });
    dirtyNodes.clear();
    if (L.testsDirty) { const snap = JSON.stringify(L.tests); await api("tests", { rows: L.tests.map(t => [t.id, t.name, SUB[t.s] ? SUB[t.s].name : t.s, t.date || "", t.nodes.length, Math.round(readiness(t) * 100), JSON.stringify(t)]) }); if (JSON.stringify(L.tests) === snap) L.testsDirty = false; else pushAgain = true; store(); }
    setSync("ok");
  } catch (e) { setSync("err"); console.warn(e); }
  pushing = false; if (pushAgain) { pushAgain = false; queuePush(); }
}
function topicTable() {
  const out = [];
  for (const sid in SUB) for (const nid of ORDER[sid]) { const n = NODE[nid], s = nodeStat(nid);
    out.push([SUB[sid].name, n.name, STATUS[s.st][0], n.qs.length ? Math.round(s.pct * 100) : "", n.qs.length ? s.tried : "", n.qs.length, ST.nodeLast[nid] ? new Date(ST.nodeLast[nid]).toLocaleDateString("sv") : ""]); }
  return out;
}

/* ---------------- helpers ---------------- */
const lvlOf = xp => Math.floor(Math.sqrt(xp / 100)) + 1;
const titleOf = l => TITLES.filter(t => l >= t[0]).pop()[1];
function streak() { let n = 0, d = Date.now(); if (!ST.days[today()]) d -= DAY; while (ST.days[dkey(d)]) { n++; d -= DAY; } return n; }
function toast(t) { const el = $("toast"); el.textContent = t; el.classList.add("show"); clearTimeout(el._t); el._t = setTimeout(() => el.classList.remove("show"), 2300); }
function modal(title, bodyHtml, yesText, onYes) {
  $("mt").textContent = title; $("mb").innerHTML = bodyHtml; $("myes").textContent = yesText || "Yes"; $("modal").classList.add("show");
  $("myes").onclick = () => { if (onYes() !== false) $("modal").classList.remove("show"); };
  $("mno").onclick = () => $("modal").classList.remove("show");
}
const pips = d => `<span class="pips" title="Difficulty ${d}/3">${[1,2,3].map(i => `<i class="${i <= d ? "on" : ""}"></i>`).join("")}</span>`;
const tagOf = st => `<span class="tag ${STATUS[st][1]}">${SCOPE && SCOPE.fresh && st === "w" ? "Gone over" : STATUS[st][0]}</span>`;
const daysLeft = t => t.date ? Math.ceil((new Date(t.date + "T23:59").getTime() - Date.now()) / DAY) : null;
function readiness(t) { return inTest(t, () => readiness0(t)); }
function readiness0(t) { const ns = t.nodes.filter(n => NODE[n] && (NODE[n].qs.length || (t.known || {})[n])); if (!ns.length) return 0; return ns.filter(n => nodeStat(n).passed).length / ns.length; }

/* ---------------- real IB papers (stored only in this browser) ---------------- */
const IDB = {
  db: null,
  open() { return this.db || (this.db = new Promise((res, rej) => { const r = indexedDB.open("ibq-papers", 1); r.onupgradeneeded = () => r.result.createObjectStore("files"); r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); })); },
  async req(mode, fn) { const db = await this.open(); return new Promise((res, rej) => { const r = fn(db.transaction("files", mode).objectStore("files")); r.onsuccess = () => res(r.result); r.onerror = () => rej(r.error); }); },
  get(k) { return this.req("readonly", s => s.get(k)); }, put(k, v) { return this.req("readwrite", s => s.put(v, k)); },
  del(k) { return this.req("readwrite", s => s.delete(k)); }, keys() { return this.req("readonly", s => s.getAllKeys()); }
};
let pdfjsP = null; const DOCS = new Map(), CANV = new Map();
function loadPdfjs() {
  return pdfjsP || (pdfjsP = new Promise((res, rej) => { const sc = document.createElement("script"); sc.src = "vendor/pdf.min.js";
    sc.onload = () => { window.pdfjsLib.GlobalWorkerOptions.workerSrc = "vendor/pdf.worker.min.js"; res(window.pdfjsLib); }; sc.onerror = rej; document.head.appendChild(sc); }));
}
async function getDoc(key) {
  if (!DOCS.has(key)) DOCS.set(key, (async () => { const lib = await loadPdfjs(), blob = await IDB.get(key); return lib.getDocument({ data: new Uint8Array(await blob.arrayBuffer()) }).promise; })());
  return DOCS.get(key);
}
async function renderPage(key, p) {
  const doc = await getDoc(key), page = await doc.getPage(p), dpr = Math.min(2, window.devicePixelRatio || 1);
  const base = page.getViewport({ scale: 1 }), vp = page.getViewport({ scale: (900 / base.width) * dpr });
  const c = document.createElement("canvas"); c.width = vp.width; c.height = vp.height; c._s = vp.width / base.width; c.setAttribute("aria-label", "Page " + p);
  await page.render({ canvasContext: c.getContext("2d"), viewport: vp }).promise; return c;
}
async function showPages(elId, pid, kind, range) {
  const el = $(elId); if (!el) return; const key = pid + ":" + kind;
  if (!HAVE.has(key)) { el.innerHTML = `<div class="warn">This ${kind === "ms" ? "markscheme" : kind === "cs" ? "case study" : "question paper"} isn't loaded on this device yet. Add it in <a href="#papers">Past papers</a>.</div>`; return; }
  el.innerHTML = `<div class="muted">Loading pages…</div>`; const cs = [];
  try { for (let p = range[0]; p <= range[1]; p++) { const ck = key + ":" + p; if (!CANV.has(ck)) CANV.set(ck, await renderPage(key, p)); cs.push(CANV.get(ck)); } }
  catch (e) { el.innerHTML = `<div class="warn">Couldn't open this PDF. Try loading it again in Past papers.</div>`; return; }
  if ($(elId) !== el) return; el.innerHTML = ""; cs.forEach(c => el.appendChild(c));
}
async function showCrops(elId, pid, kind, crops) {
  const el = $(elId); if (!el) return; const key = pid + ":" + kind;
  if (!HAVE.has(key)) { el.innerHTML = `<div class="warn">This ${kind === "ms" ? "markscheme" : kind === "cs" ? "case study" : "question paper"} isn't loaded on this device yet. Add it in <a href="#papers">Past papers</a>.</div>`; return; }
  el.innerHTML = `<div class="muted">Loading…</div>`; const out = [];
  try {
    for (const [p, y0, y1, x0, x1] of crops) {
      const ck = key + ":" + p; if (!CANV.has(ck)) CANV.set(ck, await renderPage(key, p));
      const full = CANV.get(ck), sc = full._s, top = Math.max(0, Math.floor(y0 * sc)), h = Math.min(full.height - top, Math.ceil((y1 - y0) * sc));
      const left = x0 === undefined ? 0 : Math.max(0, Math.floor(x0 * sc)), w = x1 === undefined ? full.width - left : Math.min(full.width - left, Math.ceil((x1 - x0) * sc));
      const c = document.createElement("canvas"); c.width = w; c.height = Math.max(1, h); c.getContext("2d").drawImage(full, left, top, w, h, 0, 0, w, h);
      if (x0 !== undefined) { c.style.width = Math.round(w / sc * 1.6) + "px"; c.style.maxWidth = "100%"; }
      out.push(c);
    }
  } catch (e) { el.innerHTML = `<div class="warn">Couldn't open this PDF. Try loading it again in Past papers.</div>`; return; }
  if ($(elId) !== el) return; el.innerHTML = ""; out.forEach(c => el.appendChild(c));
}
// Topics that were split into smaller ones (Physics chapters, Dec 2026): a test that listed the old chapter now lists its parts
function migrateTests() {
  const A = B.alias || {}; let ch = false;
  for (const t of L.tests || []) {
    if ((t.nodes || []).some(n => A[n] && !NODE[n])) { t.nodes = [...new Set(t.nodes.flatMap(n => A[n] && !NODE[n] ? A[n] : [n]))]; ch = true; }
    for (const n of Object.keys(t.known || {})) if (A[n] && !NODE[n]) { A[n].forEach(c => t.known[c] = t.known[n]); delete t.known[n]; ch = true; }
  }
  if (ch) { L.testsDirty = true; store(); }
  return ch;
}
// Is this tab running an older copy of the site than the one on GitHub? (An old copy doesn't know the newest papers.)
async function stale() {
  try { const v = (await (await fetch("version.json?t=" + Date.now(), { cache: "no-store" })).json()).v; return !!v && v !== B.ver; } catch (e) { return false; }
}
const OLDMSG = `This tab is running an older version of IB Quest, so it doesn't know the newest papers yet. <button class="sm pri" onclick="location.reload()">Reload now</button> then load the PDFs again.`;
async function checkStale() {
  if (document.hidden || $("newver") || !(await stale())) return;
  const d = document.createElement("div"); d.id = "newver"; d.className = "newver";
  d.innerHTML = `A new version of IB Quest is ready. <button class="sm pri" onclick="location.reload()">Reload</button>`; document.body.appendChild(d);
}
async function importFiles(files) {
  const lib = await loadPdfjs(), out = [];
  for (const f of files) {
    try {
      const buf = await f.arrayBuffer(), hash = [...new Uint8Array(await crypto.subtle.digest("SHA-256", buf))].map(b => b.toString(16).padStart(2, "0")).join("");
      const dup = (B.dupes || []).find(d => d.h === hash); if (dup) { out.push(`${f.name}: skipped. This is ${dup.msg}`); continue; }
      const byHash = B.papers.find(x => x.qhash === hash);
      if (byHash) { const key = byHash.id + ":q"; await IDB.put(key, f); HAVE.add(key); DOCS.delete(key); [...CANV.keys()].filter(k => k.startsWith(key + ":")).forEach(k => CANV.delete(k)); out.push(`${byHash.label}: question paper ✓`); continue; }
      const doc = await lib.getDocument({ data: new Uint8Array(buf) }).promise; let txt = "";
      for (let p = 1; p <= Math.min(3, doc.numPages); p++) { const tc = await (await doc.getPage(p)).getTextContent(); txt += " " + tc.items.map(i => i.str).join(" "); }
      const norm = txt.replace(/[\s\u2013\u2014-]/g, "");
      const cs = (B.cases || []).find(c => (c.code && norm.includes(c.code)) || (c.alt && norm.includes(c.alt)));
      if (cs) { const key = cs.id + ":cs"; await IDB.put(key, f); HAVE.add(key); DOCS.delete(key); [...CANV.keys()].filter(k => k.startsWith(key + ":")).forEach(k => CANV.delete(k)); out.push(`${cs.label} ✓`); continue; }
      const pap = B.papers.find(x => norm.includes(x.code) || (x.alt && norm.includes(x.alt))), ms = /markscheme/i.test(norm) || (pap && ((pap.code && new RegExp(pap.code + "M(?![A-Za-z])").test(norm)) || (pap.alt && norm.includes(pap.alt + "/M"))));
      if (!pap) { out.push(`${f.name}: not recognised`); continue; }
      const key = pap.id + ":" + (ms ? "ms" : "q"); await IDB.put(key, f); HAVE.add(key); DOCS.delete(key);
      [...CANV.keys()].filter(k => k.startsWith(key + ":")).forEach(k => CANV.delete(k));
      out.push(`${pap.label}: ${ms ? "markscheme" : "question paper"} ✓`);
    } catch (e) { out.push(`${f.name}: couldn't read`); }
  }
  return out;
}
function ibRun(nid) { const N = NODE[nid] || GRP[nid], SQm = SQ(), qs = IBQ(N).sort((a, b) => (SQm[a.id] ? 1 : 0) - (SQm[b.id] ? 1 : 0)); startRun(qs.map(q => q.id), "Real IB: " + N.name, "topic"); }
function vPapers() {
  const all = Object.values(QS).filter(q => q.ib && (q.ib.L || !PAPER[q.ib.paper].qs.find(x => x.n === q.ib.q).parts.length)), done = all.filter(q => ST.q[q.id]).length;
  return `<div class="card"><h1>Past papers</h1><p class="muted">Real IB papers, shown page for page. The PDFs stay on this device: they're stored in this browser only and never uploaded. Load them once on each device you use.</p>
  <label class="btn pri" style="margin-top:8px">Load PDFs (question papers, markschemes and case studies)<input type="file" id="pdfin" accept="application/pdf" multiple hidden></label>
  <p class="muted" id="pdfres" style="white-space:pre-line"></p><p class="muted">${done}/${all.length} real IB questions done. Every question is split into its parts, each filed under the topics it tests. Each one is also listed under its topics on that subject's topic map. Multiple-choice questions show the answer letter from the markscheme when you reveal it.</p></div>
  ${B.papers.filter(p => p.subject !== "bus" || BSYL === "all" || sylOf(p.id) === BSYL).map((p, i, PL) => { const hq = HAVE.has(p.id + ":q"), hm = HAVE.has(p.id + ":ms");
   const sub = p.subject || "math", head = i === 0 || (PL[i - 1].subject || "math") !== sub ? `<h1 style="margin-top:22px">${esc(SUB[sub].name)}</h1>${sub === "bus" ? `<div style="margin-top:8px">${sylBar()}</div>` : ""}` : "";
   return `${head}<div class="card" style="margin-top:12px"><div class="row between"><h2>${esc(p.label)}</h2><div class="row"><span class="tag ${hq ? "t-pd" : "t-x"}">Paper ${hq ? "✓" : "missing"}</span><span class="tag ${!p.hasMs ? "" : hm ? "t-pd" : "t-x"}">${!p.hasMs ? "No markscheme provided" : hm ? "Markscheme ✓" : "Markscheme missing"}</span>${p.ctx && p.ctx.case ? `<span class="tag ${HAVE.has(p.ctx.case + ":cs") ? "t-pd" : "t-x"}">Case study ${HAVE.has(p.ctx.case + ":cs") ? "✓" : "missing"}</span>` : ""}<button class="sm pri" data-fullpaper="${p.id}" ${hq ? "" : "disabled"}>Full paper (${p.mins} min)</button></div></div>
   <div class="list" style="margin-top:8px">${p.qs.map(q => { const id = `ib:${p.id}:${q.n}`, o = ST.q[id]; return `<div class="row between"><div><b>Q${q.n}</b> · ${esc(q.title)} <span class="muted">(${q.m} marks)</span><div class="muted">${q.nodes.map(n => esc(NODE[n].name)).join(" · ")}</div></div><div class="row" style="margin-top:4px;gap:4px">${q.parts.map(pt => { const pid = id + pt.L, po = ST.q[pid]; return `<button class="sm ${po ? (po.sc === po.mx ? "t-pd" : "t-w") : ""}" title="${pt.m} marks: ${esc(pt.nodes.map(n => NODE[n].name).join(", "))}" data-ibq="${pid}">(${pt.L})</button>`; }).join("")}</div></div><div class="row">${o ? `<span class="muted">Last: ${o.sc}/${o.mx}</span>` : ""}<button class="sm" data-ibq="${id}">${q.parts.length ? "Whole question" : "Practise"}</button></div></div>`; }).join("")}</div></div>`; }).join("")}`;
}

/* ---------------- HUD ---------------- */
function hud() {
  const l = lvlOf(ST.xp), lo = 100 * (l - 1) ** 2, hi = 100 * l ** 2;
  $("lvn").textContent = l; $("lvt").textContent = titleOf(l); $("xpb").style.width = ((ST.xp - lo) / (hi - lo) * 100) + "%";
  $("xpt").textContent = `${ST.xp} / ${hi} XP`; const s = streak(); $("stk").textContent = s + (s === 1 ? " day" : " days");
  const d = due().length, cur = P ? "" : route.split("-")[0] === "t" || route.split("-")[0] === "te" ? "tests" : route;
  const items = [["home", "Home"], ...B.subjects.map(s => ["s-" + s.id, s.name]), ["tests", "Tests"], ["exam", "Build exam"], ["papers", "Past papers"], ["reviews", "Reviews" + (d ? `<span class="badge">${d}</span>` : "")], ["history", "History"], ["settings", "Settings"]];
  $("nav").innerHTML = items.map(([k, n]) => `<a href="#${k}" class="${cur === k ? "on" : ""}">${n}</a>`).join("");
}

/* ---------------- views ---------------- */
function nextUp() {
  const t0 = L.tests.filter(t => daysLeft(t) === null || daysLeft(t) >= 0).sort((a, b) => (a.date || "9") < (b.date || "9") ? -1 : 1)[0];
  return inTest(t0, nextUp0);
}
function nextUp0() {
  const tests = L.tests.filter(t => daysLeft(t) === null || daysLeft(t) >= 0).sort((a, b) => (a.date || "9") < (b.date || "9") ? -1 : 1);
  const pool = tests.length ? tests[0].nodes : B.subjects.flatMap(s => ORDER[s.id]);
  const cand = pool.filter(n => NODE[n] && NODE[n].qs.length && !nodeStat(n).passed);
  const started = cand.filter(n => ["w", "pg"].includes(nodeStat(n).st));
  return (started[0] || cand[0]) || null;
}
function vHome() {
  const td = ST.days[today()] || 0, g = L.set.goal, p = Math.min(1, td / g), R = 78, C = 2 * Math.PI * R, d = due(), nx = nextUp();
  const tests = L.tests.filter(t => daysLeft(t) === null || daysLeft(t) >= 0);
  return `<div class="card" style="margin-bottom:16px"><div class="row"><input id="gsearch" type="search" autocomplete="off" placeholder="Search all subjects for a chapter, topic or video… (e.g. projectile, binomial, elasticity)" style="flex:1;min-width:220px"></div><div id="gsearchres" class="gsearchres"></div></div>
  <div class="grid two"><div class="card"><h1>Today</h1><div class="list" style="margin-top:12px">
   <div class="row between"><div><div class="k">Reviews due</div><div class="v">${d.length ? `${d.length} question${d.length > 1 ? "s" : ""} to redo` : "Nothing due"}</div></div>${d.length ? `<button class="pri" data-act="reviews">Clear reviews</button>` : ""}</div>
   ${(() => { const r = retestList().filter(x => x.ready).length; return r ? `<div class="row between"><div><div class="k">Mistakes to retest</div><div class="v">${r} question${r > 1 ? "s" : ""} you lost marks on ${r > 1 ? "are" : "is"} ready</div></div><button data-hact="retest">Retest</button></div>` : ""; })()}
   <div class="row between"><div><div class="k">Up next${tests.length ? " for " + esc(tests[0].name) : ""}</div><div class="v">${nx ? esc(NODE[nx].name) : "Everything passed"}</div>${nx ? `<div class="muted">${esc(SUB[NODE[nx].s].name)} · ${esc(NODE[nx].unit)}</div>` : ""}</div>${nx ? `<button class="pri" data-node="${nx}">Practise</button>` : ""}</div>
   ${tests.map(t => { const r = readiness(t), dl = daysLeft(t); return `<div class="row between"><div style="flex:1"><div class="k">Test</div><div class="v">${esc(t.name)} · ${dl === null ? "set a date" : dl === 0 ? "today" : dl + " days left"}</div><div class="row" style="margin-top:6px"><div class="mbar"><i style="width:${r * 100}%;background:var(--good)"></i></div><span class="muted">${Math.round(r * 100)}% ready</span></div></div><a class="btn" href="#t-${t.id}">Open</a></div>`; }).join("")}
  </div></div>
  <div class="card ring"><svg viewBox="0 0 200 200" role="img" aria-label="Daily goal ${td} of ${g}"><circle cx="100" cy="100" r="${R}" fill="none" stroke="var(--line)" stroke-width="18"/><circle cx="100" cy="100" r="${R}" fill="none" stroke="var(--coral)" stroke-width="18" stroke-linecap="round" stroke-dasharray="${C * p} ${C}" opacity="${p ? 1 : 0}" transform="rotate(-90 100 100)"/><text x="100" y="100" text-anchor="middle" font-family="Space Grotesk" font-size="42" font-weight="700" fill="currentColor">${td}/${g}</text><text x="100" y="126" text-anchor="middle" font-size="14" fill="currentColor" opacity=".6">questions today</text></svg></div></div>
  <div class="grid three" style="margin-top:16px">${B.subjects.map(s => { const ns = ORDER[s.id].filter(n => NODE[n].qs.length), st = ns.map(nodeStat), pd = st.filter(x => x.passed).length, m = st.filter(x => x.st === "m").length, q = ns.reduce((a, n) => a + NODE[n].qs.length, 0), tr = st.reduce((a, x) => a + x.tried, 0);
   return `<div class="card sub"><div class="top" style="background:var(--${s.color})"><h2>${esc(s.name)}</h2><div class="num">${pd}/${ns.length}</div><div style="font-size:14px;opacity:.9">topics passed · ${m} mastered</div></div><div class="bd"><div class="mbar"><i style="width:${ns.length ? pd / ns.length * 100 : 0}%;background:var(--${s.color})"></i></div><div class="muted">${tr}/${q} questions tried</div><a class="btn" href="#s-${s.id}">Open topic map</a></div></div>`; }).join("")}</div>
  ${!L.set.url ? `<p class="warn" style="margin-top:16px">Not connected to your Google Sheet yet. Progress is saved in this browser only. <a href="#settings">Connect it in Settings</a>.</p>` : ""}`;
}

function mapRow(nid) {
  const n = NODE[nid], s = nodeStat(nid), rows = rowsOf(nid), g = gate(nid), locked = g && L.set.hard;
  const multi = rows.length > 1;
  const vrow = r => `<div class="row" style="margin-top:6px"><label class="chk"><input type="checkbox" ${SCOPE && SCOPE.fresh ? `data-twatch="${esc(SCOPE.t.id + "|" + r.k)}"` : `data-watch="${esc(r.k)}"`} ${r.done ? "checked" : ""}> <span>${r.kind ? `<span class="tag t-ns" style="margin-right:6px">${esc(r.kind)}</span>` : ""}${esc(r.label || r.topic)}</span></label>${r.v.map(v => safeUrl(v.u) ? `<a class="muted" href="${safeUrl(v.u)}" target="_blank" rel="noopener">▶</a>` : "").join("")}</div>`;
  // topics whose videos are grouped by subtopic (Physics): each group of videos has its own real IB questions
  const vlist = n.groups ? n.groups.map(g => { const G = GRP[g.id], gib = IBQ(G), dn = gib.filter(q => SQ()[q.id]).length;
      return `<div class="vgrp"><div class="row between"><b>${esc(g.name)}</b>${gib.length ? `<button class="sm" data-ibnode="${g.id}" title="Real IB questions on just this part of the topic">Real IB ${dn}/${gib.length}</button>` : `<span class="muted" style="font-size:12px">no real IB yet</span>`}</div>${g.rows.map(i => rows[i] ? vrow(rows[i]) : "").join("")}</div>`; }).join("")
    : rows.map(vrow).join("");
  const sheet = multi
    ? `<div class="tp">${esc(n.name)}</div><div class="muted">${s.watchedN}/${s.rowsN} ${SCOPE && SCOPE.fresh ? "gone over" : "videos watched"}</div><details class="vlist" data-vkey="${esc(nid)}" style="margin-top:6px" ${UOPEN["v|" + nid] ? "open" : ""}><summary class="muted" style="cursor:pointer">${n.groups ? "Videos and real IB by subtopic" : "Videos"}</summary>${vlist}</details>${n.read && safeUrl(n.read) ? `<div style="margin-top:6px"><a class="muted" href="${safeUrl(n.read)}" target="_blank" rel="noopener">📖 Read it in Kognity</a></div>` : ""}`
    : `<div class="tp">${esc(n.name)}</div><div class="vids">${(rows[0] ? rows[0].v : []).map((v, i) => safeUrl(v.u) ? `<a href="${safeUrl(v.u)}" target="_blank" rel="noopener" title="${esc(v.t)}">▶ ${i ? "Go deeper" : "Video"}</a>` : "").join("")}</div>${rows[0] ? `<label class="chk"><input type="checkbox" ${SCOPE && SCOPE.fresh ? `data-twatch="${esc(SCOPE.t.id + "|" + rows[0].k)}"` : `data-watch="${esc(rows[0].k)}"`} ${rows[0].done ? "checked" : ""}> ${SCOPE && SCOPE.fresh ? "Gone over" : "Watched"}</label>` : ""}`;
  const kb = SCOPE ? `<button class="sm ${s.known ? "pri" : ""}" data-tknow="${esc(SCOPE.t.id + "|" + nid)}" title="Counts this topic as done for this test only">${s.known ? "✓ Confident (undo)" : "Mark as confident"}</button>` : "";
  const quest = n.qs.length
    ? `<div class="row between"><span class="row">${tagOf(s.st)}${firstOpen(n.s) === nid ? `<span class="tag t-x">Next up</span>` : ""}</span><span class="muted">${s.tried}/${s.n} done · ${Math.round(s.pct * 100)}%</span></div><div class="row" style="margin:8px 0"><div class="mbar"><i style="width:${s.pct * 100}%;background:var(--${SUB[n.s].color})"></i></div></div>
       ${locked ? `<div class="muted" style="color:var(--warn)">Locked: pass ${esc(NODE[g].name)} first</div>` : ""}
       <div class="row" style="margin-top:6px"><button class="pri sm" data-node="${nid}" ${locked ? "disabled" : ""}>${s.tried ? "Continue" : "Start"} (${s.n})</button><button class="sm" data-pp="${nid}">Log past-paper Q</button>${kb}</div>`
    : `<div class="row between">${tagOf(s.st)}${kb}</div><div class="muted" style="margin-top:6px">Questions for this topic are coming in a later batch.</div><button class="sm" data-pp="${nid}" style="margin-top:6px">Log past-paper Q</button>`;
  const nib = IBQ(n), ibl = nib.length ? `<div class="row" style="margin-top:8px;padding-top:8px;border-top:1px dashed var(--line)"><span class="muted">Real IB exam questions${n.s === "bus" && BSYL !== "all" ? (BSYL === "new" ? " (current syllabus)" : " (old syllabus)") : ""}: ${nib.filter(q => SQ()[q.id]).length}/${nib.length} done</span><button class="sm" data-ibnode="${nid}">Practise real IB (${nib.length})</button></div>` : "";
  let before = "";
  if (SCOPE && SCOPE.fresh) { const g0 = globalStat(nid); before = `<div class="muted" style="margin-top:6px;font-size:12px">Before this test: ${!g0.tried ? "not practised yet" : g0.st === "m" ? "mastered" : g0.passed ? "passed" : Math.round(g0.acc * 100) + "% accuracy"}${g0.rowsN ? ` · ${g0.watchedN}/${g0.rowsN} watched` : ""}</div>`; }
  return `<div class="map ${locked ? "locked" : ""}" id="n-${nid}"><div class="sheet">${sheet}${before}</div><div>${quest}${ibl}</div></div>`;
}
function vSubject(sid) {
  const s = SUB[sid], f = filt[sid] || "all", units = [...new Set(ORDER[sid].map(n => NODE[n].unit))];
  const show = nid => { const n = NODE[nid], st = nodeStat(nid).st; if (sid === "math" && HIDECORE && n.core) return false; return f === "all" || (f === "ib" && IBQ(n).length) || (f === "core" && n.core) || (f === "todo" && n.qs.length && !["pd", "m"].includes(st)) || (f === "q" && n.qs.length); };
  const fl = [["all", "All"], ["q", "Has questions"], ["todo", "Not passed"]].concat(IBSUB(sid) ? [["ib", "Has real IB"]] : []).concat(sid === "math" ? [["core", "Core only"]] : []);
  return `<div class="card" style="border-left:6px solid var(--${s.color})"><h1>${esc(s.name)}</h1><p class="muted" style="margin:8px 0 0">Left: your study sheet (videos, watched). Right: IB Quest (questions, status). Pass = every question tried and at least 75% of the marks. Mastered = 90% or more and still right on a spaced review.</p>
   <p style="margin:10px 0 0;font-size:15px">More practice: ${s.links.map(l => `<a href="${safeUrl(l.url)}" target="_blank" rel="noopener">${esc(l.label)}</a>`).join(" · ")}</p></div>
   <div class="row" style="margin-top:14px">${fl.map(([k, n]) => `<button class="sm ${f === k ? "pri" : ""}" data-filt="${sid}:${k}">${n}</button>`).join("")}${sid === "math" ? `<button class="sm ${HIDECORE ? "pri" : ""}" data-hidecore="1" title="Hide the Core (SL) topics and show only the HL ones">${HIDECORE ? "Core hidden ✓" : "Hide Core"}</button>` : ""}</div>
   ${sid === "bus" && IBSUB("bus") ? `<div style="margin-top:10px">${sylBar()}</div>` : ""}
   <div class="row" style="margin-top:10px"><input id="tsearch" data-sid="${sid}" type="search" autocomplete="off" placeholder="Search ${esc(s.name)} chapters, topics or videos…" value="${esc(SQT[sid] || "")}" style="flex:1;min-width:220px"><span class="muted" id="tsearchn"></span></div>
   <div class="colhead"><span>Study sheet</span><span>IB Quest</span></div>
   ${units.map(u => { const ns = ORDER[sid].filter(n => NODE[n].unit === u && show(n)); if (!ns.length) return ""; const wq = ns.filter(n => NODE[n].qs.length), pd = wq.filter(n => nodeStat(n).passed).length;
     return `<div class="unit" data-unit="${esc(u)}"><div class="row between"><h3>${esc(u)}</h3>${wq.length ? `<span class="muted">${pd}/${wq.length} passed</span>` : ""}</div>${ns.map(mapRow).join("")}</div>`; }).join("") || `<div class="empty">Nothing matches this filter.</div>`}<div class="empty" id="tsearch0" style="display:none">No topics match your search. Try fewer or shorter words.</div>`;
}

// ---- topic search (subject pages and Home) ----
let HIDECORE = false; try { HIDECORE = localStorage.getItem("ibq_hidecore") === "1"; } catch (e) {}
// Business only: real IB questions from the current syllabus (exams from May 2024), the old one (2016–2023), or both
let BSYL = "all"; try { BSYL = localStorage.getItem("ibq_bsyl") || "all"; } catch (e) {}
const sylOf = pid => /old syllabus/i.test((PAPER[pid] || {}).label || "") ? "old" : "new";
const ibOk = q => q.s !== "bus" || BSYL === "all" || sylOf(q.ib.paper) === BSYL;
const IBQ = N => N.ib.filter(ibOk);
function sylBar() {
  const bp = B.papers.filter(p => p.subject === "bus"), k = y => bp.filter(p => sylOf(p.id) === y).length;
  return `<div class="row" style="gap:4px"><span class="muted">Syllabus:</span>${[["all", `Both (${bp.length} papers)`], ["new", `Current, 2024 on (${k("new")})`], ["old", `Old, 2016–2023 (${k("old")})`]].map(([v, n]) => `<button class="sm ${BSYL === v ? "pri" : ""}" data-bsyl="${v}">${n}</button>`).join("")}</div>`;
}
const SQT = {};   // search text per subject page
const norm = t => String(t || "").toLowerCase().normalize("NFKD").replace(/[\u0300-\u036f]/g, "").replace(/[^a-z0-9.%]+/g, " ");
function nodeText(nid) { const n = NODE[nid]; return norm([n.name, n.unit, ...(n.rows || []).map(r => r.topic), ...(n.groups || []).map(g => g.name)].join(" ")); }
// several words: if they appear together as a phrase somewhere ("theme c", "sine rule"), match that phrase; otherwise every word must appear
function hitFn(q, nids) {
  const nq = norm(q).trim().replace(/\s+/g, " "), toks = nq.split(" ").filter(Boolean);
  if (!toks.length) return () => true;
  const phrase = toks.length > 1 && nids.some(n => nodeText(n).includes(nq));
  return nid => { const t = nodeText(nid); return phrase ? t.includes(nq) : toks.every(k => t.includes(k)); };
}
function applySearch(sid) {
  const q = SQT[sid] || "", shown = [], nodeHit = hitFn(q, ORDER[sid]);
  document.querySelectorAll("#view .unit[data-unit]").forEach(u => {
    let any = false;
    u.querySelectorAll(".map[id^='n-']").forEach(m => { const ok = nodeHit(m.id.slice(2)); m.style.display = ok ? "" : "none"; if (ok) { any = true; shown.push(m.id); } });
    u.style.display = any ? "" : "none";
  });
  const n0 = $("tsearch0"), nn = $("tsearchn");
  if (n0) { n0.style.display = q.trim() && !shown.length ? "" : "none"; n0.textContent = sid === "math" && HIDECORE ? "No topics match. Core topics are hidden right now; press \"Core hidden ✓\" to search them too." : "No topics match your search. Try fewer or shorter words."; }
  if (nn) nn.textContent = q.trim() ? `${shown.length} topic${shown.length === 1 ? "" : "s"}` : "";
}
function globalHits(q) {
  if (!norm(q).trim()) return [];
  const out = [];
  const all = Object.values(ORDER).flat(), hit = hitFn(q, all);
  for (const nid of all) if (hit(nid)) out.push(nid);
  return out;
}
function renderGlobal() {
  const el = $("gsearchres"); if (!el) return; const q = $("gsearch").value, hits = globalHits(q);
  el.innerHTML = !q.trim() ? "" : hits.length ? hits.slice(0, 40).map(nid => { const n = NODE[nid]; return `<a class="gres" href="#s-${n.s}" data-goto="${esc(nid)}"><b>${esc(n.name)}</b><span class="muted"> · ${esc(SUB[n.s].name)} · ${esc(n.unit)}</span></a>`; }).join("") + (hits.length > 40 ? `<div class="muted">…and ${hits.length - 40} more. Add another word to narrow it down.</div>` : "")
    : `<div class="muted">No topics match.</div>`;
}
document.addEventListener("input", e => {
  const t = e.target;
  if (t.id === "tsearch") { SQT[t.dataset.sid] = t.value; applySearch(t.dataset.sid); }
  if (t.id === "gsearch") renderGlobal();
});

function vTests() {
  return `<div class="card"><div class="row between"><h1>Tests</h1><a class="btn pri" href="#te-new">New test</a></div><p class="muted">Pick the topics a test covers. You get every matching row from your sheet, all the questions, a readiness score and a day-by-day plan.</p></div>
  <div class="grid" style="margin-top:16px">${L.tests.map(t => { const r = readiness(t), dl = daysLeft(t); return `<div class="card row between"><div style="flex:1"><h2>${esc(t.name)}</h2><div class="muted">${esc(SUB[t.s] ? SUB[t.s].name : "")} · ${t.nodes.length} topics · ${dl === null ? "no date yet" : dl < 0 ? "done" : dl + " days left"}</div><div class="row" style="margin-top:8px"><div class="mbar"><i style="width:${r * 100}%;background:var(--good)"></i></div><span class="muted">${Math.round(r * 100)}% ready</span></div></div><a class="btn pri" href="#t-${t.id}">Open</a></div>`; }).join("") || `<div class="empty">No tests yet.</div>`}</div>`;
}
function testPlan(t) { return inTest(t, () => testPlan0(t)); }
function testPlan0(t) {
  const ns = t.nodes.filter(n => NODE[n] && NODE[n].qs.length && !nodeStat(n).passed)
    .sort((a, b) => { const A = nodeStat(a), Bs = nodeStat(b); return (A.tried ? A.acc : -1) - (Bs.tried ? Bs.acc : -1); });
  const dl = daysLeft(t); if (dl === null || dl < 1) return null;
  const studyDays = Math.max(1, dl - 1), per = Math.ceil(ns.length / studyDays), out = [];
  for (let i = 0; i < studyDays && i * per < ns.length; i++) out.push({ d: new Date(Date.now() + i * DAY), ns: ns.slice(i * per, i * per + per) });
  return { out, per, left: ns.length };
}
function vTest(id) {
  const t = L.tests.find(x => x.id === id); if (!t) return `<div class="empty">Test not found. <a href="#tests">Back to tests</a></div>`;
  return inTest(t, () => vTest0(t));
}
function vTest0(t) {
  const r = readiness(t), dl = daysLeft(t), qn = t.nodes.reduce((a, n) => a + (NODE[n] ? NODE[n].qs.length : 0), 0), plan = testPlan(t);
  const sorted = t.nodes.filter(n => NODE[n]);
  return `<div class="card"><div class="row between"><div><h1>${esc(t.name)}</h1><p class="muted" style="margin:6px 0 0">${esc(SUB[t.s] ? SUB[t.s].name : "")} · ${t.nodes.length} topics · ${qn} questions</p></div>
   <div class="row"><label style="min-width:170px">Test date<input type="date" data-tdate="${t.id}" value="${esc(t.date || "")}"></label><a class="btn" href="#te-${t.id}">Edit topics</a></div></div>
   <div class="grid three" style="margin-top:16px"><div><div class="k">Readiness</div><div class="num" style="font-size:40px">${Math.round(r * 100)}%</div><div class="muted">topics passed or marked confident${Object.keys(t.known || {}).length ? ` (${Object.keys(t.known).filter(n => t.nodes.includes(n)).length} confident)` : ""}</div></div>
   <div><div class="k">Time left</div><div class="num" style="font-size:40px">${dl === null ? "—" : Math.max(dl, 0)}</div><div class="muted">${dl === null ? "set the date above" : "days"}</div></div>
   <div><div class="k">Do now</div><div class="row" style="margin-top:6px"><button class="pri" data-mock="${t.id}">Mock paper (timed)</button><button data-alltest="${t.id}">Practise weakest</button><button data-exq="t:${t.id}" data-exfrom="1">Build exam</button></div></div></div></div>
  ${plan ? `<div class="card" style="margin-top:16px"><h2>Day-by-day plan</h2><p class="muted">${plan.left} topics still to pass, about ${plan.per} per day. Weakest first. The day before the test is for a mock and your error log.</p><div class="days" style="margin-top:10px">${plan.out.map((d, i) => `<div class="day ${i === 0 ? "today" : ""}"><b>${i === 0 ? "Today" : d.d.toLocaleDateString(undefined, { weekday: "short", day: "numeric", month: "short" })}</b><div>${d.ns.map(n => `<a href="#" data-node="${n}">${esc(NODE[n].name)}</a>`).join(" · ")}</div></div>`).join("")}</div></div>` : ""}
  <div class="card" style="margin-top:16px"><div class="row between"><div>${t.since ? `<b>Fresh start: ${new Date(t.since).toLocaleDateString(undefined, { day: "numeric", month: "short" })}</b><div class="muted">Ticks and scores on this page only count what you've done for this test since then. Your normal progress and your sheet aren't changed. "Before" shows how strong you already were.</div>` : `<b>This test still shows your old ticks</b><div class="muted">Start fresh to go over every topic again from zero for this test. Your normal progress and your sheet aren't changed.</div>`}</div><button ${t.since ? "" : `class="pri"`} data-tfresh="${t.id}">${t.since ? "Start over again" : "Start fresh"}</button></div></div>
  <div class="colhead"><span>Study sheet${t.since ? " (gone over for this test)" : ""}</span><span>IB Quest</span></div>${sorted.map(mapRow).join("")}`;
}
/* ---------------- session history: every test, run and logged paper ---------------- */
const STYPE = { exam: "Exam I built", mock: "Mock / full paper", topic: "Topic practice", review: "Reviews", retry: "Retest", retest: "Retest mistakes", manual: "Logged by hand" };
const CW = { "Concept gap": 1.2, "Set-up / which formula": 1, "Command term / wording": .8, "Diagram / labels": .7, "Calculator / GDC": .7, "Careless slip": .6, "Ran out of time": .4 };
function sessAdd(a) {
  L.sessions = L.sessions || []; let S = L.sessions.find(x => x.id === P.sid);
  if (!S) { S = { id: P.sid, ts: P.t0, name: P.label, type: P.mode, s: a.s, att: [], sc: 0, mx: 0, time: 0, mins: P.limit ? Math.round(P.limit / 60e3) : 0 }; if (P.exam) { S.ids = P.ids.slice(); S.topics = P.exam.topics; S.planned = P.ids.reduce((x, id) => x + QS[id].m, 0); } L.sessions.push(S); }
  S.att.push(a.id); S.sc += a.sc; S.mx += a.mx; S.time = P.tsit || runElapsed() / 60e3;
}
function qLabel(q) { return q.ib ? `${q.ib.label} · Q${q.ib.q}${q.ib.L ? "(" + q.ib.L + ")" : ""}` : "Practice question"; }
// Mistakes worth retesting: lost marks before and not yet proven fixed. Ready = spacing gap has passed.
function retestList(sub) {
  const now = Date.now(), byQ = {};
  for (const a of L.attempts) if (QS[a.q]) (byQ[a.q] = byQ[a.q] || []).push(a);
  const out = [];
  for (const [qid, as] of Object.entries(byQ)) {
    const q = QS[qid], o = ST.q[qid]; if (sub && q.s !== sub) continue;
    const wrong = as.filter(a => a.sc < a.mx); if (!wrong.length) continue;
    const lastWrong = wrong[wrong.length - 1], fixes = as.filter(a => a.ts > lastWrong.ts && a.sc >= a.mx).length;
    if (fixes >= 2) continue;                                    // got it right twice since: proven fixed
    const ready = !o.due || o.due <= now, frac = o.sc / o.mx;
    const pr = (1 - frac) * 3 + Math.min(wrong.length, 3) * .7 + (CW[lastWrong.c] || .6) + (fixes ? -1 : 0) + Math.min(2, ready && o.due ? (now - o.due) / 864e5 * .1 : 0);
    out.push({ id: qid, q, pr, ready, due: o.due, last: lastWrong, wrong: wrong.length, fixes });
  }
  return out.sort((a, b) => (b.ready - a.ready) || b.pr - a.pr);
}
function retestRun(sub) { const r = retestList(sub).filter(x => x.ready).slice(0, 10); if (!r.length) return toast("No mistakes are due for a retest yet"); startRun(r.map(x => x.id), "Retest mistakes", "retest"); }
function sparkPct(list) {
  if (list.length < 2) return "";
  const W = 640, H = 150, pad = 26, xs = i => pad + i * (W - 2 * pad) / (list.length - 1), ys = v => H - pad - v * (H - 2 * pad);
  const pts = list.map((x, i) => `${xs(i).toFixed(1)},${ys(x.sc / x.mx).toFixed(1)}`).join(" ");
  return `<svg viewBox="0 0 ${W} ${H}" style="width:100%;height:auto" role="img" aria-label="Score per test over time">${[0, .5, .75, 1].map(v => `<line x1="${pad}" x2="${W - pad}" y1="${ys(v)}" y2="${ys(v)}" stroke="var(--line)"/><text x="2" y="${ys(v) + 4}" font-size="10" fill="var(--muted)">${v * 100}%</text>`).join("")}<polyline points="${pts}" fill="none" stroke="var(--pen)" stroke-width="2.5"/>${list.map((x, i) => `<circle cx="${xs(i)}" cy="${ys(x.sc / x.mx)}" r="4" fill="var(--pen)"><title>${esc(x.name)}: ${x.sc}/${x.mx}</title></circle>`).join("")}</svg>`;
}
function vHistory() {
  const sf = filt.__hs || "tests", sub = filt.__hsub || "all", now = Date.now();
  const all = (L.sessions || []).filter(x => x.mx > 0 && (sub === "all" || x.s === sub));
  const tests = ["exam", "mock", "manual"], list = all.filter(x => sf === "all" || (sf === "tests" ? tests.includes(x.type) : !tests.includes(x.type))).sort((a, b) => b.ts - a.ts);
  const graph = all.filter(x => tests.includes(x.type)).sort((a, b) => a.ts - b.ts).slice(-20);
  const avg = a => a.length ? Math.round(a.reduce((t, x) => t + x.sc / x.mx, 0) / a.length * 100) : null, last5 = graph.slice(-5), prev5 = graph.slice(-10, -5);
  const rt = retestList(sub === "all" ? null : sub), ready = rt.filter(x => x.ready), later = rt.filter(x => !x.ready);
  const amap = Object.fromEntries(L.attempts.map(a => [a.id, a]));
  return `<div class="card"><div class="row between"><div><h1>History</h1><p class="muted" style="margin:6px 0 0">Every test, exam and practice run, with the questions you lost marks on and why.</p></div><div class="row"><button class="pri" data-hact="manual">Log a paper score</button><a class="btn" href="#log">Mistake patterns</a></div></div>
   <div class="row" style="margin-top:12px">${[["all", "All subjects"]].concat(B.subjects.map(x => [x.id, x.name])).map(([k, n]) => `<button class="sm ${sub === k ? "pri" : ""}" data-hsub="${k}">${esc(n)}</button>`).join("")}</div>
   <div class="grid three" style="margin-top:14px"><div><div class="k">Tests logged</div><div class="num" style="font-size:36px">${graph.length}</div></div><div><div class="k">Average, last 5</div><div class="num" style="font-size:36px">${avg(last5) === null ? "—" : avg(last5) + "%"}</div>${prev5.length ? `<div class="muted">${avg(last5) - avg(prev5) >= 0 ? "▲" : "▼"} ${Math.abs(avg(last5) - avg(prev5))} points vs the 5 before</div>` : ""}</div><div><div class="k">Mistakes ready to retest</div><div class="num" style="font-size:36px">${ready.length}</div>${ready.length ? `<button class="sm pri" data-hact="retest">Retest top ${Math.min(10, ready.length)}</button>` : later.length ? `<div class="muted">next one ${new Date(Math.min(...later.map(x => x.due))).toLocaleDateString(undefined, { day: "numeric", month: "short" })}</div>` : ""}</div></div>
   ${graph.length > 1 ? `<div style="margin-top:14px">${sparkPct(graph)}</div>` : `<p class="muted" style="margin-top:12px">Your score graph appears once you've done or logged two tests.</p>`}</div>
  ${rt.length ? `<div class="card" style="margin-top:16px"><h2>What to retest</h2><p class="muted">Questions you lost marks on, most important first: how many marks you lost, how often, and why (concept gaps rank above slips). They wait for their spacing gap before they're “ready”, because retesting the next day only checks memory. A question drops off once you get it right twice.</p>
   <div class="list" style="margin-top:8px">${rt.slice(0, 12).map(x => `<div class="row between"><div><b>${esc(NODE[x.q.n] ? NODE[x.q.n].name : "")}</b> <span class="muted">· ${esc(qLabel(x.q))} · last ${ST.q[x.id].sc}/${x.q.m} · wrong ${x.wrong}×${x.fixes ? " · right once since" : ""}</span><div class="muted">${esc(x.last.c || "no cause")}${x.last.note ? ": " + esc(x.last.note) : ""}</div></div>${x.ready ? `<button class="sm" data-retry="${x.id}">Retest now</button>` : `<span class="muted">ready ${new Date(x.due).toLocaleDateString(undefined, { day: "numeric", month: "short" })}</span>`}</div>`).join("")}</div></div>` : ""}
  <div class="card" style="margin-top:16px"><div class="row between"><h2>Log</h2><div class="row">${[["tests", "Tests & exams"], ["practice", "Practice runs"], ["all", "Everything"]].map(([k, n]) => `<button class="sm ${sf === k ? "pri" : ""}" data-hs="${k}">${n}</button>`).join("")}</div></div>
   ${list.length ? `<div class="grid" style="gap:8px;margin-top:10px">${list.slice(0, 100).map(x => { const at = (x.att || []).map(id => amap[id]).filter(Boolean), wrong = at.filter(a => a.sc < a.mx), pct = Math.round(x.sc / x.mx * 100);
     return `<details class="lrow" style="display:block"><summary style="cursor:pointer;list-style:none"><div class="row between"><div><b>${esc(x.name)}</b> <span class="tag t-x">${esc(x.kind || STYPE[x.type] || x.type)}</span><div class="muted">${new Date(x.ts).toLocaleDateString(undefined, { weekday: "short", day: "numeric", month: "short" })} · ${esc(SUB[x.s] ? SUB[x.s].name : "")}${at.length ? ` · ${at.length} question${at.length > 1 ? "s" : ""} · ${wrong.length ? wrong.length + " with marks lost" : "no marks lost"}` : ""}${x.time ? ` · ${Math.round(x.time)}${x.mins ? " of " + x.mins : ""} min` : ""}${x.planned && x.planned > x.mx ? ` · marked ${x.mx} of ${x.planned} marks` : ""}</div></div><div style="text-align:right"><div class="num" style="font-size:24px;color:var(--${pct >= 75 ? "good" : pct >= 50 ? "warn" : "bad"})">${pct}%</div><div class="muted">${x.sc}/${x.mx}</div></div></div></summary>
     ${x.note ? `<p class="muted">${esc(x.note)}</p>` : ""}${at.length ? `<div class="list" style="margin-top:8px">${at.map(a => { const q = QS[a.q], fixed = ST.q[a.q] && ST.q[a.q].ts > a.ts && ST.q[a.q].r === "f"; return `<div class="row between"><div><span class="tag ${a.sc >= a.mx ? "t-pd" : fixed ? "t-pd" : "t-x"}">${a.sc}/${a.mx}</span> <b>${esc(NODE[a.n] ? NODE[a.n].name : a.n)}</b> <span class="muted">· ${esc(q ? qLabel(q) : a.q)}</span>${a.sc < a.mx ? `<div class="muted">Why: ${esc(a.c || "—")}${a.note ? ` · ${esc(a.note)}` : ""}${a.miss ? `<br>Missing: ${esc(a.miss)}` : ""}${fixed ? " · fixed since" : ""}</div>` : ""}</div>${q && a.sc < a.mx ? `<button class="sm" data-retry="${a.q}">Retest</button>` : ""}</div>`; }).join("")}</div>` : ""}
     <div class="row" style="margin-top:8px">${x.ids ? `<button class="sm" data-exretake-s="${x.id}">Retake this exam</button>` : ""}<button class="sm" data-hdel="${x.id}">Delete</button></div></details>`; }).join("")}</div>` : `<div class="empty">Nothing here yet. Finish a test or practice run, or log a paper score.</div>`}</div>`;
}
function logManual() {
  modal("Log a paper score", `<span style="display:grid;gap:10px;margin-top:8px"><label>What was it<input id="mname" placeholder="e.g. School test: Core, or May 2023 P1 TZ1 on paper"></label>
   <span class="row"><label style="flex:1">Subject<select id="msub">${B.subjects.map(x => `<option value="${x.id}">${esc(x.name)}</option>`).join("")}</select></label><label style="flex:1">Type<select id="mkind"><option>School test</option><option>Past paper on paper</option><option>My own exam</option><option>Other</option></select></label></span>
   <span class="row"><label style="flex:1">Marks<input id="msc" type="number" min="0"></label><label style="flex:1">Out of<input id="mmx" type="number" min="1"></label><label style="flex:1">Date<input id="mdate" type="date" value="${new Date().toISOString().slice(0, 10)}"></label></span>
   <label>Notes: what went wrong, what's missing<input id="mnote" placeholder="e.g. ran out of time on Q14; forgot normal distribution notation"></label></span>`, "Log it", () => {
    const name = $("mname").value.trim(), sc = +$("msc").value, mx = +$("mmx").value;
    if (!name || !(mx > 0) || !(sc >= 0) || sc > mx || $("msc").value === "") { toast("Check the name and marks"); return false; }
    L.sessions = L.sessions || []; L.sessions.push({ id: Date.now().toString(36) + "m", ts: new Date($("mdate").value + "T12:00").getTime() || Date.now(), name, type: "manual", kind: $("mkind").value, s: $("msub").value, att: [], sc, mx, time: 0, note: $("mnote").value.slice(0, 300) });
    store(); toast(`Logged ${Math.round(sc / mx * 100)}%`); render();
  });
}
/* ---------------- build your own exam ---------------- */
// which chapters (units) are open on the topic maps; remembered on this device
let UOPEN = {}; try { UOPEN = JSON.parse(localStorage.getItem("ibq_open") || "{}"); } catch (e) {}
const saveOpen = () => { try { localStorage.setItem("ibq_open", JSON.stringify(UOPEN)); } catch (e) {} };
function showCtx(pid) {
  const x = PAPER[pid].ctx; if (!x) return;
  if (x.case) { const c = CASE[x.case]; showPages("pdfctx", c.id, "cs", c.pages); } else showCrops("pdfctx", pid, "q", x.crops);
}
document.addEventListener("toggle", e => { const d = e.target;
  if (d && d.id === "ctxd" && P) { P.ctxOpen = d.open; if (d.open && P.i < P.ids.length && QS[P.ids[P.i]].ib) showCtx(QS[P.ids[P.i]].ib.paper); return; } if (d && d.classList && d.classList.contains("unitd")) { UOPEN[d.dataset.ukey] = d.open; saveOpen(); }
  if (d && d.classList && d.classList.contains("vlist")) { UOPEN["v|" + d.dataset.vkey] = d.open; saveOpen(); } }, true);   // a topic's video list stays open while you tick videos
const IBSUB = sid => (B.papers || []).some(p => (p.subject || "math") === sid);
const EX = { sub: "math", sel: [], per: 2, src: "ib", style: "any", fresh: true, retest: true, mins: "", name: "", draft: null };
function exPool(nid) {
  const n = NODE[nid], out = [];
  if (EX.src !== "practice") for (const q of n.ib) {
    if (!HAVE.has(q.ib.paper + ":q") || !ibOk(q)) continue;
    if (EX.style === "p1" && q.p !== "P1") continue; if (EX.style === "p23" && q.p === "P1") continue;
    out.push(q);
  }
  if (EX.src !== "ib") out.push(...n.qs);
  return out;
}
function exMins(q) { return q.ib ? (PAPER[q.ib.paper].mpm || (q.p === "P3" ? 75 / 55 : 120 / 110)) : MPM[q.s]; }
function lexLess(a, b) { for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return a[i] < b[i]; return false; }
function exBuild(avoid) {
  // Rotation: least-seen questions first, so repeats only happen once a topic's pool is used up.
  // "Seen" counts every attempt and every exam a question appeared in; ties go to the one seen longest ago, then random.
  const seen = {}, last = {}, bump = (id, ts) => { seen[id] = (seen[id] || 0) + 1; last[id] = Math.max(last[id] || 0, ts); };
  for (const a of L.attempts) if (QS[a.q]) bump(a.q, a.ts);
  for (const e of L.exams || []) for (const id of e.ids) bump(id, e.ts);
  (avoid || []).forEach((id, i) => bump(id, Date.now() + i));        // "New questions" steers away from the draft just shown
  const par = q => q.ib ? q.ib.paper + ":" + q.ib.q : q.id, pseen = {};
  for (const id in seen) if (QS[id]) pseen[par(QS[id])] = (pseen[par(QS[id])] || 0) + seen[id];
  const chosen = new Set(), usedPar = new Set(), picks = [], ord = ORDER[EX.sub], sel = ord.filter(n => EX.sel.includes(n));
  // topics with the fewest unseen questions pick first, so shared questions aren't used up by bigger topics
  const unseen = n => exPool(n).filter(q => !seen[q.id]).length;
  // mistakes that are due come back first: up to half of each topic's slots
  const due = EX.retest ? retestList(EX.sub).filter(x => x.ready) : [];
  for (const nid of sel) {
    const pool = new Set(exPool(nid).map(q => q.id)), want = Math.ceil(EX.per / 2);
    for (const x of due) { if (picks.filter(p => p.n === nid).length >= want) break; if (pool.has(x.id) && !chosen.has(x.id)) { chosen.add(x.id); usedPar.add(par(x.q)); picks.push({ id: x.id, n: nid, re: 1 }); } }
  }
  for (const nid of sel.slice().sort((a, b) => unseen(a) - unseen(b))) {
    const pool = exPool(nid).filter(q => !chosen.has(q.id));
    for (let k = picks.filter(p => p.n === nid).length; k < EX.per; k++) {
      let best = null, bk = null;
      for (const q of pool) {
        if (chosen.has(q.id)) continue;
        const key = EX.fresh ? [seen[q.id] || 0, usedPar.has(par(q)) ? 1 : 0, pseen[par(q)] || 0, last[q.id] || 0, Math.random()] : [usedPar.has(par(q)) ? 1 : 0, Math.random()];
        if (!bk || lexLess(key, bk)) { best = q; bk = key; }
      }
      if (!best) break;
      chosen.add(best.id); usedPar.add(par(best)); picks.push({ id: best.id, n: nid });
    }
  }
  const key = x => { const q = QS[x.id], ti = ord.indexOf(x.n); return q.ib && !q.ib.L ? [0, ti, "", 0, ""] : q.ib ? [1, 0, q.ib.paper, q.ib.q, q.ib.L] : [2, ti, "", 0, ""]; };
  picks.sort((a, b) => { const A = key(a), Bk = key(b); for (let i = 0; i < 5; i++) if (A[i] !== Bk[i]) return A[i] < Bk[i] ? -1 : 1; return 0; });
  // keep parts of the same real question together, in order
  const marks = picks.reduce((a, x) => a + QS[x.id].m, 0), auto = Math.round(picks.reduce((a, x) => a + QS[x.id].m * exMins(QS[x.id]), 0));
  const short = sel.filter(n => picks.filter(x => x.n === n).length < EX.per);
  EX.draft = { ids: picks.map(x => x.id), re: picks.filter(x => x.re).map(x => x.id), topics: sel, marks, mins: +EX.mins > 0 ? +EX.mins : auto, auto, short };
}
function vExam() {
  const sid = EX.sub, sel = new Set(EX.sel), units = [...new Set(ORDER[sid].map(n => NODE[n].unit))];
  const loaded = B.papers.filter(p => (p.subject || "math") === EX.sub && HAVE.has(p.id + ":q") && (p.subject !== "bus" || BSYL === "all" || sylOf(p.id) === BSYL)).length;
  const tests = L.tests.filter(t => t.s === sid);
  const past = (L.exams || []).slice().reverse();
  if (EX.draft) {
    const d = EX.draft;
    return `<div class="card"><div class="row between"><div><h1>${esc(EX.name || "My exam")}</h1><p class="muted" style="margin:6px 0 0">${d.ids.length} questions · ${d.marks} marks · ${d.mins} minutes · ${d.topics.length} topics${d.re.length ? ` · ${d.re.length} ${d.re.length > 1 ? "are mistakes" : "is a mistake"} due for a retest` : ""}</p></div><div class="row"><button data-exact="back">Change settings</button><button data-exact="shuffle">New questions</button><button class="pri" data-exact="start">Start exam</button></div></div>
     ${d.short.length ? `<div class="warn" style="margin-top:12px">Fewer than ${EX.per} question${EX.per > 1 ? "s" : ""} were available for: ${d.short.map(n => esc(NODE[n].name)).join(", ")}.${EX.src === "ib" ? " Try “Real IB + my practice questions”, or load more papers." : ""}</div>` : ""}
     <p class="muted" style="margin-top:12px">How it works: you sit the whole exam first, on paper, against the clock. No markschemes until you press <b>Finish &amp; mark</b>. Then you mark each question with its markscheme and get your total.</p>
     <div class="list" style="margin-top:10px">${d.ids.map((id, i) => { const q = QS[id]; return `<div class="row between"><div><b>${i + 1}.</b> ${d.re.includes(id) ? `<span class="tag t-x">Retest</span> ` : ""}${q.ib ? `${esc(q.ib.label)} · Q${q.ib.q}${q.ib.L ? "(" + q.ib.L + ")" : ""}` : "Practice question"} <span class="muted">· ${(q.nodes || [q.n]).filter(n => NODE[n]).map(n => esc(NODE[n].name)).join(", ")}</span></div><span class="muted">${q.m} mark${q.m > 1 ? "s" : ""}</span></div>`; }).join("")}</div></div>`;
  }
  return `<div class="card"><h1>Build an exam</h1><p class="muted">Pick the topics, how many questions per topic, and where the questions come from. You sit it timed, then mark it with the markschemes and see your score per topic.</p>
   <div class="grid three" style="margin-top:14px">
    <label>Name<input id="exname" value="${esc(EX.name)}" placeholder="e.g. Core mock 1"></label>
    <label>Subject<select id="exsub">${B.subjects.map(x => `<option value="${x.id}" ${x.id === sid ? "selected" : ""}>${esc(x.name)}</option>`).join("")}</select></label>
    <label>Questions per topic<select id="exper">${[1, 2, 3, 4, 5].map(k => `<option ${k === EX.per ? "selected" : ""}>${k}</option>`).join("")}</select></label>
    <label>Questions from<select id="exsrc">${IBSUB(sid) ? `<option value="ib" ${EX.src === "ib" ? "selected" : ""}>Real IB past papers</option><option value="mix" ${EX.src === "mix" ? "selected" : ""}>Real IB + my practice questions</option>` : ""}<option value="practice" ${EX.src === "practice" || !IBSUB(sid) ? "selected" : ""}>Practice questions only</option></select></label>
    <label>Question style<select id="exstyle" ${EX.src === "practice" || !IBSUB(sid) ? "disabled" : ""}><option value="any" ${EX.style === "any" ? "selected" : ""}>Any</option><option value="p1" ${EX.style === "p1" ? "selected" : ""}>Paper 1 style (short questions${sid === "phys" ? " and multiple choice" : ""})</option><option value="p23" ${EX.style === "p23" ? "selected" : ""}>Paper 2/3 style (long questions)</option></select></label>
    <label>Time (minutes)<input id="exmins" type="number" min="5" value="${esc(EX.mins)}" placeholder="auto, like the real exam"></label></div>
   ${sid === "bus" && IBSUB("bus") && EX.src !== "practice" ? `<div style="margin-top:10px">${sylBar()}</div>` : ""}
   <label class="chk" style="margin-top:10px"><input type="checkbox" id="exfresh" ${EX.fresh ? "checked" : ""}> Rotate questions: least-seen first, so repeats only come once a topic runs out</label>
   <label class="chk" style="margin-top:4px"><input type="checkbox" id="exretest" ${EX.retest ? "checked" : ""}> Bring back my mistakes that are due for a retest (up to half of each topic's questions)</label>
   ${IBSUB(sid) && EX.src !== "practice" ? `<p class="muted" style="margin-top:6px">${loaded ? `Uses the ${loaded} past papers loaded in this browser.` : `No past papers are loaded in this browser yet. Load them in <a href="#papers">Past papers</a> first.`}</p>` : ""}
   <div class="row" style="margin-top:14px">${tests.map(t => `<button class="sm" data-exq="t:${t.id}">Topics from “${esc(t.name)}”</button>`).join("")}${sid === "math" ? `<button class="sm" data-exq="core">All Core</button>` : ""}<button class="sm" data-exq="all">Select all</button><button class="sm" data-exq="none">Clear</button><span class="muted" id="excount">${sel.size} selected</span></div>
   <div class="pick">${units.map(u => `<div class="u"><b>${esc(u)}</b><button class="sm" data-exunit="${esc(u)}">Toggle unit</button></div>${ORDER[sid].filter(n => NODE[n].unit === u).map(n => { const k = exPool(n).length; return `<label class="chk"><input type="checkbox" data-exsel="${n}" ${sel.has(n) ? "checked" : ""}> ${esc(NODE[n].name)} <span class="muted">(${k})</span></label>`; }).join("")}`).join("")}</div>
   <div class="row" style="margin-top:16px"><button class="pri" data-exact="make">Create exam</button></div></div>
   ${past.length ? `<div class="card" style="margin-top:16px"><h2>Your exams</h2><div class="list" style="margin-top:8px">${past.map(e => `<div class="row between"><div><b>${esc(e.name)}</b> <span class="muted">· ${new Date(e.ts).toLocaleDateString(undefined, { day: "numeric", month: "short" })} · ${e.ids.length} questions · ${Math.round(e.time)} of ${e.mins} min</span></div><div class="row"><b>${e.sc}/${e.mx} (${Math.round(e.sc / e.mx * 100)}%)</b><button class="sm" data-exretake="${e.id}">Retake</button></div></div>`).join("")}</div></div>` : ""}`;
}
function exStart(ids, name, mins, topics) {
  startRun(ids, name, "exam", mins * 60e3);
  Object.assign(P, { phase: "sit", exam: { name, mins, topics }, scores: [] });
  P.shown = false; render();
}
function exFinishSit() { P.tsit = runElapsed() / 60e3; P.phase = "mark"; P.i = 0; resetQ(); P.shown = true; render(); }
function vExamDone() {
  const e = P.exam, mx = P.ids.slice(0, P.scores.length).reduce((a, id) => a + QS[id].m, 0), sc = P.scores.reduce((a, b) => a + b, 0), pct = mx ? sc / mx : 0;
  const per = {}; P.ids.forEach((id, i) => { if (i >= P.scores.length) return; const q = QS[id], n = (q.nodes || [q.n]).find(x => e.topics.includes(x)) || q.n; per[n] = per[n] || [0, 0]; per[n][0] += P.scores[i]; per[n][1] += q.m; });
  if (!P.saved) { L.exams = L.exams || []; L.exams.push({ id: Date.now().toString(36), sid: P.sid, ts: Date.now(), name: e.name, ids: P.ids.slice(), topics: e.topics, mins: e.mins, time: P.tsit || 0, sc, mx }); store(); P.saved = true; }
  const rows = Object.entries(per).filter(([n]) => NODE[n]).sort((a, b) => a[1][0] / a[1][1] - b[1][0] / b[1][1]);
  return `<div class="play card"><h1 style="text-align:center">${esc(e.name)}: finished</h1><p class="num" style="font-size:52px;margin:14px 0;text-align:center;color:var(--pen)">${sc}/${mx}</p>
  <p class="muted" style="text-align:center">${Math.round(pct * 100)}% · you took ${Math.round(P.tsit || 0)} of ${e.mins} minutes${P.tsit > e.mins ? " (over time)" : ""}</p>
  <h3 style="margin-top:18px">By topic, weakest first</h3><div class="list" style="margin-top:8px">${rows.map(([n, [a, b]]) => `<div class="row between"><div>${esc(NODE[n].name)}</div><div class="row"><span class="mbar" style="width:120px"><i style="width:${b ? a / b * 100 : 0}%;background:var(--${a / b >= .75 ? "good" : a / b >= .5 ? "warn" : "bad"})"></i></span><b>${a}/${b}</b><button class="sm" data-node="${n}">Practise</button></div></div>`).join("")}</div>
  <div class="row" style="justify-content:center;margin-top:16px"><button class="pri" data-act="close">Done</button><a class="btn" href="#exam" data-act="close">Build another</a>${ST.errors.length ? `<a class="btn" href="#log" data-act="close">Error log</a>` : ""}</div></div>`;
}
function vTestEdit(id) {
  const t = id === "new" ? { id: "new", name: "", s: "math", date: "", nodes: [] } : L.tests.find(x => x.id === id);
  if (!t) return `<div class="empty">Test not found.</div>`;
  const sid = filt.__tsub || t.s, sel = new Set(filt.__tsel || t.nodes);
  filt.__tsub = sid; filt.__tsel = [...sel];
  const units = [...new Set(ORDER[sid].map(n => NODE[n].unit))];
  return `<div class="card"><h1>${id === "new" ? "New test" : "Edit test"}</h1><div class="grid three" style="margin-top:14px">
   <label>Name<input id="tname" value="${esc(t.name)}" placeholder="e.g. Math core test"></label>
   <label>Subject<select id="tsub">${B.subjects.map(s => `<option value="${s.id}" ${s.id === sid ? "selected" : ""}>${esc(s.name)}</option>`).join("")}</select></label>
   <label>Date<input type="date" id="tdate" value="${esc(t.date || "")}"></label></div>
   <div class="row" style="margin-top:14px"><button class="sm" data-tq="all">Select all</button><button class="sm" data-tq="none">Clear</button><button class="sm" data-tq="watched">Watched topics</button>${sid === "math" ? `<button class="sm" data-tq="core">All Core</button>` : ""}<span class="muted" id="tcount">${sel.size} selected</span></div>
   <div class="pick">${units.map(u => `<div class="u"><b>${esc(u)}</b><button class="sm" data-tunit="${esc(u)}">Toggle unit</button></div>${ORDER[sid].filter(n => NODE[n].unit === u).map(n => `<label class="chk"><input type="checkbox" data-tsel="${n}" ${sel.has(n) ? "checked" : ""}> ${esc(NODE[n].name)} <span class="muted">(${NODE[n].qs.length} Q)</span></label>`).join("")}`).join("")}</div>
   <div class="row" style="margin-top:16px"><button class="pri" data-tsave="${t.id}">Save test</button>${id !== "new" ? `<button data-tdel="${t.id}">Delete test</button>` : ""}<a class="btn" href="#tests">Cancel</a></div></div>`;
}

function vReviews() {
  const d = due(), up = Object.entries(ST.q).filter(([k, o]) => o.due && o.due > Date.now()).sort((a, b) => a[1].due - b[1].due).slice(0, 10);
  return `<div class="card"><h1>Reviews</h1><p class="muted">Missed questions come back the next day. Once you get one right, the gap grows: 1 → 3 → 7 → 21 → 60 days.</p>${d.length ? `<button class="pri" data-act="reviews">Start ${d.length} due</button>` : `<div class="empty">Nothing due right now.</div>`}</div>
  ${up.length ? `<div class="card" style="margin-top:16px"><h3>Coming up</h3><div class="list">${up.map(([k, o]) => `<div class="row between"><span>${esc(NODE[QS[k].n].name)}</span><span class="muted">${new Date(o.due).toLocaleDateString()}</span></div>`).join("")}</div></div>` : ""}`;
}
function vLog() {
  const sf = filt.__log || "all", E = ST.errors.filter(e => sf === "all" || e.s === sf).slice().reverse(), cnt = {};
  E.forEach(e => { if (e.c) cnt[e.c] = (cnt[e.c] || 0) + 1; }); const mx = Math.max(1, ...Object.values(cnt)), top = Object.entries(cnt).sort((a, b) => b[1] - a[1])[0];
  return `<div class="card"><h1>Error log</h1><p class="muted">Every partial or missed question, with the exact mark points you lost. The same log is in the "IBQ Attempts" tab of your sheet.</p>
   <div class="row" style="margin:10px 0">${[["all", "All"]].concat(B.subjects.map(s => [s.id, s.name])).map(([k, n]) => `<button class="sm ${sf === k ? "pri" : ""}" data-logf="${k}">${esc(n)}</button>`).join("")}</div>
   ${E.length ? `<div class="grid" style="gap:8px">${CAUSES.map(c => `<div class="cbar"><span>${c}</span><div class="mbar"><i style="width:${(cnt[c] || 0) / mx * 100}%;background:var(--coral)"></i></div><span class="num">${cnt[c] || 0}</span></div>`).join("")}</div>${top ? `<p style="margin:14px 0 0"><b>Biggest leak: ${esc(top[0])}.</b> Fix: ${TIPS[top[0]]}</p>` : ""}` : `<div class="empty">No errors logged yet.</div>`}</div>
  <div class="grid" style="gap:8px;margin-top:16px">${E.slice(0, 150).map(e => { const q = QS[e.q], o = ST.q[e.q], fixed = o && o.r === "f" && o.ts > e.ts, nm = NODE[e.n] ? NODE[e.n].name : e.n;
   return `<div class="lrow"><div class="muted">${new Date(e.ts).toLocaleDateString()}<br>${e.sc}/${e.mx}</div><div><b>${esc(nm)}</b> <span class="tag ${fixed ? "t-pd" : "t-x"}">${fixed ? "Fixed" : esc(e.c || "No cause")}</span>${e.miss ? `<div class="muted">Lost: ${esc(e.miss)}</div>` : ""}${e.note ? `<div class="muted">Note: ${esc(e.note)}</div>` : ""}</div>${q ? `<button class="sm" data-retry="${e.q}">Retry</button>` : `<span class="muted">${esc(e.q.replace(/^pp:/, ""))}</span>`}</div>`; }).join("")}</div>`;
}
function vSettings() {
  return `<div class="card"><h1>Settings</h1>
  <h2 style="margin-top:18px">Connect your Google Sheet</h2><p class="muted">Paste the Web app URL from Apps Script and the key from the script. Results then go straight into your sheet: Confidence, Weak spot, Last reviewed, plus the IBQ Attempts, IBQ Topics and IBQ Tests tabs.</p>
  <div class="grid" style="grid-template-columns:minmax(0,2fr) minmax(0,1fr);margin-top:10px"><label>Web app URL<input id="surl" value="${esc(L.set.url)}" placeholder="https://script.google.com/macros/s/…/exec"></label><label>Key<input id="skey" value="${esc(L.set.key)}"></label></div>
  <div class="row" style="margin-top:10px"><button class="pri" data-act="connect">Save &amp; test connection</button><button data-act="sync">Sync now</button><span class="muted">${{ ok: "Connected", err: "Last sync failed", busy: "Syncing…", off: "Not connected" }[syncState]}</span></div>
  <h2 style="margin-top:26px">Practice rules</h2>
  <div class="grid three" style="margin-top:10px"><label>Daily goal (questions)<select id="sgoal">${[5, 10, 15, 20, 30].map(n => `<option ${n === L.set.goal ? "selected" : ""}>${n}</option>`).join("")}</select></label>
  <label>Topic order<select id="shard"><option value="0" ${!L.set.hard ? "selected" : ""}>Warning only</option><option value="1" ${L.set.hard ? "selected" : ""}>Lock until the previous topic is passed</option></select></label></div>
  <p class="muted">Warning only: you can open any topic. The first topic you haven't passed is tagged Next up, and you get a heads-up if you skip ahead. Lock: you can't start a topic until the one before it is passed.</p>
  <h2 style="margin-top:26px">Backup</h2><div class="row" style="margin-top:8px"><button data-act="export">Download backup</button><label class="btn">Restore backup<input type="file" id="simport" accept=".json" hidden></label><button data-act="reset">Reset all progress</button></div></div>`;
}

/* ---------------- play ---------------- */
function startRun(ids, label, mode, limit) {
  ids = ids.filter(id => QS[id]); if (!ids.length) { toast("Nothing to practise here"); return; }
  P = { ids, i: 0, label, mode: mode || "topic", limit: limit || 0, t0: Date.now(), res: [], sid: Date.now().toString(36) + Math.random().toString(36).slice(2, 5) }; resetQ(); render();
}
/* full screen: the whole practice view, so timer, buttons and markscheme keep working inside it */
function isFull() { return !!(document.fullscreenElement || document.webkitFullscreenElement) || $("view").classList.contains("focus"); }
function toggleFull() {
  const v = $("view");
  if (document.fullscreenElement || document.webkitFullscreenElement) { (document.exitFullscreen || document.webkitExitFullscreen).call(document); return; }
  if (v.classList.contains("focus")) { v.classList.remove("focus"); render(); return; }
  const req = v.requestFullscreen || v.webkitRequestFullscreen;
  if (req) { const r = req.call(v); if (r && r.catch) r.catch(() => { v.classList.add("focus"); render(); }); }
  else { v.classList.add("focus"); render(); }   // iPhone: no fullscreen API, so cover the screen instead
}
document.addEventListener("fullscreenchange", () => render()); document.addEventListener("webkitfullscreenchange", () => render());
function runElapsed() { return Date.now() - P.t0 - (P.pz || 0) - (P.pAt ? Date.now() - P.pAt : 0); }
function canPause() { return P && (P.mode === "mock" || (P.mode === "exam" && P.phase === "sit")); }
function resetQ() { Object.assign(P, { shown: false, ticks: new Set(), step: 0, cause: null, qi: P.i, qs: Date.now() }); }
function nodeRun(nid) {
  const g = gate(nid); if (g && L.set.hard) { toast("Pass " + NODE[g].name + " first"); return; }
  if (g) setTimeout(() => toast("Heads up: " + NODE[g].name + " isn't passed yet"), 50);
  const rank = q => { const o = SQ()[q.id]; return !o ? 0 : o.r !== "f" ? 1 : 2; };
  const qs = NODE[nid].qs.slice().sort((a, b) => rank(a) - rank(b) || a.d - b.d);
  startRun(qs.map(q => q.id), NODE[nid].name, "topic");
}
function mockRun(t) {
  const pool = t.nodes.flatMap(n => NODE[n] ? NODE[n].qs : []).filter(q => q.m <= 8);
  const w = q => { const s = nodeStat(q.n); return (s.tried ? 1 - s.acc : 0.6) + Math.random() * 0.5; };
  pool.sort((a, b) => w(b) - w(a)); const pick = []; let marks = 0;
  for (const q of pool) { if (marks >= 40) break; if (pick.filter(x => x.n === q.n).length) continue; pick.push(q); marks += q.m; }
  startRun(pick.map(q => q.id), "Mock: " + t.name, "mock", pick.reduce((a, q) => a + q.m * MPM[q.s], 0) * 60e3);
}
function curScore() { const q = QS[P.ids[P.i]]; return q.pts ? q.pts.reduce((a, p, i) => a + (P.ticks.has(i) ? p.v : 0), 0) : P.step; }
function vPlay() {
  if (P.pAt) { const left = P.limit - runElapsed(), a = Math.abs(left);
    return `<div class="play card" style="text-align:center"><div class="muted">${esc(P.label)} · question ${P.i + 1} of ${P.ids.length}</div><h1 style="margin-top:8px">Paused</h1>
    <p class="num" style="font-size:44px;margin:12px 0">${left < 0 ? "+" : ""}${Math.floor(a / 60e3)}:${String(Math.floor(a / 1e3) % 60).padStart(2, "0")}</p><p class="muted">${left < 0 ? "over time" : "left"}. The clock is stopped and the questions are hidden until you resume.</p>
    <div class="row" style="justify-content:center;margin-top:12px"><button class="pri" data-act="resume">Resume</button></div></div>`; }
  if (P.mode === "exam" && P.phase === "mark" && P.i >= P.ids.length) return vExamDone();
  if (P.i >= P.ids.length) return vDone();
  const q = QS[P.ids[P.i]], n = NODE[q.n], o = ST.q[q.id], sc = curScore();
  const ms = q.ib ? `${q.ib.fix ? `<div class="warn" style="margin-bottom:8px">${esc(q.ib.fix)}</div>` : ""}${q.ib.mc ? `<div class="pdfv" id="pdfm"></div>` : `<div class="warn">No markscheme was provided for this paper. Mark it with your teacher's solutions.</div>`}<div class="row" style="margin-top:12px"><span class="muted">Marks you earned:</span><button class="sm" data-step="${Math.max(0, P.step - 1)}">−</button><input type="number" id="ibstep" min="0" max="${q.m}" value="${P.step}" style="width:90px"><button class="sm" data-step="${Math.min(q.m, P.step + 1)}">+</button><button class="sm" data-step="${q.m}">Full marks</button></div>` : q.pts ? q.pts.map((p, i) => `<label class="pt ${P.ticks.has(i) ? "" : "miss"}"><input type="checkbox" data-tick="${i}" ${P.ticks.has(i) ? "checked" : ""}><b>${esc(p.k)}</b><span>${esc(p.t)}</span></label>`).join("")
    : `<div>${q.a}</div><div class="row" style="margin-top:12px"><span class="muted">Marks you earned:</span>${Array.from({ length: q.m + 1 }, (_, k) => `<button class="sm ${P.step === k ? "pri" : ""}" data-step="${k}">${k}</button>`).join("")}</div>`;
  return `<div class="play"><div class="row between"><div><div class="muted">${esc(P.label)}${P.mode === "exam" ? (P.phase === "sit" ? " · sitting" : " · marking") : ""} · ${P.i + 1} of ${P.ids.length}</div><h2 style="margin-top:4px">${esc(n.name)}</h2></div><div class="row"><div class="timer" id="tm"></div>${canPause() ? `<button class="sm" data-act="pause">Pause</button>` : ""}</div></div>
  <div class="dots" style="margin:10px 0">${P.ids.map((_, k) => `<i class="${k < P.i ? P.res[k] : k === P.i ? "cur" : ""}"></i>`).join("")}</div>
  <div class="chips" style="margin-bottom:12px"><span class="chip" style="color:var(--${SUB[q.s].color});border-color:var(--${SUB[q.s].color})">${esc(SUB[q.s].name)}</span><span class="chip">${esc(q.p)}</span><span class="chip">${q.m} mark${q.m > 1 ? "s" : ""}</span><span class="chip">${pips(q.d)}</span><span class="chip">~${Math.max(1, Math.round(q.m * MPM[q.s]))} min</span>${o ? `<span class="chip">Last: ${o.sc}/${o.mx}</span>` : ""}</div>
  ${q.ib ? `<div class="card qbody"><div class="row between" style="margin-bottom:8px"><div class="muted">${esc(q.ib.label)} · Question ${q.ib.q}${q.ib.L ? `(${q.ib.L})` : ""} · ${q.m} mark${q.m > 1 ? "s" : ""} · ${esc(q.ib.title)}</div><button class="sm" data-act="fs">${isFull() ? "Exit full screen" : "⛶ Full screen"}</button></div>${PAPER[q.ib.paper].ctx ? `<details class="ctxd" id="ctxd" ${P.ctxOpen ? "open" : ""}><summary>📄 ${PAPER[q.ib.paper].ctx.case ? "Case study" : "The case"} (the questions refer to it)</summary><div class="pdfv" id="pdfctx"></div></details>` : ""}${q.ib.stem ? `<div class="pdfv" id="pdfstem"></div>${q.ib.prev.length ? `<button class="sm" data-act="prev" style="margin:2px 0 10px">${P.prev === q.id ? "Hide" : "Show"} earlier parts ${q.ib.L === "b" ? "(a)" : "(a)–(" + String.fromCharCode(q.ib.L.charCodeAt(0) - 1) + ")"}</button>${P.prev === q.id ? `<div class="pdfv dim" id="pdfprev"></div>` : ""}` : ""}<div class="pdfsep">Part (${q.ib.L})</div>` : ""}<div class="pdfv" id="pdfq"></div></div>` : `<div class="card qbody">${q.q}</div>`}
  ${P.mode === "exam" && P.phase === "sit" ? `<p class="muted">Exam conditions: answer on paper, no markscheme yet. Move freely between questions.</p><div class="row"><button data-exact="prevq" ${P.i ? "" : "disabled"}>← Previous</button>${P.i < P.ids.length - 1 ? `<button class="pri" data-exact="nextq">Next →</button>` : ""}<button ${P.i === P.ids.length - 1 ? `class="pri"` : ""} data-exact="finish">Finish &amp; mark</button><button data-exact="quitexam">Quit exam</button></div>`
  : !P.shown ? `<p class="muted">Answer on paper first, like in the exam. Then mark yourself honestly.</p><div class="row"><button class="pri" data-act="show">Show markscheme</button><button data-act="skip">Skip</button><button data-act="quit">End run</button></div>`
  : `${(() => { const w = L.attempts.filter(a => a.q === q.id && a.sc < a.mx).pop(); return w ? `<div class="warn" style="margin-bottom:10px">Last time: ${w.sc}/${w.mx}, ${esc(w.c || "no cause")}${w.note ? ": " + esc(w.note) : ""}${w.miss ? `. Missing: ${esc(w.miss)}` : ""}</div>` : ""; })()}<div class="ms"><div class="row between"><h3>Markscheme${q.pts ? ": tick every mark you earned" : ""}</h3><span class="score">${sc}/${q.m}</span></div>${q.pts ? `<div class="row" style="margin:6px 0"><button class="sm" data-act="allpts">All correct</button><button class="sm" data-act="nopts">None</button></div>` : ""}${ms}</div>
    ${sc < q.m ? `<p style="margin:14px 0 0;font-weight:600">Why did you lose ${q.m - sc === 1 ? "that mark" : "those marks"}?</p><div class="causes">${CAUSES.map(c => `<button data-cause="${esc(c)}" class="${P.cause === c ? "on" : ""}">${c}</button>`).join("")}</div><textarea id="note" placeholder="Optional: the rule you missed, in one line"></textarea>` : ""}
    <div class="row" style="margin-top:14px"><button class="pri" data-act="save">${sc < q.m && !P.cause ? "Pick a cause to save" : "Save & next"}</button></div>`}</div>`;
}
function vDone() {
  const f = P.res.filter(r => r === "f").length, el = runElapsed() / 60e3;
  return `<div class="play card" style="text-align:center"><h1>${P.mode === "mock" ? "Mock finished" : "Run complete"}</h1><p class="num" style="font-size:52px;margin:14px 0;color:var(--pen)">${f}/${P.res.length}</p>
  <p class="muted">full marks · ${el.toFixed(1)} min${P.limit ? ` (time limit ${(P.limit / 60e3).toFixed(0)} min)` : ""}</p><div class="dots" style="justify-content:center;margin:12px 0">${P.res.map(r => `<i class="${r}"></i>`).join("")}</div>
  <div class="row" style="justify-content:center"><button class="pri" data-act="close">Done</button>${ST.errors.length ? `<a class="btn" href="#log" data-act="close">Error log</a>` : ""}</div></div>`;
}
function saveAnswer() {
  const q = QS[P.ids[P.i]], sc = curScore();
  if (sc < q.m && !P.cause) { toast("Pick why you lost marks first"); return; }
  const miss = q.pts ? q.pts.filter((p, i) => !P.ticks.has(i)).map(p => `${p.k} ${p.t}`).join("; ") : "";
  const a = { id: Date.now().toString(36) + Math.random().toString(36).slice(2, 6), ts: Date.now(), q: q.id, s: q.s, n: q.n, sc, mx: q.m, miss, c: sc < q.m ? P.cause : "", note: ($("note") ? $("note").value : "").slice(0, 200), mode: P.mode };
  const before = lvlOf(ST.xp), stBefore = nodeStat(q.n).st;
  a.sess = P.sid; L.attempts.push(a); L.pending.push(a); sessAdd(a); store(); derive();
  const after = lvlOf(ST.xp), stAfter = nodeStat(q.n).st;
  P.res.push(sc >= q.m ? "f" : sc > 0 ? "p" : "m"); if (P.scores) P.scores.push(sc); P.i++; resetQ(); if (P.mode === "exam") P.shown = true;
  if (stAfter !== stBefore && (stAfter === "pd" || stAfter === "m")) toast(`${NODE[q.n].name}: ${STATUS[stAfter][0]}!`);
  else if (after > before) toast(`Level up! Lv ${after}: ${titleOf(after)}`);
  else toast(sc >= q.m ? "Full marks" : `${sc}/${q.m} logged`);
  queuePush([q.n]); render();
}
function logPastPaper(nid) {
  modal("Log a past-paper question", `<span style="display:grid;gap:10px;margin-top:8px"><span>${esc(NODE[nid].name)}</span>
   <label>Reference<input id="ppref" placeholder="e.g. May 2024 TZ2 P1 Q6"></label><span class="row"><label style="flex:1">Marks earned<input id="ppsc" type="number" min="0" value="0"></label><label style="flex:1">Out of<input id="ppmx" type="number" min="1" value="6"></label></span>
   <label>Cause (if you lost marks)<select id="ppc"><option value="">—</option>${CAUSES.map(c => `<option>${c}</option>`).join("")}</select></label><label>What you got wrong<input id="ppnote" placeholder="the mark you lost"></label></span>`, "Log it", () => {
    const ref = $("ppref").value.trim(), sc = +$("ppsc").value, mx = +$("ppmx").value;
    if (!ref || !(mx > 0) || sc < 0 || sc > mx) { toast("Check the reference and marks"); return false; }
    const a = { id: Date.now().toString(36) + "pp", ts: Date.now(), q: "pp:" + ref, s: NODE[nid].s, n: nid, sc, mx, miss: $("ppnote").value.slice(0, 200), c: sc < mx ? $("ppc").value : "", note: "", mode: "pastpaper" };
    L.attempts.push(a); L.pending.push(a); store(); derive(); queuePush([nid]); toast("Past-paper question logged"); render();
  });
}

/* ---------------- render ---------------- */
let GOTO = null;
function render() {
  hud(); const v = $("view"), r = route;
  v.innerHTML = P ? vPlay() : r === "home" ? vHome() : r.startsWith("s-") && SUB[r.slice(2)] ? vSubject(r.slice(2)) : r === "tests" ? vTests() : r === "exam" ? vExam() : r.startsWith("te-") ? vTestEdit(r.slice(3)) : r.startsWith("t-") ? vTest(r.slice(2)) : r === "papers" ? vPapers() : r === "reviews" ? vReviews() : r === "log" ? vLog() : r === "history" ? vHistory() : r === "settings" ? vSettings() : vHome();
  if (!P && r.startsWith("s-") && SUB[r.slice(2)]) { applySearch(r.slice(2));
    if (GOTO) { const el = $("n-" + GOTO); GOTO = null; if (el) { el.scrollIntoView({ block: "center" }); el.classList.add("flash"); setTimeout(() => el.classList.remove("flash"), 2200); } } }
  clearInterval(tick);
  if (P && P.i < P.ids.length && QS[P.ids[P.i]].ib) { const b = QS[P.ids[P.i]].ib; if (b.stem) showCrops("pdfstem", b.paper, "q", b.stem); if (P.prev === P.ids[P.i] && b.prev.length) showCrops("pdfprev", b.paper, "q", b.prev); showCrops("pdfq", b.paper, "q", b.qc); if (P.shown && b.mc) showCrops("pdfm", b.paper, "ms", b.mc); if (P.ctxOpen) showCtx(b.paper); }
  if (P && P.i < P.ids.length) {
    const q = QS[P.ids[P.i]], cd = P.mode === "mock" || (P.mode === "exam" && P.phase === "sit"), lim = cd ? P.limit : q.m * MPM[q.s] * 60e3;
    const upd = () => { const el = $("tm"); if (!el) { clearInterval(tick); return; } if (P.mode === "exam" && P.phase === "mark") { el.textContent = ""; return; }
      if (P.pAt) return;
      const s = cd ? runElapsed() : Date.now() - P.qs, left = cd ? lim - s : s, a = Math.abs(left);
      el.textContent = (cd && left < 0 ? "+" : "") + `${Math.floor(a / 60e3)}:${String(Math.floor(a / 1e3) % 60).padStart(2, "0")}`; el.classList.toggle("over", cd ? left < 0 : s > lim); };
    upd(); tick = setInterval(upd, 1000);
  }
  const vk = r + "|" + (P ? P.label + ":" + P.i : ""); if (vk !== lastView) { lastView = vk; window.scrollTo({ top: 0 }); }
}
let lastView = "";
function go(h) { P = null; if (location.hash.slice(1) !== h) location.hash = h; else { route = h; render(); } }

/* ---------------- events ---------------- */
document.addEventListener("click", e => {
  const el = e.target.closest("[data-bsyl],[data-hidecore],[data-goto],[data-uopen],[data-act],[data-ibnode],[data-ibq],[data-fullpaper],[data-node],[data-pp],[data-filt],[data-retry],[data-cause],[data-step],[data-mock],[data-alltest],[data-tq],[data-tunit],[data-tsave],[data-tdel],[data-tfresh],[data-logf],[data-exact],[data-exq],[data-exunit],[data-exretake],[data-hact],[data-hs],[data-hsub],[data-exretake-s],[data-hdel],[data-tknow]");
  if (!el) return; const d = el.dataset;
  const curT = route.startsWith("t-") ? L.tests.find(x => x.id === route.slice(2)) : null;
  if (d.node) { e.preventDefault(); return curT ? inTest(curT, () => nodeRun(d.node)) : nodeRun(d.node); }
  if (d.ibnode) return curT ? inTest(curT, () => ibRun(d.ibnode)) : ibRun(d.ibnode);
  if (d.ibq) return startRun([d.ibq], "Real IB question", "topic");
  if (d.fullpaper) { const p = PAPER[d.fullpaper]; return startRun(p.qs.map(x => `ib:${p.id}:${x.n}`), p.label + " (full paper)", "mock", p.mins * 60e3); }
  if (d.pp) return logPastPaper(d.pp);
  if (d.filt) { const [s, k] = d.filt.split(":"); filt[s] = k; return render(); }
  if (d.bsyl) { BSYL = d.bsyl; try { localStorage.setItem("ibq_bsyl", BSYL); } catch (x) {} if (route === "exam") EX.draft = null; return render(); }
  if (d.hidecore) { HIDECORE = !HIDECORE; try { localStorage.setItem("ibq_hidecore", HIDECORE ? "1" : "0"); } catch (x) {} return render(); }
  if (d.goto) { e.preventDefault(); const n = NODE[d.goto]; SQT[n.s] = ""; filt[n.s] = "all"; if (n.s === "math" && n.core) HIDECORE = false; GOTO = d.goto; location.hash = "#s-" + n.s; if (route === "s-" + n.s) { render(); } return; }
  if (d.logf) { filt.__log = d.logf; return render(); }
  if (d.retry) return startRun([d.retry], "Retry", "retry");
  if (d.cause) { const n = $("note") ? $("note").value : ""; P.cause = d.cause; render(); if ($("note")) $("note").value = n; return; }
  if (d.step) { P.step = +d.step; return render(); }
  if (d.mock) { const t = L.tests.find(x => x.id === d.mock); return t && inTest(t, () => mockRun(t)); }
  if (d.alltest) { const t = L.tests.find(x => x.id === d.alltest); if (!t) return; return inTest(t, () => { const plan = t.nodes.filter(n => NODE[n] && NODE[n].qs.length && !nodeStat(n).passed).sort((a, b) => nodeStat(a).acc - nodeStat(b).acc); return plan[0] ? nodeRun(plan[0]) : toast("Every topic in this test is passed"); }); }
  if (d.tfresh) { const t = L.tests.find(x => x.id === d.tfresh); if (!t) return;
    const doIt = () => { t.since = Date.now(); t.ticks = {}; t.upd = Date.now(); L.testsDirty = true; store(); queuePush(); render(); toast("Fresh start: every topic in this test is unticked"); };
    return t.since ? modal("Start this test over?", "All ticks and scores for this test go back to zero. Your normal progress, your attempts and your sheet stay as they are.", "Start over", doIt) : doIt(); }
  if (d.tq) { const sid = filt.__tsub; let sel = []; if (d.tq === "all") sel = ORDER[sid].slice(); if (d.tq === "core") sel = ORDER[sid].filter(n => NODE[n].core); if (d.tq === "watched") sel = ORDER[sid].filter(n => nodeStat(n).watchedN > 0); keepTestFields(); filt.__tsel = sel; return render(); }
  if (d.uopen) { const [sid, v] = d.uopen.split(":"); for (const u of new Set(ORDER[sid].map(n => NODE[n].unit))) UOPEN[sid + "|" + u] = v === "1"; saveOpen(); return render(); }
  if (d.tunit) { const ns = ORDER[filt.__tsub].filter(n => NODE[n].unit === d.tunit), sel = new Set(filt.__tsel), all = ns.every(n => sel.has(n)); ns.forEach(n => all ? sel.delete(n) : sel.add(n)); keepTestFields(); filt.__tsel = [...sel]; return render(); }
  if (d.tsave) { const name = $("tname").value.trim() || "Untitled test", sel = filt.__tsel || []; if (!sel.length) return toast("Select at least one topic");
    let t = L.tests.find(x => x.id === d.tsave); if (!t) { t = { id: Date.now().toString(36), since: Date.now(), ticks: {} }; L.tests.push(t); }
    Object.assign(t, { name, s: filt.__tsub, date: $("tdate").value, nodes: sel, upd: Date.now() }); L.testsDirty = true; store(); queuePush(); delete filt.__tsel; delete filt.__tsub; delete filt.__tf; return go("t-" + t.id); }
  if (d.tdel) return modal("Delete this test?", "Your progress on the topics stays. Only the test is removed.", "Delete", () => { L.tests = L.tests.filter(x => x.id !== d.tdel); L.testsDirty = true; store(); queuePush(); go("tests"); });
  if (d.tknow) { const [tid, nid] = d.tknow.split("|"), t = L.tests.find(x => x.id === tid); if (!t) return; t.known = t.known || {};
    if (t.known[nid]) delete t.known[nid]; else t.known[nid] = Date.now(); t.upd = Date.now(); L.testsDirty = true; store(); queuePush(); render(); return; }
  if (d.hact === "manual") return logManual();
  if (d.hact === "retest") return retestRun(filt.__hsub && filt.__hsub !== "all" ? filt.__hsub : null);
  if (d.hs) { filt.__hs = d.hs; return render(); }
  if (d.hdel) { const S = (L.sessions || []).find(x => x.id === d.hdel); if (!S) return; const n = (S.att || []).length;
    return modal("Delete this from History?", `<span style="display:grid;gap:10px;margin-top:6px"><span>${esc(S.name)} · ${new Date(S.ts).toLocaleDateString()} · ${S.sc}/${S.mx}</span>${n ? `<label class="chk"><input type="checkbox" id="hdelatt"> Also remove its ${n} answer${n > 1 ? "s" : ""} from my topic progress, XP and retest list</label><span class="muted">Leave this unticked to keep the practice counting. Answers already sent to your Google Sheet stay there either way.</span>` : ""}</span>`, "Delete", () => {
      const also = $("hdelatt") && $("hdelatt").checked, ids = new Set(S.att || []);
      L.sessions = L.sessions.filter(x => x.id !== S.id); L.exams = (L.exams || []).filter(e => e.sid !== S.id && "x" + e.id !== S.id);
      if (also && ids.size) { L.attempts = L.attempts.filter(a => !ids.has(a.id)); L.pending = L.pending.filter(a => !ids.has(a.id)); derive(); }
      store(); toast("Deleted"); render(); }); }
  if (d.hsub) { filt.__hsub = d.hsub; return render(); }
  if (d.exretakeS) { const S = (L.sessions || []).find(x => x.id === d.exretakeS); if (S) exStart(S.ids.filter(id => QS[id]), S.name, S.mins || 60, S.topics || []); return; }
  if (d.exq && d.exfrom) { const t = L.tests.find(x => x.id === d.exq.slice(2)); if (t) { EX.sub = t.s; EX.src = IBSUB(t.s) ? "ib" : "practice"; EX.sel = t.nodes.filter(n => !(t.known || {})[n]); EX.name = t.name + " mock"; EX.draft = null; } return go("exam"); }
  if (d.exq) { exKeep(); const ord = ORDER[EX.sub]; if (d.exq === "all") EX.sel = ord.slice(); else if (d.exq === "none") EX.sel = []; else if (d.exq === "core") EX.sel = ord.filter(n => NODE[n].core); else { const t = L.tests.find(x => x.id === d.exq.slice(2)); if (t) { EX.sel = t.nodes.filter(n => !(t.known || {})[n]); if (!EX.name) EX.name = t.name + " mock"; } } return render(); }
  if (d.exunit) { exKeep(); const ns = ORDER[EX.sub].filter(n => NODE[n].unit === d.exunit), sel = new Set(EX.sel), all = ns.every(n => sel.has(n)); ns.forEach(n => all ? sel.delete(n) : sel.add(n)); EX.sel = [...sel]; return render(); }
  if (d.exretake) { const e = (L.exams || []).find(x => x.id === d.exretake); if (e) exStart(e.ids.filter(id => QS[id]), e.name, e.mins, e.topics); return; }
  if (d.exact) {
    const x = d.exact;
    if (x === "make") { exKeep(); EX.shown = []; if (!EX.sel.length) return toast("Pick at least one topic"); exBuild(); if (!EX.draft.ids.length) { EX.draft = null; return toast(EX.src === "ib" ? "No real IB questions for these topics in the papers loaded here" : "No questions for these topics yet"); } return render(); }
    if (x === "shuffle") { EX.shown = (EX.shown || []).concat(EX.draft ? EX.draft.ids : []); exBuild(EX.shown); return render(); }
    if (x === "back") { EX.draft = null; return render(); }
    if (x === "start") { const dr = EX.draft; EX.draft = null; return exStart(dr.ids, EX.name || "My exam", dr.mins, dr.topics); }
    if (x === "nextq") { P.i++; resetQ(); return render(); }
    if (x === "prevq") { P.i--; resetQ(); return render(); }
    if (x === "finish") return modal("Finish and start marking?", "You can't go back to answering after this. Each question's markscheme will open so you can mark it.", "Finish & mark", exFinishSit);
    if (x === "quitexam") return modal("Quit this exam?", "Nothing from this exam will be saved.", "Quit", () => { P = null; render(); });
  }
  const a = d.act; if (!a) return;
  if (a === "reviews") return startRun(due(), "Reviews", "review");
  if (a === "prev") { const id = P.ids[P.i]; P.prev = P.prev === id ? null : id; render(); return; }
  if (a === "fs") return toggleFull();
  if (a === "pause") { if (canPause() && !P.pAt) { P.pAt = Date.now(); render(); } return; }
  if (a === "resume") { if (P.pAt) { P.pz = (P.pz || 0) + Date.now() - P.pAt; P.pAt = 0; render(); } return; }
  if (a === "show") { P.shown = true; render(); const m = document.querySelector(".ms"); if (m) m.scrollIntoView({ behavior: "smooth", block: "start" }); return; }
  if (a === "allpts") { QS[P.ids[P.i]].pts.forEach((_, i) => P.ticks.add(i)); return render(); }
  if (a === "nopts") { P.ticks.clear(); return render(); }
  if (a === "skip") { P.ids.splice(P.i, 1); resetQ(); if (!P.res.length && P.i >= P.ids.length) P = null; return render(); }
  if (a === "quit") { if (!P.res.length) P = null; else P.ids = P.ids.slice(0, P.i); return render(); }
  if (a === "save") return saveAnswer();
  if (a === "close") { P = null; if (isFull()) toggleFull(); return render(); }
  if (a === "connect") { L.set.url = $("surl").value.trim(); L.set.key = $("skey").value.trim(); store();
    api("ping", {}, true).then(j => { toast("Connected to " + j.sheet); pull(); }).catch(err => { setSync("err"); toast("Couldn't connect: " + err.message); render(); }); return; }
  if (a === "sync") { queuePush(); return pull(); }
  if (a === "export") { const b = new Blob([JSON.stringify(L)], { type: "application/json" }), u = URL.createObjectURL(b), x = document.createElement("a"); x.href = u; x.download = "ibquest-backup-" + today() + ".json"; x.click(); setTimeout(() => URL.revokeObjectURL(u), 2000); return; }
  if (a === "reset") return modal("Reset all progress?", "This clears the attempts saved in this browser. Rows already in your sheet stay there and come back on the next sync. To start completely fresh, also clear the IBQ Attempts tab.", "Reset", () => { const set = L.set; L = blank(); L.set = set; store(); derive(); render(); });
});
function exKeep() { const g = id => $(id); if (!g("exsub")) return; EX.name = g("exname").value; EX.sub = g("exsub").value; EX.per = +g("exper").value; EX.src = g("exsrc").value; EX.style = g("exstyle").value; EX.mins = g("exmins").value; EX.fresh = g("exfresh").checked; EX.retest = g("exretest").checked; }
function keepTestFields() { const n = $("tname"), d = $("tdate"); if (n) filt.__tf = { name: n.value, date: d.value }; }
document.addEventListener("change", e => {
  const t = e.target;
  if (t.dataset.tick !== undefined) { const i = +t.dataset.tick; t.checked ? P.ticks.add(i) : P.ticks.delete(i); const n = $("note") ? $("note").value : ""; render(); if ($("note")) $("note").value = n; return; }
  if (t.dataset.twatch) { const [tid, ...k] = t.dataset.twatch.split("|"), x = L.tests.find(y => y.id === tid); if (x) { x.ticks = x.ticks || {}; const key = k.join("|"); if (t.checked) x.ticks[key] = Date.now(); else delete x.ticks[key]; x.upd = Date.now(); L.testsDirty = true; store(); queuePush(); render(); } return; }
  if (t.dataset.watch) { const k = t.dataset.watch, [tab, ...rest] = k.split("|"), topic = rest.join("|"); L.watched[k] = t.checked; store(); watchQ.push({ tab, topics: [topic], completed: t.checked }); queuePush(); render(); return; }
  if (t.dataset.exsel) { const sel = new Set(EX.sel); t.checked ? sel.add(t.dataset.exsel) : sel.delete(t.dataset.exsel); EX.sel = [...sel]; $("excount").textContent = sel.size + " selected"; return; }
  if (["exsub", "exsrc", "exstyle", "exper"].includes(t.id)) { exKeep(); if (t.id === "exsub") { EX.sel = []; if (!IBSUB(EX.sub)) EX.src = "practice"; else if (EX.src === "practice") EX.src = "ib"; } return render(); }
  if (t.dataset.tsel) { const sel = new Set(filt.__tsel); t.checked ? sel.add(t.dataset.tsel) : sel.delete(t.dataset.tsel); filt.__tsel = [...sel]; $("tcount").textContent = sel.size + " selected"; return; }
  if (t.dataset.tdate) { const x = L.tests.find(y => y.id === t.dataset.tdate); if (x) { x.date = t.value; x.upd = Date.now(); L.testsDirty = true; store(); queuePush(); render(); } return; }
  if (t.id === "tsub") { keepTestFields(); filt.__tsub = t.value; filt.__tsel = []; return render(); }
  if (t.id === "pdfin" && t.files.length) { const fs = [...t.files]; $("pdfres").textContent = "Reading PDFs…";
    stale().then(old => old ? ($("pdfres").innerHTML = OLDMSG) : importFiles(fs).then(r => { render(); $("pdfres").textContent = r.join("\n"); })); return; }
  if (t.id === "ibstep") { const q = QS[P.ids[P.i]]; P.step = Math.max(0, Math.min(q.m, Math.round(+t.value || 0))); const n = $("note") ? $("note").value : ""; render(); if ($("note")) $("note").value = n; return; }
  if (t.id === "sgoal") { L.set.goal = +t.value; store(); return; }
  if (t.id === "shard") { L.set.hard = t.value === "1"; store(); return; }
  if (t.id === "simport" && t.files[0]) { t.files[0].text().then(s => { const x = JSON.parse(s); if (x.v !== 2) throw 0; L = Object.assign(blank(), x); store(); derive(); toast("Backup restored"); render(); }).catch(() => toast("That file isn't an IB Quest backup")); }
});
addEventListener("hashchange", () => { P = null; route = location.hash.slice(1) || "home"; if (!route.startsWith("te-")) { delete filt.__tsel; delete filt.__tsub; delete filt.__tf; } if (!ST) return; render(); restoreTestFields(); });
function restoreTestFields() { if (filt.__tf && $("tname")) { $("tname").value = filt.__tf.name; $("tdate").value = filt.__tf.date; } }
const _render = render; render = function () { _render(); restoreTestFields(); };

/* ---------------- boot ---------------- */
async function boot() {
  try { B = await (await fetch("bank.json?t=" + Date.now(), { cache: "no-store" })).json(); }
  catch (e) { $("view").innerHTML = `<div class="empty">Couldn't load the question bank. Reload the page.</div>`; return; }
  document.addEventListener("visibilitychange", checkStale); setInterval(checkStale, 10 * 60e3);
  try { }
  catch (e) { $("view").innerHTML = `<div class="empty">Couldn't load the question bank. Reload the page.</div>`; return; }
  for (const s of B.subjects) { SUB[s.id] = s; ORDER[s.id] = []; for (const n of s.nodes) { NODE[n.id] = Object.assign(n, { s: s.id, qs: [], ib: [] }); ORDER[s.id].push(n.id); } }
  for (const q of B.questions) { QS[q.id] = q; NODE[q.n].qs.push(q); }
  // A real IB item is listed under each of its topics, except that a Core topic only gets items that need nothing beyond Core,
  // so (say) a volume question that needs differentiation never shows up under "Volume and surface area".
  for (const sb of B.subjects) for (const n of sb.nodes) for (const g of n.groups || []) GRP[g.id] = { id: g.id, name: g.name, node: n.id, ib: [] };
  const ibFile = (q, ns, sub) => { (sub || []).forEach(g => GRP[g] && !GRP[g].ib.includes(q) && GRP[g].ib.push(q)); const allCore = ns.every(n => NODE[n] && NODE[n].core); ns.forEach(n => NODE[n] && (!NODE[n].core || allCore) && NODE[n].ib.push(q)); };
  for (const c of B.cases || []) CASE[c.id] = c;
  for (const p of B.papers || []) {
    PAPER[p.id] = p; const pp = p.id.includes("P3") ? "P3" : p.id.includes("P1") ? "P1" : "P2";
    for (const x of p.qs) {
      QS[`ib:${p.id}:${x.n}`] = { id: `ib:${p.id}:${x.n}`, n: x.nodes[0], nodes: x.nodes, s: p.subject || "math", p: pp, m: x.m, d: pp === "P1" ? 2 : 3, ib: { paper: p.id, q: x.n, L: "", fix: x.fix, qc: x.full, mc: p.hasMs ? x.msall : null, stem: null, prev: [], title: x.title, label: p.label } };
      if (!x.parts.length) ibFile(QS[`ib:${p.id}:${x.n}`], x.nodes, x.sub);
      let prev = [];
      for (const pt of x.parts) {
        const id = `ib:${p.id}:${x.n}${pt.L}`;
        const q = { id, n: pt.nodes[0], nodes: pt.nodes, s: p.subject || "math", p: pp, m: pt.m, d: pp === "P3" ? 3 : pp === "P1" ? 1 : 2, ib: { paper: p.id, q: x.n, L: pt.L, fix: pt.fix || x.fix, qc: pt.q, mc: p.hasMs ? (pt.ms || x.msall) : null, stem: x.stem, prev: prev.slice(), title: x.title, label: p.label } };
        QS[id] = q; ibFile(q, pt.nodes, pt.sub); prev = prev.concat(pt.q);
      }
    }
  }
  // items whose main topic is this one come first; ones that only touch it come after
  for (const id in NODE) { const ib = NODE[id].ib; const main = ib.filter(q => q.n === id); NODE[id].ib = main.concat(ib.filter(q => q.n !== id)); }
  try { (await IDB.keys()).forEach(k => HAVE.add(k)); } catch (e) {}
  L = load(); migrateTests();
  L.sessions = L.sessions || [];
  for (const e of L.exams || []) if (!e.sid && !L.sessions.some(x => x.id === "x" + e.id)) L.sessions.push({ id: "x" + e.id, ts: e.ts, name: e.name, type: "exam", s: "math", att: [], sc: e.sc, mx: e.mx, time: e.time, mins: e.mins, ids: e.ids, topics: e.topics });
  if (!L.tests.length && !L.seeded) { L.tests = B.presets.map(p => ({ id: p.id, name: p.name, s: p.subject, date: "", nodes: p.nodes.slice(), upd: Date.now() })); L.seeded = true; L.testsDirty = true; store(); }
  derive(); route = location.hash.slice(1) || "home"; render(); setSync(L.set.url ? "busy" : "off"); pull();
}
boot();
})();
