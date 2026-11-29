// Live DAG viewer client: reads /api/state on SSE /api/events notifications
// (and every minute while visible for durations/load), requests Sugiyama layouts
// from /api/layout, and renders the nested Russian-doll DAG with arrowheads,
// hover/click dependency-cone highlighting, search, status/doll filters, and a
// live activity queue sidebar.

interface Sub { name: string; role: string; lastAt: number; text: string }
type NodeState = "unstarted" | "active" | "verifying" | "done" | "waiting" | "blocked";
interface Node {
  id: string; level: number; title: string; cleanTitle: string; short: string;
  doll: string; owner: string; files: string[]; size: string; hard: boolean;
  needs: string[]; dependents: string[]; planned: boolean; state: NodeState; ready: boolean;
  pushed: boolean; awaitingBatch: boolean; startedAt: number | null; lastAt: number | null;
  runtimeMs: number | null; retries: number; rejections: number; role: string; attempt: string;
  lastText: string; logLines: number; lastTests: string; subs: Sub[]; note: string; questions?: string[];
}
interface DollSummary {
  id: string; name: string; total: number; done: number; verifying: number;
  active: number; ready: number; blocked: number;
}
interface GraphSummary {
  total: number; done: number; verifying: number; active: number; ready: number;
  waiting: number; deferred: number; blocked: number; wave: string; dolls: DollSummary[];
}
interface LogLine { at: number; time: string; label: string; text: string }
interface State {
  now: number; summary?: GraphSummary; nodes: Node[]; log: LogLine[];
  problems?: string[];
  machine: { load: string; landing: string; origin: string | null; main: string | null; ahead: number };
}
interface Point { x: number; y: number }
interface BoxRect { x: number; y: number; w: number; h: number }
interface Layout {
  key: string; w: number; h: number;
  boxes: Record<string, BoxRect>;
  edges: { from: string; to: string; points: Point[] }[];
}

const TICK_MS = 60_000;
const CARD_W = 236;
const CARD_H = 68;
const CARD_LIVE_W = 248;
const CARD_LIVE_H = 72;
const WIDE = 330;
const SVG_NS = "http://www.w3.org/2000/svg";

const STATE_LABELS: Record<string, string> = {
  done: "Done",
  verifying: "Verifying",
  active: "Active",
  ready: "Ready",
  unstarted: "Waiting",
  waiting: "Deferred",
  blocked: "Blocked",
};

function el<K extends keyof HTMLElementTagNameMap>(tag: K, cls = "", text = ""): HTMLElementTagNameMap[K] {
  const e = document.createElement(tag);
  if (cls) e.className = cls;
  if (text) e.textContent = text;
  return e;
}

function svgEl<K extends keyof SVGElementTagNameMap>(tag: K, attrs: Record<string, string> = {}): SVGElementTagNameMap[K] {
  const e = document.createElementNS(SVG_NS, tag);
  for (const [k, v] of Object.entries(attrs)) e.setAttribute(k, v);
  return e;
}

function duration(ms: number | null): string {
  if (ms === null) return "–";
  const s = Math.max(0, Math.floor(ms / 1000));
  const h = Math.floor(s / 3600);
  const m = Math.floor((s % 3600) / 60);
  if (h > 0) return `${h}h ${String(m).padStart(2, "0")}m`;
  if (m > 0) return `${m}m ${String(s % 60).padStart(2, "0")}s`;
  return `${s}s`;
}

function effectiveStatus(n: Node): string {
  return n.state === "unstarted" && n.ready ? "ready" : n.state;
}

function hasTelemetry(n: Node): boolean {
  return n.state === "active" && (n.startedAt !== null || n.logLines > 0 || n.subs.length > 0);
}

function sizeOf(n: Node): { w: number; h: number } {
  if (hasTelemetry(n)) return { w: WIDE, h: 126 + n.subs.length * 21 };
  if (n.state === "active" || n.state === "verifying") return { w: CARD_LIVE_W, h: CARD_LIVE_H };
  return { w: CARD_W, h: CARD_H };
}

// Header layout: top bar + Russian-doll ribbon & clickable status filters.
const top = el("header");
const rowMain = el("div", "hdr-row hdr-main");
const brand = el("div", "brand");
const title = el("h1", "", "Zed plan");
const waveBadge = el("span", "wave-badge");
brand.append(title, waveBadge);

const progressWrap = el("div", "progress-wrap");
const progressBar = el("div", "progress-bar");
const progressText = el("span", "progress-text");
progressWrap.append(progressBar, progressText);

const counts = el("div", "counts");
const machine = el("div", "machine");

const search = el("input");
search.type = "search";
search.placeholder = "Find id, title, owner, crate…";
search.setAttribute("aria-label", "Find a node");

const tools = el("div", "tools");
function button(label: string, help: string, act: () => void): HTMLButtonElement {
  const b = el("button", "", label);
  b.title = help;
  b.addEventListener("click", act);
  tools.append(b);
  return b;
}

rowMain.append(brand, progressWrap, counts, search, tools, machine);

const rowFilters = el("div", "hdr-row hdr-filters");
const dollBar = el("div", "doll-bar");
const legend = el("div", "legend");
const legendButtons = new Map<string, HTMLButtonElement>();
for (const [key, cls, label] of [
  ["done", "done", "● Done"],
  ["verifying", "verifying", "◈ Verifying"],
  ["active", "active", "◐ Active"],
  ["ready", "ready", "○ Ready"],
  ["unstarted", "unstarted", "○ Waiting"],
  ["waiting", "waiting", "◌ Deferred"],
  ["blocked", "blocked", "◌ Blocked"],
]) {
  const b = el("button", `chip ${cls}`, label);
  b.type = "button";
  b.title = `Filter by ${label.slice(2)}`;
  b.addEventListener("click", () => toggleStatusFilter(key));
  legendButtons.set(key, b);
  legend.append(b);
}
rowFilters.append(dollBar, legend);
top.append(rowMain, rowFilters);

const stage = el("main");
const world = el("div", "world");
const svg = document.createElementNS(SVG_NS, "svg");
const bandLayer = svgEl("g", { class: "bands" });
const edgeLayer = svgEl("g", { class: "edges" });
const nodeLayer = el("div", "nodes");
world.append(svg, nodeLayer);
stage.append(world);

const side = el("aside");
const detail = el("section", "detail");
const queueBox = el("section", "log");
side.append(detail, queueBox);
document.body.append(top, stage, side);

let current: State | null = null;
let nodeById = new Map<string, Node>();
let selected: string | null = null;
let hovered: string | null = null;
let statusFilter: string | null = null;
let dollFilter: string | null = null;

let freshBody = "";
let drawnKey = "";
let layoutNote = "";
let positions = new Map<string, BoxRect>();
let extent = { w: 1, h: 1 };
const view = { x: 0, y: 0, k: 1 };
let placed = false;
const cards = new Map<string, HTMLElement>();
const filledFrom = new Map<string, string>();
let lastLayout: Layout | null = null;

function applyView(): void {
  world.style.transform = `translate(${view.x}px,${view.y}px) scale(${view.k})`;
}

function fit(ids?: string[], maxZoom = 1.15): void {
  const list = ids && ids.length > 0 ? ids : [...positions.keys()];
  const boxes = list.flatMap((id) => {
    const p = positions.get(id);
    return p ? [p] : [];
  });
  if (boxes.length === 0) return;
  const x0 = Math.min(...boxes.map((b) => b.x - b.w / 2));
  const x1 = Math.max(...boxes.map((b) => b.x + b.w / 2));
  const y0 = Math.min(...boxes.map((b) => b.y - b.h / 2));
  const y1 = Math.max(...boxes.map((b) => b.y + b.h / 2));
  const r = stage.getBoundingClientRect();
  const pad = 48;
  view.k = Math.min(maxZoom, (r.width - pad * 2) / Math.max(1, x1 - x0), (r.height - pad * 2) / Math.max(1, y1 - y0));
  view.x = (r.width - (x1 + x0) * view.k) / 2;
  view.y = (r.height - (y1 + y0) * view.k) / 2;
  applyView();
}

function zoomAt(cx: number, cy: number, factor: number): void {
  const k = Math.max(0.08, Math.min(3.5, view.k * factor));
  view.x = cx - ((cx - view.x) / view.k) * k;
  view.y = cy - ((cy - view.y) / view.k) * k;
  view.k = k;
  applyView();
}

stage.addEventListener("wheel", (ev) => {
  ev.preventDefault();
  const r = stage.getBoundingClientRect();
  zoomAt(ev.clientX - r.left, ev.clientY - r.top, Math.exp(-ev.deltaY * 0.0015));
}, { passive: false });

let drag: { x: number; y: number } | null = null;
stage.addEventListener("pointerdown", (ev) => {
  drag = { x: ev.clientX, y: ev.clientY };
  stage.setPointerCapture(ev.pointerId);
});
stage.addEventListener("pointermove", (ev) => {
  if (!drag) return;
  view.x += ev.clientX - drag.x;
  view.y += ev.clientY - drag.y;
  drag = { x: ev.clientX, y: ev.clientY };
  applyView();
});
stage.addEventListener("pointerup", (ev) => {
  const d = drag;
  drag = null;
  const near = d !== null && Math.abs(ev.clientX - d.x) < 3 && Math.abs(ev.clientY - d.y) < 3;
  stage.releasePointerCapture(ev.pointerId);
  if (!near) return;
  const hit = document.elementsFromPoint(ev.clientX, ev.clientY)
    .find((e) => e instanceof HTMLElement && e.dataset.id) as HTMLElement | undefined;
  select(hit?.dataset.id ?? null);
});

function centerOf(): Point {
  const r = stage.getBoundingClientRect();
  return { x: r.width / 2, y: r.height / 2 };
}
button("+", "Zoom in", () => { const c = centerOf(); zoomAt(c.x, c.y, 1.3); });
button("−", "Zoom out", () => { const c = centerOf(); zoomAt(c.x, c.y, 1 / 1.3); });
button("Fit all", "Show the whole DAG", () => fit(matchingIds()));
button("Focus live", "Focus active, verifying, and ready items with their neighbors", () => fit(focusIds()));
button("Reset", "Clear filters and search", () => resetFilters());

function resetFilters(): void {
  statusFilter = null;
  dollFilter = null;
  search.value = "";
  updateFilterChips();
  applyHighlightAndFilters();
  fit();
}

function toggleStatusFilter(key: string): void {
  statusFilter = statusFilter === key ? null : key;
  updateFilterChips();
  applyHighlightAndFilters();
  if (statusFilter) {
    const ids = matchingIds();
    if (ids.length > 0) fit(ids);
  }
}

function toggleDollFilter(doll: string): void {
  dollFilter = dollFilter === doll ? null : doll;
  updateFilterChips();
  applyHighlightAndFilters();
  if (dollFilter) {
    const ids = matchingIds();
    if (ids.length > 0) fit(ids);
  }
}

function updateFilterChips(): void {
  for (const [k, btn] of legendButtons) btn.classList.toggle("active-filter", statusFilter === k);
  for (const btn of dollBar.querySelectorAll<HTMLButtonElement>("button.doll-chip")) {
    btn.classList.toggle("active-filter", dollFilter === btn.dataset.doll);
  }
}

function matchesFilter(n: Node, query: string): boolean {
  if (dollFilter && n.doll !== dollFilter) return false;
  if (statusFilter && effectiveStatus(n) !== statusFilter) return false;
  if (query !== "") {
    const hay = `${n.id} ${n.cleanTitle} ${n.owner} ${n.files.join(" ")} ${n.doll}`.toLowerCase();
    if (!hay.includes(query)) return false;
  }
  return true;
}

function matchingIds(): string[] {
  if (!current) return [];
  const q = search.value.trim().toLowerCase();
  if (!dollFilter && !statusFilter && q === "") return current.nodes.map((n) => n.id);
  return current.nodes.filter((n) => matchesFilter(n, q)).map((n) => n.id);
}

search.addEventListener("input", () => applyHighlightAndFilters());
search.addEventListener("keydown", (ev) => {
  if (ev.key === "Escape") {
    search.value = "";
    applyHighlightAndFilters();
    return;
  }
  if (ev.key !== "Enter") return;
  const ids = matchingIds();
  if (ids.length > 0) fit(ids);
});

function focusIds(): string[] {
  if (!current) return [];
  const ids = new Set<string>();
  for (const n of current.nodes) {
    if (n.state === "active" || n.state === "verifying" || n.ready) {
      ids.add(n.id);
      for (const p of n.needs) ids.add(p);
      for (const d of n.dependents) ids.add(d);
    }
  }
  return ids.size > 0 ? [...ids] : current.nodes.map((n) => n.id);
}

function edgesOf(s: State): [string, string][] {
  const out: [string, string][] = [];
  for (const n of s.nodes) {
    for (const need of n.needs) out.push([need, n.id]);
  }
  return out;
}

function ancestorsOf(id: string): Set<string> {
  const seen = new Set<string>();
  const stack = [...(nodeById.get(id)?.needs ?? [])];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (seen.has(cur)) continue;
    seen.add(cur);
    const n = nodeById.get(cur);
    if (n) for (const p of n.needs) if (!seen.has(p)) stack.push(p);
  }
  return seen;
}

function descendantsOf(id: string): Set<string> {
  const seen = new Set<string>();
  const stack = [...(nodeById.get(id)?.dependents ?? [])];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (seen.has(cur)) continue;
    seen.add(cur);
    const n = nodeById.get(cur);
    if (n) for (const d of n.dependents) if (!seen.has(d)) stack.push(d);
  }
  return seen;
}

function makeMarker(id: string, cls: string): SVGMarkerElement {
  const m = svgEl("marker", {
    id,
    viewBox: "0 0 10 8",
    refX: "8.5",
    refY: "4",
    markerWidth: "7",
    markerHeight: "6",
    orient: "auto",
    markerUnits: "userSpaceOnUse",
  });
  m.append(svgEl("path", { d: "M 0 0.8 L 9 4 L 0 7.2 z", class: cls }));
  return m;
}

async function relayout(s: State): Promise<void> {
  const graph = {
    nodes: s.nodes.map((n) => ({ id: n.id, ...sizeOf(n) })),
    edges: edgesOf(s),
  };
  const body = JSON.stringify({ mode: "all", graph });
  if (body === freshBody) return;
  const res = await fetch("/api/layout", { method: "POST", body });
  if (!res.ok) throw new Error(String(res.status));
  const answer = await res.json() as { layout: Layout | null; fresh: boolean; error?: string };
  if (answer.fresh) freshBody = body;
  layoutNote = answer.fresh ? "" : answer.error ?? "laying out";
  if (answer.layout && answer.layout.key !== drawnKey) {
    lastLayout = answer.layout;
    draw(answer.layout, s);
  }
}

function drawBands(l: Layout, s: State): void {
  bandLayer.replaceChildren();
  const dolls = s.summary?.dolls ?? [];
  if (dolls.length === 0) return;
  const bounds = new Map<string, { y0: number; y1: number; count: number }>();
  for (const n of s.nodes) {
    if (!n.doll) continue;
    const b = l.boxes[n.id];
    if (!b) continue;
    const cur = bounds.get(n.doll);
    const topY = b.y - b.h / 2;
    const botY = b.y + b.h / 2;
    if (!cur) bounds.set(n.doll, { y0: topY, y1: botY, count: 1 });
    else {
      cur.y0 = Math.min(cur.y0, topY);
      cur.y1 = Math.max(cur.y1, botY);
      cur.count++;
    }
  }
  const padX = 16;
  const padTop = 24;
  const padBot = 12;
  const bandW = Math.max(300, l.w - padX * 2);
  let idx = 0;
  for (const d of dolls) {
    const b = bounds.get(d.id);
    if (!b) continue;
    const y = Math.max(2, b.y0 - padTop);
    const h = b.y1 - y + padBot;
    const rect = svgEl("rect", {
      x: String(padX),
      y: String(y),
      width: String(bandW),
      height: String(h),
      rx: "12",
      class: `doll-band ${idx % 2 === 0 ? "even" : "odd"}${d.done === d.total ? " all-done" : d.active > 0 || d.verifying > 0 ? " has-live" : ""}`,
    });
    const parts = [`${d.id} · ${d.name}`];
    const countsTxt: string[] = [`${d.done}/${d.total} done`];
    if (d.verifying > 0) countsTxt.push(`${d.verifying} verifying`);
    if (d.active > 0) countsTxt.push(`${d.active} active`);
    if (d.ready > 0) countsTxt.push(`${d.ready} ready`);
    const label = svgEl("text", { x: String(padX + 12), y: String(y + 15), class: "doll-band-label" });
    label.textContent = `${parts[0]}  (${countsTxt.join(" · ")})`;
    bandLayer.append(rect, label);
    idx++;
  }
}

function draw(l: Layout, s: State): void {
  drawnKey = l.key;
  extent = { w: l.w, h: l.h };
  positions = new Map(Object.entries(l.boxes));
  svg.setAttribute("width", String(extent.w));
  svg.setAttribute("height", String(extent.h));
  nodeLayer.style.width = `${extent.w}px`;
  nodeLayer.style.height = `${extent.h}px`;

  svg.replaceChildren();
  const defs = svgEl("defs");
  defs.append(
    makeMarker("arrow-default", "arrow-fill default"),
    makeMarker("arrow-met", "arrow-fill met"),
    makeMarker("arrow-up", "arrow-fill up"),
    makeMarker("arrow-down", "arrow-fill down"),
  );
  svg.append(defs, bandLayer, edgeLayer);
  drawBands(l, s);

  edgeLayer.replaceChildren();
  const stateOf = new Map(s.nodes.map((n) => [n.id, n.state]));
  for (const e of l.edges) {
    const pts = e.points;
    if (pts.length < 2) continue;
    const path = svgEl("path");
    let d = `M${pts[0].x},${pts[0].y}`;
    for (let i = 1; i < pts.length - 1; i++) {
      const mx = (pts[i].x + pts[i + 1].x) / 2;
      const my = (pts[i].y + pts[i + 1].y) / 2;
      d += ` Q${pts[i].x},${pts[i].y} ${mx},${my}`;
    }
    const end = pts[pts.length - 1];
    d += ` L${end.x},${end.y}`;
    path.setAttribute("d", d);
    path.dataset.from = e.from;
    path.dataset.to = e.to;
    const met = stateOf.get(e.from) === "done";
    path.setAttribute("class", met ? "edge met" : "edge");
    path.setAttribute("marker-end", met ? "url(#arrow-met)" : "url(#arrow-default)");
    edgeLayer.append(path);
  }
  applyHighlightAndFilters();
}

function applyHighlightAndFilters(): void {
  const focus = hovered ?? selected;
  const upNodes = focus ? ancestorsOf(focus) : null;
  const downNodes = focus ? descendantsOf(focus) : null;
  const q = search.value.trim().toLowerCase();
  const hasFilter = dollFilter !== null || statusFilter !== null || q !== "";

  for (const [id, card] of cards) {
    const n = nodeById.get(id);
    if (!n) continue;
    const matched = !hasFilter || matchesFilter(n, q);
    const found = q !== "" && matched;
    const isFocus = focus === id;
    const isUp = upNodes !== null && upNodes.has(id);
    const isDown = downNodes !== null && downNodes.has(id);
    const dimByFocus = focus !== null && !isFocus && !isUp && !isDown;
    const dimByFilter = hasFilter && !matched;
    card.classList.toggle("found", found);
    card.classList.toggle("rel-up", isUp);
    card.classList.toggle("rel-down", isDown);
    card.classList.toggle("dim", dimByFocus || dimByFilter);
  }

  for (const p of edgeLayer.querySelectorAll<SVGPathElement>("path")) {
    const from = p.dataset.from ?? "";
    const to = p.dataset.to ?? "";
    const fromNode = nodeById.get(from);
    const toNode = nodeById.get(to);
    const met = fromNode?.state === "done";

    let isUpEdge = false;
    let isDownEdge = false;
    let isDirect = false;
    if (focus !== null && upNodes && downNodes) {
      if ((to === focus || upNodes.has(to)) && upNodes.has(from)) {
        isUpEdge = true;
        isDirect = to === focus;
      } else if ((from === focus || downNodes.has(from)) && downNodes.has(to)) {
        isDownEdge = true;
        isDirect = from === focus;
      }
    }

    const filterDim = hasFilter && fromNode && toNode
      && (!matchesFilter(fromNode, q) && !matchesFilter(toNode, q));
    const focusDim = focus !== null && !isUpEdge && !isDownEdge;

    p.classList.toggle("met", met);
    p.classList.toggle("lit-up", isUpEdge);
    p.classList.toggle("lit-down", isDownEdge);
    p.classList.toggle("lit-direct", isDirect);
    p.classList.toggle("dim", focusDim || Boolean(filterDim));
    if (isUpEdge) p.setAttribute("marker-end", "url(#arrow-up)");
    else if (isDownEdge) p.setAttribute("marker-end", "url(#arrow-down)");
    else p.setAttribute("marker-end", met ? "url(#arrow-met)" : "url(#arrow-default)");
  }
}

function stat(parent: HTMLElement, label: string, value: string, cls = ""): HTMLElement {
  const box = el("div", `stat ${cls}`);
  box.append(el("b", "", value), el("span", "", label));
  parent.append(box);
  return box;
}

function fill(card: HTMLElement, n: Node, now: number): void {
  const head = el("div", "head");
  head.append(el("span", "code", n.id));
  if (n.size) head.append(el("span", "size", n.size));
  if (n.hard) {
    const hard = el("span", "hard", "hard");
    hard.title = "Hard: requires careful design and verification";
    head.append(hard);
  }
  if (!n.planned) head.append(el("span", "size", "added"));
  if (n.owner) {
    const owner = el("span", `owner-pill ${n.state}`, `@${n.owner}`);
    head.append(owner);
  } else if (n.state === "active" || n.state === "verifying") {
    head.append(el("span", `owner-pill ${n.state}`, STATE_LABELS[n.state]));
  } else if (n.ready) {
    head.append(el("span", "owner-pill ready", "ready"));
  }
  const body = el("div", "card-desc", n.cleanTitle || n.short);
  card.replaceChildren(head, body);
  if (!hasTelemetry(n)) {
    if (n.awaitingBatch) card.append(el("div", "tag", "not pushed"));
    return;
  }
  const stats = el("div", "stats");
  stat(stats, "runtime", duration(n.startedAt === null ? null : now - n.startedAt));
  stat(stats, "retries", String(n.retries), n.retries > 0 ? "warn" : "");
  stat(stats, "rejected", String(n.rejections), n.rejections > 0 ? "bad" : "");
  stat(stats, "last update", n.lastAt === null ? "–" : `${duration(now - n.lastAt)} ago`);
  card.append(stats);
  const now_ = el("div", "doing");
  if (n.role) now_.append(el("span", "role", `${n.role} #${n.attempt}`));
  if (n.lastTests) now_.append(el("span", "tests", n.lastTests));
  card.append(now_);
  if (n.subs.length > 0) {
    const subs = el("div", "subs");
    for (const sub of n.subs) {
      const row = el("div", "sub");
      row.append(el("b", "", sub.name), el("span", "", sub.text));
      row.title = sub.text;
      subs.append(row);
    }
    card.append(subs);
  } else {
    const text = el("div", "status", n.lastText || n.note);
    text.title = n.lastText || n.note;
    card.append(text);
  }
}

function renderProgress(s: State): void {
  const sum = s.summary;
  const total = Math.max(1, sum?.total ?? s.nodes.length);
  const done = sum?.done ?? s.nodes.filter((n) => n.state === "done").length;
  const verifying = sum?.verifying ?? s.nodes.filter((n) => n.state === "verifying").length;
  const active = sum?.active ?? s.nodes.filter((n) => n.state === "active").length;
  const ready = sum?.ready ?? s.nodes.filter((n) => n.ready).length;

  waveBadge.textContent = sum?.wave || "Live DAG";
  waveBadge.style.display = sum?.wave ? "" : "none";

  progressBar.replaceChildren();
  const addSeg = (cls: string, count: number, label: string) => {
    if (count <= 0) return;
    const seg = el("div", `seg ${cls}`);
    seg.style.width = `${(count / total) * 100}%`;
    seg.title = `${label}: ${count}/${total}`;
    progressBar.append(seg);
  };
  addSeg("done", done, "Done");
  addSeg("verifying", verifying, "Verifying");
  addSeg("active", active, "Active");
  addSeg("ready", ready, "Ready");
  const pct = Math.round(((done + verifying * 0.5) / total) * 100);
  progressText.textContent = `${done}/${total} done (${pct}%)`;
}

function renderDollRibbon(s: State): void {
  const dolls = s.summary?.dolls ?? [];
  dollBar.replaceChildren();
  for (const d of dolls) {
    const stateCls = d.done === d.total
      ? "done"
      : d.active > 0
      ? "active"
      : d.verifying > 0
      ? "verifying"
      : d.ready > 0
      ? "ready"
      : "unstarted";
    const btn = el("button", `doll-chip ${stateCls}${dollFilter === d.id ? " active-filter" : ""}`);
    btn.type = "button";
    btn.dataset.doll = d.id;
    btn.title = `${d.id} · ${d.name} (${d.done}/${d.total} done, ${d.verifying} verifying, ${d.active} active, ${d.ready} ready)`;
    btn.append(el("b", "", d.id), el("span", "", `${d.done}/${d.total}`));
    btn.addEventListener("click", () => toggleDollFilter(d.id));
    dollBar.append(btn);
  }
}

function renderLiveQueue(s: State): void {
  if (s.log.length > 0) {
    queueBox.replaceChildren(el("h2", "", "Running log"));
    for (const line of s.log) {
      const row = el("div", "line");
      row.append(el("time", "", line.time.slice(11)), el("b", "", line.label), el("span", "", line.text));
      queueBox.append(row);
    }
    return;
  }
  queueBox.replaceChildren(el("h2", "", "Live queue"));
  const sections: [string, string, Node[]][] = [
    ["Active now", "active", s.nodes.filter((n) => n.state === "active")],
    ["Under verification", "verifying", s.nodes.filter((n) => n.state === "verifying")],
    ["Ready next", "ready", s.nodes.filter((n) => n.ready)],
    ["Blocked", "blocked", s.nodes.filter((n) => n.state === "blocked")],
    ["Completed", "done", s.nodes.filter((n) => n.state === "done")],
  ];
  for (const [heading, cls, items] of sections) {
    if (items.length === 0) continue;
    const h = el("div", `queue-head ${cls}`, `${heading} (${items.length})`);
    queueBox.append(h);
    for (const n of items) {
      const row = el("button", `queue-item ${cls}${n.id === selected ? " selected" : ""}`);
      row.type = "button";
      const topLine = el("div", "queue-top");
      topLine.append(el("b", "", n.id));
      if (n.owner) topLine.append(el("span", "queue-owner", `@${n.owner}`));
      topLine.append(el("span", "queue-lvl", `L${n.level}`));
      const desc = el("div", "queue-desc", n.cleanTitle || n.short);
      row.append(topLine, desc);
      row.addEventListener("click", () => {
        select(n.id);
        fit([n.id, ...n.needs, ...n.dependents], 1.0);
      });
      queueBox.append(row);
    }
  }
}

function render(s: State): void {
  current = s;
  nodeById = new Map(s.nodes.map((n) => [n.id, n]));
  const live = new Set(s.nodes.map((n) => n.id));
  for (const [id, card] of cards) {
    if (!live.has(id)) {
      card.remove();
      cards.delete(id);
      filledFrom.delete(id);
    }
  }
  for (const n of s.nodes) {
    let card = cards.get(n.id);
    if (!card) {
      card = el("article");
      card.dataset.id = n.id;
      card.addEventListener("pointerenter", () => {
        if (hovered !== n.id) {
          hovered = n.id;
          applyHighlightAndFilters();
        }
      });
      card.addEventListener("pointerleave", () => {
        if (hovered === n.id) {
          hovered = null;
          applyHighlightAndFilters();
        }
      });
      cards.set(n.id, card);
      nodeLayer.append(card);
    }
    const p = positions.get(n.id);
    card.style.display = p ? "" : "none";
    if (!p) continue;
    card.className = `node ${n.state}${n.ready ? " ready" : ""}${n.awaitingBatch ? " awaiting" : ""}${n.id === selected ? " selected" : ""}`;
    const { w, h } = sizeOf(n);
    card.style.left = `${p.x - w / 2}px`;
    card.style.top = `${p.y - h / 2}px`;
    card.style.width = `${w}px`;
    card.style.height = `${h}px`;
    card.title = `${n.id}: ${n.title}${n.files.length ? `\nFiles: ${n.files.join(", ")}` : ""}`;
    const from = JSON.stringify(n);
    if (hasTelemetry(n) || filledFrom.get(n.id) !== from) {
      fill(card, n, s.now);
      filledFrom.set(n.id, from);
    }
  }
  if (lastLayout) drawBands(lastLayout, s);
  applyHighlightAndFilters();

  if (!placed && positions.size > 0) {
    placed = true;
    fit(focusIds(), 1.0);
  }

  renderProgress(s);
  renderDollRibbon(s);

  const done = s.nodes.filter((n) => n.state === "done").length;
  const verifying = s.nodes.filter((n) => n.state === "verifying").length;
  const active = s.nodes.filter((n) => n.state === "active").length;
  const ready = s.nodes.filter((n) => n.ready).length;
  const deferred = s.nodes.filter((n) => n.state === "waiting").length;
  const blocked = s.nodes.filter((n) => n.state === "blocked").length;
  const awaiting = s.nodes.filter((n) => n.awaitingBatch).length;
  const retries = s.nodes.reduce((a, n) => a + n.retries, 0);
  const total = s.nodes.length;
  const waiting = total - done - verifying - active - ready - deferred - blocked;

  counts.replaceChildren();
  stat(counts, "done", `${done}/${total}`);
  stat(counts, "verifying", String(verifying), verifying > 0 ? "verify" : "");
  stat(counts, "active", String(active), active > 0 ? "warn" : "");
  stat(counts, "ready", String(ready), ready > 0 ? "ready" : "");
  stat(counts, "waiting", String(waiting));
  if (deferred > 0) stat(counts, "deferred", String(deferred));
  if (blocked > 0) stat(counts, "blocked", String(blocked), "bad");
  if (awaiting > 0) stat(counts, "not pushed", String(awaiting));
  if (retries > 0) stat(counts, "retries", String(retries));

  machine.replaceChildren();
  stat(machine, "main / origin", `${s.machine.main ?? "?"} / ${s.machine.origin ?? "?"}`);
  if (s.machine.ahead > 0) stat(machine, "ahead", String(s.machine.ahead));
  stat(machine, "load", s.machine.load);
  if (s.machine.landing) stat(machine, "last landing", s.machine.landing);

  renderLiveQueue(s);
  if (selected) void showDetail(selected);
}

function makeJumpChip(id: string): HTMLButtonElement {
  const target = nodeById.get(id);
  const st = target ? effectiveStatus(target) : "unstarted";
  const b = el("button", `jump-chip ${st}`, id);
  b.type = "button";
  if (target) b.title = target.cleanTitle || target.title;
  b.addEventListener("click", () => {
    select(id);
    const deps = target ? [...target.needs, ...target.dependents] : [];
    fit([id, ...deps], 1.0);
  });
  return b;
}

async function showDetail(id: string): Promise<void> {
  const n = nodeById.get(id);
  if (!n) {
    detail.replaceChildren();
    return;
  }
  const lines = n.logLines > 0
    ? await (await fetch(`/api/log?id=${encodeURIComponent(id)}`)).json() as LogLine[]
    : [];
  if (selected !== id) return;

  const heading = el("div", "detail-head");
  heading.append(el("h2", "", n.id));
  if (n.doll) {
    const dInfo = current?.summary?.dolls.find((d) => d.id === n.doll);
    heading.append(el("span", "doll-tag", dInfo ? `${dInfo.id} · ${dInfo.name}` : n.doll));
  }
  const stKey = effectiveStatus(n);
  heading.append(el("span", `chip ${stKey}`, STATE_LABELS[stKey] ?? stKey));

  detail.replaceChildren(heading, el("p", "detail-title", n.cleanTitle || n.title));

  const facts = el("div", "stats");
  stat(facts, "level", `L${n.level}`);
  stat(facts, "size", n.size || "–");
  stat(facts, "owner", n.owner ? `@${n.owner}` : "unassigned");
  stat(facts, "hard", n.hard ? "yes" : "no", n.hard ? "bad" : "");
  detail.append(facts);

  if (n.files.length > 0) {
    const fRow = el("div", "detail-group");
    fRow.append(el("span", "group-label", "Files / crates:"));
    const pills = el("div", "pill-list");
    for (const f of n.files) pills.append(el("code", "file-pill", f));
    fRow.append(pills);
    detail.append(fRow);
  }
  if (n.needs.length > 0) {
    const up = el("div", "detail-group");
    up.append(el("span", "group-label", `Prerequisites (${n.needs.length}):`));
    const pills = el("div", "pill-list");
    for (const req of n.needs) pills.append(makeJumpChip(req));
    up.append(pills);
    detail.append(up);
  }
  if (n.dependents.length > 0) {
    const down = el("div", "detail-group");
    down.append(el("span", "group-label", `Unblocks (${n.dependents.length}):`));
    const pills = el("div", "pill-list");
    for (const dep of n.dependents) pills.append(makeJumpChip(dep));
    down.append(pills);
    detail.append(down);
  }
  if (n.questions?.length) detail.append(el("p", "needs", `Held by open questions: ${n.questions.join(", ")}`));
  if (n.note) detail.append(el("p", "needs", n.note));
  for (const line of lines.slice(-30).reverse()) {
    const row = el("div", "line");
    row.append(el("time", "", line.time.slice(11)), el("b", "", line.label.replace(/^.*?:/, "")), el("span", "", line.text));
    detail.append(row);
  }
}

function select(id: string | null): void {
  selected = id;
  for (const [cid, card] of cards) card.classList.toggle("selected", cid === id);
  applyHighlightAndFilters();
  if (current) renderLiveQueue(current);
  if (id) void showDetail(id);
  else detail.replaceChildren();
}

let lastGood = 0;
function lost(): void {
  title.textContent = lastGood === 0 ? "Zed plan: no server" : `Zed plan: server lost ${duration(Date.now() - lastGood)} ago`;
  title.classList.add("lost");
}

let reading = false;
let again = false;
async function refresh(): Promise<void> {
  if (reading) {
    again = true;
    return;
  }
  reading = true;
  try {
    const res = await fetch("/api/state");
    if (!res.ok) throw new Error(String(res.status));
    const s = await res.json() as State;
    await relayout(s);
    render(s);
    lastGood = Date.now();
    title.textContent = layoutNote ? `Zed plan: ${layoutNote}` : "Zed plan";
    title.classList.remove("lost");
  } catch {
    lost();
  }
  reading = false;
  if (again) {
    again = false;
    void refresh();
  }
}

const events = new EventSource("/api/events");
events.addEventListener("open", () => void refresh());
events.addEventListener("message", () => {
  if (document.visibilityState === "visible") void refresh();
});
events.addEventListener("error", () => lost());
setInterval(() => {
  if (document.visibilityState === "visible") void refresh();
}, TICK_MS);
document.addEventListener("visibilitychange", () => {
  if (document.visibilityState === "visible") void refresh();
});
