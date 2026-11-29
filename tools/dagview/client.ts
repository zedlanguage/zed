// Live DAG viewer client: reads /api/state on SSE /api/events notifications
// (and every minute while visible for durations/load), requests compound
// Sugiyama layouts from /api/layout, and renders Russian-doll layer bands,
// nested code-module sub-DAGs inside macro boxes, arrowheads, hover/click
// dependency-cone highlighting (macro + intra-box), search, filters, and
// a live activity queue + Inspector sidebar.

interface Sub { name: string; role: string; lastAt: number; text: string }
type NodeState = "unstarted" | "active" | "verifying" | "verified" | "done" | "waiting" | "blocked";
interface SubNode {
  parent: string; id: string; title: string; cleanTitle: string; short: string;
  owner: string; files: string[]; needs: string[]; dependents: string[];
  state: NodeState; ready: boolean;
}
interface SubEdge { from: string; to: string }
interface Node {
  id: string; level: number; title: string; cleanTitle: string; short: string;
  doll: string; owner: string; files: string[]; size: string; hard: boolean;
  needs: string[]; dependents: string[]; planned: boolean; state: NodeState; ready: boolean;
  pushed: boolean; awaitingBatch: boolean; startedAt: number | null; lastAt: number | null;
  runtimeMs: number | null; retries: number; rejections: number; role: string; attempt: string;
  lastText: string; logLines: number; lastTests: string; subs: Sub[];
  subnodes?: SubNode[]; subedges?: SubEdge[]; note: string; questions?: string[];
}
interface DollSummary {
  id: string; name: string; total: number; done: number; verified: number; verifying: number;
  active: number; ready: number; blocked: number;
}
interface GraphSummary {
  total: number; done: number; verified: number; verifying: number; active: number; ready: number;
  waiting: number; deferred: number; blocked: number;
  subdagParents?: number; subnodeTotal?: number; subnodeDone?: number;
  wave: string; dolls: DollSummary[];
}
interface LogLine { at: number; time: string; label: string; text: string }
interface State {
  now: number; summary?: GraphSummary; nodes: Node[]; log: LogLine[];
  problems?: string[];
  machine: { load: string; landing: string; origin: string | null; main: string | null; ahead: number };
}
interface Point { x: number; y: number }
interface BoxRect { x: number; y: number; w: number; h: number }
interface BandRect { id: string; y: number; h: number; headerH: number }
interface SubLayout {
  headerH: number; padX: number; padTop: number; padBot: number;
  w: number; h: number;
  boxes: Record<string, BoxRect>;
  edges: { from: string; to: string; points: Point[] }[];
}
interface Layout {
  key: string; w: number; h: number;
  boxes: Record<string, BoxRect>;
  edges: { from: string; to: string; points: Point[] }[];
  bands?: BandRect[];
  sublayouts?: Record<string, SubLayout>;
}

const TICK_MS = 60_000;
const CARD_W = 320;
const CARD_H = 112;
const CARD_LIVE_W = 340;
const CARD_LIVE_H = 116;
const COMPOUND_MIN_W = 340;
const COMPOUND_HEADER_H = 92;
const SUB_NODE_W = 136;
const SUB_NODE_H = 50;
const WIDE = 370;
const SVG_NS = "http://www.w3.org/2000/svg";

const STATE_LABELS: Record<string, string> = {
  done: "Done",
  verified: "Verified",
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

function effectiveStatus(n: { state: NodeState; ready: boolean }): string {
  return n.state === "unstarted" && n.ready ? "ready" : n.state;
}

function hasTelemetry(n: Node): boolean {
  return n.state === "active" && (n.startedAt !== null || n.logLines > 0 || n.subs.length > 0);
}

function sizeOf(n: Node): { w: number; h: number } {
  if (hasTelemetry(n)) return { w: WIDE, h: 146 + n.subs.length * 21 };
  if (showSubDags && (n.subnodes?.length ?? 0) > 0) return { w: COMPOUND_MIN_W, h: CARD_LIVE_H };
  if (n.state === "active" || n.state === "verifying" || n.state === "verified") return { w: CARD_LIVE_W, h: CARD_LIVE_H };
  return { w: CARD_W, h: CARD_H };
}

function smoothPath(pts: Point[]): string {
  if (pts.length < 2) return "";
  let d = `M${pts[0].x},${pts[0].y}`;
  for (let i = 1; i < pts.length - 1; i++) {
    const mx = (pts[i].x + pts[i + 1].x) / 2;
    const my = (pts[i].y + pts[i + 1].y) / 2;
    d += ` Q${pts[i].x},${pts[i].y} ${mx},${my}`;
  }
  const end = pts[pts.length - 1];
  d += ` L${end.x},${end.y}`;
  return d;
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
search.placeholder = "Find id, module, owner, crate…";
search.setAttribute("aria-label", "Find a node or module");

const tools = el("div", "tools");
function button(label: string, help: string, act: () => void): HTMLButtonElement {
  const b = el("button", "", label);
  b.type = "button";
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
  ["verified", "verified", "✓ Verified"],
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
let selectedSub: { parent: string; id: string } | null = null;
let hovered: string | null = null;
let hoveredSub: { parent: string; id: string } | null = null;
let statusFilter: string | null = null;
let dollFilter: string | null = null;
let showSubDags = true;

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
  const k = Math.max(0.05, Math.min(3.5, view.k * factor));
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
  const hits = document.elementsFromPoint(ev.clientX, ev.clientY);
  const subHit = hits.find((e) => e instanceof HTMLElement && e.dataset.subid && e.dataset.parent) as HTMLElement | undefined;
  if (subHit) {
    selectSub(subHit.dataset.parent!, subHit.dataset.subid!);
    return;
  }
  const hit = hits.find((e) => e instanceof HTMLElement && e.dataset.id) as HTMLElement | undefined;
  select(hit?.dataset.id ?? null);
});

function centerOf(): Point {
  const r = stage.getBoundingClientRect();
  return { x: r.width / 2, y: r.height / 2 };
}
button("+", "Zoom in", () => { const c = centerOf(); zoomAt(c.x, c.y, 1.3); });
button("−", "Zoom out", () => { const c = centerOf(); zoomAt(c.x, c.y, 1 / 1.3); });
button("Fit all", "Show the whole DAG", () => fit(matchingIds()));
button("Focus live", "Focus active, verifying, and ready items with their neighbors", () => fit(focusIds(), 0.95));
const subDagBtn = button("Sub-DAGs: On", "Toggle nested module sub-DAGs inside macro boxes", () => toggleSubDags());
subDagBtn.classList.add("toggle-on");
button("Reset", "Clear filters and search", () => resetFilters());

function toggleSubDags(): void {
  showSubDags = !showSubDags;
  subDagBtn.textContent = showSubDags ? "Sub-DAGs: On" : "Sub-DAGs: Compact";
  subDagBtn.classList.toggle("toggle-on", showSubDags);
  if (!showSubDags) {
    selectedSub = null;
    hoveredSub = null;
  }
  freshBody = "";
  if (current) {
    void relayout(current).then(() => {
      if (current) render(current);
      fit(focusIds(), 0.95);
    });
  }
}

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

function subMatchesQuery(sn: SubNode, query: string): boolean {
  if (query === "") return false;
  const hay = `${sn.id} ${sn.cleanTitle} ${sn.owner} ${sn.files.join(" ")}`.toLowerCase();
  return hay.includes(query);
}

function matchesFilter(n: Node, query: string): boolean {
  if (dollFilter && n.doll !== dollFilter) return false;
  if (statusFilter && effectiveStatus(n) !== statusFilter) return false;
  if (query !== "") {
    const hay = `${n.id} ${n.cleanTitle} ${n.owner} ${n.files.join(" ")} ${n.doll}`.toLowerCase();
    const subHit = (n.subnodes ?? []).some((sn) => subMatchesQuery(sn, query));
    if (!hay.includes(query) && !subHit) return false;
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
    if (n.state === "active" || n.state === "verifying" || n.state === "verified" || n.ready) {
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

function subAncestorsOf(parent: Node, subId: string): Set<string> {
  const byId = new Map((parent.subnodes ?? []).map((s) => [s.id, s]));
  const seen = new Set<string>();
  const stack = [...(byId.get(subId)?.needs ?? [])];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (seen.has(cur)) continue;
    seen.add(cur);
    const s = byId.get(cur);
    if (s) for (const p of s.needs) if (!seen.has(p)) stack.push(p);
  }
  return seen;
}

function subDescendantsOf(parent: Node, subId: string): Set<string> {
  const byId = new Map((parent.subnodes ?? []).map((s) => [s.id, s]));
  const seen = new Set<string>();
  const stack = [...(byId.get(subId)?.dependents ?? [])];
  while (stack.length > 0) {
    const cur = stack.pop()!;
    if (seen.has(cur)) continue;
    seen.add(cur);
    const s = byId.get(cur);
    if (s) for (const d of s.dependents) if (!seen.has(d)) stack.push(d);
  }
  return seen;
}

function makeMarker(id: string, cls: string, w = 20, h = 16): SVGMarkerElement {
  const m = svgEl("marker", {
    id,
    viewBox: "0 0 10 8",
    refX: "8.8",
    refY: "4",
    markerWidth: String(w),
    markerHeight: String(h),
    orient: "auto",
    markerUnits: "userSpaceOnUse",
  });
  m.append(svgEl("path", { d: "M 0 0.5 L 9.5 4 L 0 7.5 z", class: cls }));
  return m;
}

async function relayout(s: State): Promise<void> {
  const mode = showSubDags ? "compound" : "compact";
  const graph = {
    nodes: s.nodes.map((n) => {
      const sz = sizeOf(n);
      const base: Record<string, unknown> = { id: n.id, w: sz.w, h: sz.h };
      if (n.doll) base.group = n.doll;
      if (showSubDags && (n.subnodes?.length ?? 0) > 0 && !hasTelemetry(n)) {
        base.headerH = COMPOUND_HEADER_H;
        base.subdag = {
          nodes: n.subnodes!.map((sn) => ({ id: sn.id, w: SUB_NODE_W, h: SUB_NODE_H })),
          edges: (n.subedges ?? []).map((e): [string, string] => [e.from, e.to]),
        };
      }
      return base;
    }),
    edges: edgesOf(s),
  };
  const body = JSON.stringify({ mode, graph });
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
  const dollById = new Map(dolls.map((d) => [d.id, d]));

  // Prefer server-computed disjoint band rectangles; fall back to box envelopes.
  let bandList: BandRect[] = l.bands ?? [];
  if (bandList.length === 0) {
    const bounds = new Map<string, { y0: number; y1: number }>();
    for (const n of s.nodes) {
      if (!n.doll) continue;
      const b = l.boxes[n.id];
      if (!b) continue;
      const cur = bounds.get(n.doll);
      const topY = b.y - b.h / 2;
      const botY = b.y + b.h / 2;
      if (!cur) bounds.set(n.doll, { y0: topY, y1: botY });
      else {
        cur.y0 = Math.min(cur.y0, topY);
        cur.y1 = Math.max(cur.y1, botY);
      }
    }
    bandList = dolls.flatMap((d) => {
      const b = bounds.get(d.id);
      if (!b) return [];
      const y = Math.max(4, b.y0 - 82);
      return [{ id: d.id, y, h: b.y1 - y + 22, headerH: 64 }];
    });
  }

  const padX = 12;
  const bandW = Math.max(420, l.w - padX * 2);
  let idx = 0;
  for (const band of bandList) {
    const d = dollById.get(band.id);
    if (!d) continue;
    const parity = idx % 2 === 0 ? "even" : "odd";
    const statusCls = d.done === d.total ? " all-done" : d.active > 0 || d.verifying > 0 || d.verified > 0 ? " has-live" : "";

    const rect = svgEl("rect", {
      x: String(padX),
      y: String(band.y),
      width: String(bandW),
      height: String(band.h),
      rx: "16",
      class: `doll-band ${parity}${statusCls}`,
    });

    const hdrH = band.headerH;
    const hdrBg = svgEl("rect", {
      x: String(padX + 1),
      y: String(band.y + 1),
      width: String(bandW - 2),
      height: String(hdrH),
      rx: "15",
      class: `doll-band-hdr ${parity}${statusCls}`,
    });

    const sep = svgEl("line", {
      x1: String(padX + 1),
      y1: String(band.y + hdrH),
      x2: String(padX + bandW - 1),
      y2: String(band.y + hdrH),
      class: `doll-band-sep${statusCls}`,
    });

    const badgeW = 78;
    const badgeH = 44;
    const badgeX = padX + 18;
    const badgeY = band.y + Math.round((hdrH - badgeH) / 2);
    const badgeBg = svgEl("rect", {
      x: String(badgeX),
      y: String(badgeY),
      width: String(badgeW),
      height: String(badgeH),
      rx: "10",
      class: `doll-badge-bg${statusCls}`,
    });
    const badgeTxt = svgEl("text", {
      x: String(badgeX + badgeW / 2),
      y: String(band.y + Math.round(hdrH / 2) + 11),
      "text-anchor": "middle",
      class: `doll-badge-text${statusCls ? " on-accent" : ""}`,
    });
    badgeTxt.textContent = d.id;

    const titleTxt = svgEl("text", {
      x: String(badgeX + badgeW + 20),
      y: String(band.y + Math.round(hdrH / 2) + 11),
      class: "doll-band-title",
    });
    titleTxt.textContent = d.name;

    const countsTxt: string[] = [`${d.done}/${d.total} done`];
    if (d.verified > 0) countsTxt.push(`${d.verified} verified`);
    if (d.verifying > 0) countsTxt.push(`${d.verifying} verifying`);
    if (d.active > 0) countsTxt.push(`${d.active} active`);
    if (d.ready > 0) countsTxt.push(`${d.ready} ready`);
    if (d.blocked > 0) countsTxt.push(`${d.blocked} blocked`);
    const metaTxt = svgEl("text", {
      x: String(padX + bandW - 24),
      y: String(band.y + Math.round(hdrH / 2) + 9),
      "text-anchor": "end",
      class: `doll-band-meta${statusCls}`,
    });
    metaTxt.textContent = countsTxt.join("  ·  ");

    bandLayer.append(rect, hdrBg, sep, badgeBg, badgeTxt, titleTxt, metaTxt);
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
    makeMarker("arrow-default", "arrow-fill default", 20, 16),
    makeMarker("arrow-met", "arrow-fill met", 20, 16),
    makeMarker("arrow-up", "arrow-fill up", 24, 18),
    makeMarker("arrow-down", "arrow-fill down", 24, 18),
  );
  svg.append(defs, bandLayer, edgeLayer);
  drawBands(l, s);

  edgeLayer.replaceChildren();
  const stateOf = new Map(s.nodes.map((n) => [n.id, n.state]));
  for (const e of l.edges) {
    if (e.points.length < 2) continue;
    const path = svgEl("path", { d: smoothPath(e.points) });
    path.dataset.from = e.from;
    path.dataset.to = e.to;
    const met = stateOf.get(e.from) === "done";
    path.setAttribute("class", met ? "edge met" : "edge");
    path.setAttribute("marker-end", met ? "url(#arrow-met)" : "url(#arrow-default)");
    edgeLayer.append(path);
  }
  applyHighlightAndFilters();
}

function applySubHighlight(): void {
  const focusSub = hoveredSub ?? selectedSub;
  const q = search.value.trim().toLowerCase();

  for (const [parentId, card] of cards) {
    const parent = nodeById.get(parentId);
    if (!parent || !(parent.subnodes?.length)) continue;
    const subElems = card.querySelectorAll<HTMLElement>(".subnode");
    const subEdgeElems = card.querySelectorAll<SVGPathElement>(".sub-edge");
    if (subElems.length === 0) continue;

    const activeInThis = focusSub !== null && focusSub.parent === parentId ? focusSub.id : null;
    const upSubs = activeInThis ? subAncestorsOf(parent, activeInThis) : null;
    const downSubs = activeInThis ? subDescendantsOf(parent, activeInThis) : null;
    const subById = new Map(parent.subnodes.map((s) => [s.id, s]));

    for (const elSub of subElems) {
      const sid = elSub.dataset.subid ?? "";
      const sn = subById.get(sid);
      const isSelected = selectedSub !== null && selectedSub.parent === parentId && selectedSub.id === sid;
      const isFocus = activeInThis === sid;
      const isUp = upSubs !== null && upSubs.has(sid);
      const isDown = downSubs !== null && downSubs.has(sid);
      const isFound = q !== "" && sn !== undefined && subMatchesQuery(sn, q);
      const dim = activeInThis !== null && !isFocus && !isUp && !isDown;
      elSub.classList.toggle("sub-selected", isSelected);
      elSub.classList.toggle("sub-focus", isFocus);
      elSub.classList.toggle("sub-rel-up", isUp);
      elSub.classList.toggle("sub-rel-down", isDown);
      elSub.classList.toggle("sub-found", isFound);
      elSub.classList.toggle("sub-dim", dim);
    }

    const prefix = `sa-${parentId}`;
    for (const p of subEdgeElems) {
      const from = p.dataset.from ?? "";
      const to = p.dataset.to ?? "";
      const met = subById.get(from)?.state === "done";
      let isUpEdge = false;
      let isDownEdge = false;
      if (activeInThis !== null && upSubs && downSubs) {
        if ((to === activeInThis || upSubs.has(to)) && upSubs.has(from)) isUpEdge = true;
        else if ((from === activeInThis || downSubs.has(from)) && downSubs.has(to)) isDownEdge = true;
      }
      const dim = activeInThis !== null && !isUpEdge && !isDownEdge;
      p.classList.toggle("met", met);
      p.classList.toggle("sub-lit-up", isUpEdge);
      p.classList.toggle("sub-lit-down", isDownEdge);
      p.classList.toggle("sub-dim", dim);
      if (isUpEdge) p.setAttribute("marker-end", `url(#${prefix}-up)`);
      else if (isDownEdge) p.setAttribute("marker-end", `url(#${prefix}-down)`);
      else p.setAttribute("marker-end", met ? `url(#${prefix}-met)` : `url(#${prefix}-default)`);
    }
  }
}

function applyHighlightAndFilters(): void {
  const focus = hoveredSub?.parent ?? hovered ?? selectedSub?.parent ?? selected;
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

  applySubHighlight();
}

function stat(parent: HTMLElement, label: string, value: string, cls = ""): HTMLElement {
  const box = el("div", `stat ${cls}`);
  box.append(el("b", "", value), el("span", "", label));
  parent.append(box);
  return box;
}

function fillHeaderRow(n: Node): HTMLElement {
  const head = el("div", "head");
  head.append(el("span", "code", n.id));
  if (n.size) head.append(el("span", "size", n.size));
  if (n.hard) {
    const hard = el("span", "hard", "hard");
    hard.title = "Hard: requires careful design and verification";
    head.append(hard);
  }
  if (!n.planned) head.append(el("span", "size", "added"));
  const subCount = n.subnodes?.length ?? 0;
  if (subCount > 0) {
    const doneSubs = n.subnodes!.filter((s) => s.state === "done").length;
    const pill = el("span", "sub-count", `${doneSubs}/${subCount} mods`);
    pill.title = `${doneSubs} of ${subCount} internal modules done`;
    head.append(pill);
  }
  if (n.state === "verified") {
    const badge = el("span", "owner-pill verified", "verified · queued");
    badge.title = "Passed verification and queued for batched wave commit";
    head.append(badge);
  } else if (n.owner && n.state !== "done") {
    head.append(el("span", `owner-pill ${n.state}`, `@${n.owner}`));
  } else if (n.state === "active" || n.state === "verifying") {
    head.append(el("span", `owner-pill ${n.state}`, STATE_LABELS[n.state]));
  } else if (n.ready) {
    head.append(el("span", "owner-pill ready", "ready"));
  }
  return head;
}

function fill(card: HTMLElement, n: Node, now: number, sublayout?: SubLayout): void {
  const head = fillHeaderRow(n);
  const body = el("div", "card-desc", n.cleanTitle || n.short);

  if (showSubDags && sublayout && (n.subnodes?.length ?? 0) > 0 && !hasTelemetry(n)) {
    const hdr = el("div", "node-header");
    hdr.style.height = `${sublayout.headerH}px`;
    hdr.append(head, body);

    const vp = el("div", "sub-viewport");
    vp.style.width = `${sublayout.w}px`;
    vp.style.height = `${sublayout.h}px`;
    vp.style.margin = `${sublayout.padTop}px ${sublayout.padX}px ${sublayout.padBot}px`;

    const subSvg = svgEl("svg", {
      class: "sub-svg",
      width: String(sublayout.w),
      height: String(sublayout.h),
    });
    const prefix = `sa-${n.id}`;
    const defs = svgEl("defs");
    defs.append(
      makeMarker(`${prefix}-default`, "arrow-fill default", 10, 8),
      makeMarker(`${prefix}-met`, "arrow-fill met", 10, 8),
      makeMarker(`${prefix}-up`, "arrow-fill up", 11, 9),
      makeMarker(`${prefix}-down`, "arrow-fill down", 11, 9),
    );
    subSvg.append(defs);

    const subState = new Map(n.subnodes!.map((s) => [s.id, s.state]));
    for (const e of sublayout.edges) {
      if (e.points.length < 2) continue;
      const met = subState.get(e.from) === "done";
      const path = svgEl("path", {
        d: smoothPath(e.points),
        class: met ? "sub-edge met" : "sub-edge",
        "marker-end": met ? `url(#${prefix}-met)` : `url(#${prefix}-default)`,
      });
      path.dataset.from = e.from;
      path.dataset.to = e.to;
      subSvg.append(path);
    }

    const subNodesEl = el("div", "sub-nodes");
    for (const sn of n.subnodes!) {
      const sb = sublayout.boxes[sn.id];
      if (!sb) continue;
      const snEl = el("div", `subnode ${sn.state}${sn.ready ? " ready" : ""}`);
      snEl.dataset.parent = n.id;
      snEl.dataset.subid = sn.id;
      snEl.style.left = `${sb.x - sb.w / 2}px`;
      snEl.style.top = `${sb.y - sb.h / 2}px`;
      snEl.style.width = `${sb.w}px`;
      snEl.style.height = `${sb.h}px`;
      const stLabel = STATE_LABELS[effectiveStatus(sn)] ?? sn.state;
      snEl.title = `${n.id} / ${sn.id} [${stLabel}]${sn.owner ? ` (@${sn.owner})` : ""}\n${sn.cleanTitle}${sn.files.length ? `\nFiles: ${sn.files.join(", ")}` : ""}`;

      const sHead = el("div", "sub-head");
      sHead.append(el("span", "sub-dot"), el("span", "sub-code", sn.id));
      const sDesc = el("div", "sub-desc", sn.cleanTitle || sn.short);
      snEl.append(sHead, sDesc);

      snEl.addEventListener("pointerenter", (ev) => {
        ev.stopPropagation();
        hoveredSub = { parent: n.id, id: sn.id };
        applyHighlightAndFilters();
      });
      snEl.addEventListener("pointerleave", (ev) => {
        ev.stopPropagation();
        if (hoveredSub && hoveredSub.parent === n.id && hoveredSub.id === sn.id) {
          hoveredSub = null;
          applyHighlightAndFilters();
        }
      });
      subNodesEl.append(snEl);
    }

    vp.append(subSvg, subNodesEl);
    card.replaceChildren(hdr, vp);
    return;
  }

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
  const verified = sum?.verified ?? s.nodes.filter((n) => n.state === "verified").length;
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
  addSeg("verified", verified, "Verified (queued to land)");
  addSeg("verifying", verifying, "Verifying");
  addSeg("active", active, "Active");
  addSeg("ready", ready, "Ready");
  const pct = Math.round(((done + verified * 0.85 + verifying * 0.5) / total) * 100);
  progressText.textContent = `${done}/${total} done${verified > 0 ? ` · ${verified} verified` : ""} (${pct}%)`;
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
      : d.verified > 0
      ? "verified"
      : d.ready > 0
      ? "ready"
      : "unstarted";
    const btn = el("button", `doll-chip ${stateCls}${dollFilter === d.id ? " active-filter" : ""}`);
    btn.type = "button";
    btn.dataset.doll = d.id;
    btn.title = `${d.id} · ${d.name} (${d.done}/${d.total} done, ${d.verified} verified, ${d.verifying} verifying, ${d.active} active, ${d.ready} ready)`;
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
    ["Verified (queued to land)", "verified", s.nodes.filter((n) => n.state === "verified")],
    ["Ready next", "ready", s.nodes.filter((n) => n.ready)],
    ["Blocked", "blocked", s.nodes.filter((n) => n.state === "blocked")],
    ["Completed", "done", s.nodes.filter((n) => n.state === "done")],
  ];
  for (const [heading, cls, items] of sections) {
    if (items.length === 0) continue;
    const h = el("div", `queue-head ${cls}`, `${heading} (${items.length})`);
    queueBox.append(h);
    for (const n of items) {
      const row = el("button", `queue-item ${cls}${n.id === selected && !selectedSub ? " selected" : ""}`);
      row.type = "button";
      const topLine = el("div", "queue-top");
      topLine.append(el("b", "", n.id));
      if (n.owner && n.state !== "verified" && n.state !== "done") topLine.append(el("span", "queue-owner", `@${n.owner}`));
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
        if (hovered === n.id) hovered = null;
        if (hoveredSub && hoveredSub.parent === n.id) hoveredSub = null;
        applyHighlightAndFilters();
      });
      cards.set(n.id, card);
      nodeLayer.append(card);
    }
    const p = positions.get(n.id);
    card.style.display = p ? "" : "none";
    if (!p) continue;
    const sublayout = showSubDags ? lastLayout?.sublayouts?.[n.id] : undefined;
    const hasSub = Boolean(sublayout && (n.subnodes?.length ?? 0) > 0 && !hasTelemetry(n));
    card.className = `node ${n.state}${n.ready ? " ready" : ""}${n.awaitingBatch ? " awaiting" : ""}${hasSub ? " has-subdag" : ""}${n.id === selected && !selectedSub ? " selected" : ""}`;
    card.style.left = `${p.x - p.w / 2}px`;
    card.style.top = `${p.y - p.h / 2}px`;
    card.style.width = `${p.w}px`;
    card.style.height = `${p.h}px`;
    card.title = `${n.id}: ${n.title}${n.files.length ? `\nFiles: ${n.files.join(", ")}` : ""}`;
    const from = `${showSubDags ? "1" : "0"}|${drawnKey}|${JSON.stringify(n)}`;
    if (hasTelemetry(n) || filledFrom.get(n.id) !== from) {
      fill(card, n, s.now, sublayout);
      filledFrom.set(n.id, from);
    }
  }
  if (lastLayout) drawBands(lastLayout, s);
  applyHighlightAndFilters();

  if (!placed && positions.size > 0) {
    placed = true;
    fit(focusIds(), 0.95);
  }

  renderProgress(s);
  renderDollRibbon(s);

  const done = s.nodes.filter((n) => n.state === "done").length;
  const verified = s.nodes.filter((n) => n.state === "verified").length;
  const verifying = s.nodes.filter((n) => n.state === "verifying").length;
  const active = s.nodes.filter((n) => n.state === "active").length;
  const ready = s.nodes.filter((n) => n.ready).length;
  const deferred = s.nodes.filter((n) => n.state === "waiting").length;
  const blocked = s.nodes.filter((n) => n.state === "blocked").length;
  const awaiting = s.nodes.filter((n) => n.awaitingBatch).length;
  const retries = s.nodes.reduce((a, n) => a + n.retries, 0);
  const total = s.nodes.length;
  const waiting = total - done - verified - verifying - active - ready - deferred - blocked;

  counts.replaceChildren();
  stat(counts, "done", `${done}/${total}`);
  stat(counts, "verified", String(verified), verified > 0 ? "verified" : "");
  stat(counts, "verifying", String(verifying), verifying > 0 ? "verify" : "");
  stat(counts, "active", String(active), active > 0 ? "warn" : "");
  stat(counts, "ready", String(ready), ready > 0 ? "ready" : "");
  stat(counts, "waiting", String(waiting));
  if ((s.summary?.subnodeTotal ?? 0) > 0) {
    stat(counts, "modules", `${s.summary!.subnodeDone ?? 0}/${s.summary!.subnodeTotal}`);
  }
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
  if (selectedSub) showSubDetail(selectedSub.parent, selectedSub.id);
  else if (selected) void showDetail(selected);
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

function makeSubJumpChip(parentId: string, sn: SubNode): HTMLButtonElement {
  const st = effectiveStatus(sn);
  const b = el("button", `jump-chip ${st}`, sn.id);
  b.type = "button";
  b.title = `${sn.id}: ${sn.cleanTitle || sn.title}`;
  b.addEventListener("click", () => {
    selectSub(parentId, sn.id);
    fit([parentId], 1.15);
  });
  return b;
}

function showSubDetail(parentId: string, subId: string): void {
  const parent = nodeById.get(parentId);
  const sn = parent?.subnodes?.find((s) => s.id === subId);
  if (!parent || !sn) {
    detail.replaceChildren();
    return;
  }

  const heading = el("div", "detail-head");
  const backBtn = el("button", "back-chip", `← ${parent.id}`);
  backBtn.type = "button";
  backBtn.title = `Back to parent ${parent.id}`;
  backBtn.addEventListener("click", () => select(parent.id));
  heading.append(backBtn, el("h2", "", sn.id));
  const stKey = effectiveStatus(sn);
  heading.append(el("span", `chip ${stKey}`, STATE_LABELS[stKey] ?? stKey));

  detail.replaceChildren(heading, el("p", "detail-title", sn.cleanTitle || sn.title));

  const facts = el("div", "stats");
  stat(facts, "parent", parent.id);
  stat(
    facts,
    "owner",
    sn.state === "verified" ? "queued to land" : sn.owner ? `@${sn.owner}` : (parent.state !== "verified" && parent.owner ? `@${parent.owner}` : "none"),
  );
  stat(facts, "needs", String(sn.needs.length));
  stat(facts, "unblocks", String(sn.dependents.length));
  detail.append(facts);

  if (sn.files.length > 0) {
    const fRow = el("div", "detail-group");
    fRow.append(el("span", "group-label", "Files:"));
    const pills = el("div", "pill-list");
    for (const f of sn.files) pills.append(el("code", "file-pill", f));
    fRow.append(pills);
    detail.append(fRow);
  }
  const subMap = new Map((parent.subnodes ?? []).map((s) => [s.id, s]));
  if (sn.needs.length > 0) {
    const up = el("div", "detail-group");
    up.append(el("span", "group-label", `Intra-box prerequisites (${sn.needs.length}):`));
    const pills = el("div", "pill-list");
    for (const req of sn.needs) {
      const target = subMap.get(req);
      if (target) pills.append(makeSubJumpChip(parent.id, target));
    }
    up.append(pills);
    detail.append(up);
  }
  if (sn.dependents.length > 0) {
    const down = el("div", "detail-group");
    down.append(el("span", "group-label", `Intra-box unblocks (${sn.dependents.length}):`));
    const pills = el("div", "pill-list");
    for (const dep of sn.dependents) {
      const target = subMap.get(dep);
      if (target) pills.append(makeSubJumpChip(parent.id, target));
    }
    down.append(pills);
    detail.append(down);
  }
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
  if (selected !== id || selectedSub !== null) return;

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
  stat(facts, "owner", n.state === "verified" ? "queued to land" : n.owner ? `@${n.owner}` : "none");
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
  if ((n.subnodes?.length ?? 0) > 0) {
    const mRow = el("div", "detail-group");
    const doneCount = n.subnodes!.filter((s) => s.state === "done").length;
    mRow.append(el("span", "group-label", `Module sub-DAG (${doneCount}/${n.subnodes!.length} done):`));
    const pills = el("div", "pill-list");
    for (const sn of n.subnodes!) pills.append(makeSubJumpChip(n.id, sn));
    mRow.append(pills);
    detail.append(mRow);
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

function selectSub(parentId: string, subId: string): void {
  selected = parentId;
  selectedSub = { parent: parentId, id: subId };
  for (const [, card] of cards) card.classList.remove("selected");
  applyHighlightAndFilters();
  if (current) renderLiveQueue(current);
  showSubDetail(parentId, subId);
}

function select(id: string | null): void {
  selected = id;
  selectedSub = null;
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
