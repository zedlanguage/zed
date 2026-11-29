// Lays the plan out with d3-dag's Sugiyama layout, in the shape layout.ts
// gives the page (see Layout there).

import { coordCenter, decrossDfs, graph, layerSeparation, layeringSimplex, sugiyama, twolayerAgg } from "d3-dag";
import { narrow } from "./narrow.ts";
import type { BandRect, Graph, Layout, Point, SubGraph, SubLayout } from "./layout.ts";

const PAD = 20;
const GAP: [number, number] = [26, 54];

// The Sugiyama operators after layering (layers below), and whether narrow.ts
// places each layer again after d3-dag's coordinates.
export interface Operators { decross: any; coord: any; narrow: boolean }

// Complexity tradeoff, measured on the plan of 2026-11-10 (1,661 nodes, 2,580
// edges; load 19 to 37 on 32 cores) and on the 4,000-node test graph
// (synthetic.ts). Crossings are proper crossings of the drawn polylines.
// - Layering: network simplex (an integer program, under 1.5 s here and about
//   5 s at 4,000 nodes) gives 11,306 px of height and 3,868 dummies. Longest path
//   gives 11,528 px but 11,376 dummies, so every later step is slower and
//   edges run long.
// - Crossing reduction: optimal decrossing (decrossOpt, an integer program
//   over every pair in a layer) did not finish in 60 s. Two-layer sweeps with
//   the greedy order cost about 0.6 s per pass here and 5 s per pass at
//   4,000 nodes; 1, 2, 4 and 24 passes gave 23,397, 21,714, 21,300 and 20,979
//   crossings (narrowed). 4 is past the point where more passes stop paying.
//   The median order (twolayerAgg) gave 22,000 to 24,000 at the same cost.
//   Depth-first order alone gave 62,644.
// - Coordinates: simplex (the d3-dag default, a linear program over nodes and
//   dummies) and quadratic did not finish in 60 s. Greedy took 3 s here and
//   29 s at 4,000 nodes (57,580 px wide here, 218,872 there). Center is
//   linear but leaves edges slanting (36,640 px wide, 8.5 million px of
//   horizontal edge run). So the coordinates come from center and narrow.ts
//   places every layer again within the widest packed layer, as it does for
//   ELK: 33,742 x 11,306 px, 21,300 crossings, 5.5 million px of horizontal
//   edge run, 5.7 s in all, and 27 s at 4,000 nodes. ELK with narrow.ts gave
//   28,725 x 16,792 px, 26,871 crossings, 7.0 million px, 12 s, and 39 s at 4,000.
// - Layers (layers below, 2026-11-11, the author's rule): simplex, every
//   source moved directly above its highest child, nodes moved to the least
//   crowded layer of their slack while that keeps them in a layer with fewer
//   nodes than the one they left, and rows of more than 1.5 times the median
//   count split in two. On the plan of 2026-11-11 (1,690 nodes, 2,617
//   edges) simplex puts 139 nodes in its widest layer, 10 to 19 of its 104
//   hold about half the nodes, and the median layer has 17. Simplex already
//   puts every source directly above its highest child on the plan and the
//   test graphs, so that step moved nothing there. Measured at load 61 to 69
//   on 32 cores, all at once, so the times are rough; rows, the most boxes in
//   a row, the widest row in px, width x height px, crossings of the drawn
//   edges, total edge span in rows, time:
//                                 rows  most  widest  w x h px          cross  span    time
//     plan, before (width rule)    104   56   14,766  14,838 x 11,528  30,154   9,217  14.6 s
//     plan, counts, no split       104   28    9,026   9,178 x 11,602  35,432  21,882   5.4 s
//     plan, counts and split       128   21    6,136   6,364 x 14,146  33,705  28,495   8.1 s
//     500 nodes, before             47   13    3,454   3,660 x  6,128  17,862   4,687   4.1 s
//     500 nodes, counts             47   12    3,524   3,564 x  6,128  19,055   5,432   2.1 s
//     4,000 nodes, before          372   14    4,150   4,198 x 48,698 197,065  48,594  50.9 s
//     4,000 nodes, counts          372   12    4,340   4,508 x 48,698 220,417  72,660  24.1 s
//   "Before" is the width rule this replaces (moves priced by the sum of
//   squared layer widths in px plus edge span, penalty 1, 2026-11-10). No
//   row of the test graphs is long enough to split. On the plan the counts
//   take the widest row from 56 boxes to 21 and the picture from 14,838 px
//   wide to 6,364, for 12 % more crossings and three times the edge span
//   (count balancing moves nodes with no regard to their edges' length).
//   The times fell mostly through the crossing count of decrossSweeps below,
//   not the layering: balanced layers have about three times the pieces of
//   long edges, and d3-dag's count made the plan's layout take 35 s.
// - Edges shortened within full rows (balanceLayers below, the author's
//   spring rule, 2026-11-11), after the count balancing: on the live plan of
//   2026-11-11 (1,682 nodes, 2,650 edges, load 33 to 54) the crossings fell
//   from 32,032 to 30,454 and the edge span from 24,314 to 22,479 rows, at
//   126 rows and at most 27 boxes in a row both; 59 sources that sat more
//   than one row above their highest child with a row with room between now
//   sit as low as a row with room allows (0 left). 1 / (2K + 1), the weight
//   of the counts against the edge lengths, against 1, 1/4 and 1/16: 30,454,
//   31,472, 30,424 and 31,207 crossings, 22,479, 22,673, 22,473 and 22,481
//   rows of span, 0, 21, 3 and 0 such sources.
// - Sources pinned (2026-11-11, the author's rule: a source sits directly
//   above its highest child, never higher). balanceCounts and balanceLayers
//   moved sources like other nodes, up into emptier rows, and the earlier path
//   lowered only added sources, so in the final layers of the live plan of
//   2026-11-11 (1,707 nodes, 2,693 edges) 141 of 327 sources sat more than one
//   layer above their highest child (up to 22), and 173 in the drawn rows (up
//   to 45). Now (until 2026-11-13, see below) no balancing pass moves a source; lowerSources places them
//   after balanceCounts; balanceLayers leaves alone a source's only highest
//   child; and spreadSources moves a source together with its only highest
//   child out of a row over K. Old and new run at once, load 24 to 26, so the
//   times are rough; source gaps (largest), drawn rows, most boxes in a drawn
//   row, width x height px, crossings of the drawn edges, time:
//                           gaps     rows  most  w x h px          cross   time
//     live, before        141 (22)   135   25    6,190 x 14,296  31,220  3.1 s
//     live, after           0        113   30    8,104 x 11,964  26,275  2.7 s
//     plan, before        130 (23)   104   27    8,862 x 11,824  29,598  1.8 s
//     plan, after           0        105   28    8,756 x 11,930  25,983  2.6 s
//     4,000 nodes, before   0        372   15    4,444 x 48,698 196,145  8.1 s
//     4,000 nodes, after    0        372   15    4,594 x 48,698 200,045  8.3 s
//   The most boxes in a drawn row rise on the live plan from 25 to 30: 27
//   sources have SCALE-cover as their only child, so any layout under the rule
//   puts them in one row, and 3 over L1.41-harness sit in the same layer.
//   Crossings fall by 16 % on the live plan, as no source pulls long edges up,
//   and rise by 2 % on the 4,000-node graph. With sources pinned and nothing
//   else, the most boxes in a drawn row were 37 on the live plan; spreadSources
//   brought it to 30. Spreading once after the loop instead of inside it
//   broke the fixed point: an unchanged graph moved 1,400 of 1,661 nodes.
// - From an earlier layout (Layout.layers, fromPrevious and decrossSeeded
//   below): the layers start from the earlier ones instead of simplex, the
//   order in each layer from the earlier picture, and the layout runs once,
//   after the split. Measured on the live plan of 2026-11-11 (1,682 nodes)
//   and a plan-shaped graph of 4,000, at load 40 to 47 with up to three runs
//   at once, so the times are rough:
//     - From a layout from scratch, one node added: the plan 5.4 s against
//       7.8 s from scratch, 29,810 crossings against 29,984, 134 nodes whose
//       row or place among their row-mates changed; 4,000 nodes 18.4 s
//       against 8.6 s, 179,642 crossings against 195,770. The time is the
//       seeded passes, each removing a few crossings left by the sweeps from
//       scratch (twolayerAgg then greedy swaps), which greedy swaps alone
//       improve on.
//     - From that layout, the same graph: no node moved, the same crossings,
//       2.9 s and 5.6 s. One more node added: 12 of 1,683 nodes moved, 2.3 s,
//       29,818 crossings; 18 of 4,001, 5.0 s, 179,343 crossings. The page
//       lays each graph out from the last layout, so this is the usual case.
//     - With 5 % of the nodes changed (42 removed, 42 added with an edge from
//       and to nodes far apart), from a layout from scratch: 32,069 crossings
//       against 27,857 from scratch (the method before: 35,454 against
//       32,432); the layers keep 104 rows where the fresh layout has 101.
//   A layout from an earlier one depends on it, not only on the graph.
// - Wide rows staggered (2026-11-13, the author's rule: when a row is wide,
//   moving a node to a less full row comes before the spring of its edges,
//   at a cost growing with the square of the excess). The live plan of
//   2026-11-13 (2,077 nodes, 3,193 edges) had a drawn row of 52 boxes from
//   scratch, and 83 in the page's saved layout, whose K had fallen to 11 (see
//   layers). Now balanceLayers moves sources out of rows over K, as Q, the
//   sum of squared excesses, is lowered before F; makeRoom inserts the rows
//   they go to directly above the row they leave; and K from an earlier
//   layout is rounded to the nearest. Three methods were compared, each from
//   scratch, run several at once at load 36 to 51, so the times are rough:
//   (1) this one, (2) the pinned sources of a row over K dealt round-robin
//   over the ceil(c / K) rows above their child, after the loop, (3) the
//   split rule's limit lowered from 1.5 to 1 times the median. Drawn rows,
//   most boxes in a drawn row (most nodes in a layer), w x h px, crossings of
//   the drawn edges, edge span in layers, time:
//                          rows  most       w x h px          cross   span    time
//     live 13, before       138  52 (56)  14,470 x 15,206  35,112  20,014   7.4 s
//     live 13, (1)          139  27 (27)   8,962 x 15,312  33,379  25,165   4.4 s
//     live 13, (2)          135  36 (63)  11,148 x 14,962  35,913  20,248  10.3 s
//     live 13, (3)          154  52 (56)  14,542 x 16,828  36,697  21,587  10.9 s
//     plan, before          105  28 (32)   8,756 x 11,930  25,983  15,620   6.0 s
//     plan, (1)             117  24 (24)   7,638 x 13,202  22,900  17,266   3.6 s
//     plan, (2)             112  27 (36)   8,032 x 12,672  25,092  15,742   8.1 s
//     plan, (3)             141  28 (32)   8,828 x 15,820  25,314  17,945   8.6 s
//     live 11, before       113  30 (37)   8,914 x 12,630  26,373  16,774   5.8 s
//     live 11, (1)          125  25 (25)   7,702 x 13,902  25,021  17,885   3.4 s
//     500 nodes, all but (3) 47  15 (15)   3,600 x  6,128  18,084   4,977   1.0 to 1.7 s
//     500 nodes, (3)         50  11 (14)   3,520 x  6,446  18,784   5,395   2.0 s
//     4,000 nodes, before   372  15 (15)   4,594 x 48,698 200,045  53,645  12.0 s
//     4,000 nodes, (1)      376  15 (15)   4,660 x 49,122 200,982  53,904   9.7 s
//     4,000 nodes, (2)      372  15 (15)   4,594 x 48,698 200,045  53,645  14.2 s
//     4,000 nodes, (3)      378  11 (13)   4,000 x 49,218 210,488  55,127  18.2 s
//   (2) moves sources into rows already full (a layer of 63); (3) splits more
//   rows but cannot split a row of pinned sources further (splitRows splits
//   once). (1) leaves no layer over K on these graphs, takes the live plan
//   from 14,470 px wide to 8,962 at the same height, and has fewer crossings,
//   for 26 % more edge span; raised sources sit at most 3 layers above their
//   child (70 of them on live 13). Inserting the rooms only above the top
//   layer instead gave the same widest row within one (28), but 124 rows,
//   52,362 crossings, and sources up to 32 layers above their child. Letting
//   sources move with no room inserted left the 25 top layers of live 13 at
//   35 or 36 nodes. The saved layout of live 13 at K = 11 is discarded, as
//   METHOD in layout.ts changed.
export const operators: Operators = {
  decross: decrossSweeps([decrossDfs().topDown(true), decrossDfs().topDown(false)], 4),
  coord: coordCenter(),
  narrow: true,
};

// Edges to unknown nodes are dropped. d3-dag needs a graph without cycles, so
// a depth-first search in the input order reverses each edge back to a node on
// its path, and that edge is drawn upward, as ELK draws it. Two edges between
// the same pair of nodes (or one each way in a cycle) are laid out once and
// both drawn on that route. An edge from a node to itself is drawn as a loop
// on the node's right side.
// prev is the layering of an earlier layout (Layout.layers), from which the
// layers start instead of network simplex (see layers below), and prevAt its
// boxes' centers, from which the order in each layer starts (decrossSeeded
// below) and each node of a split row keeps the half it was in (splitRows).
export function d3dagLayout(g: Graph, ops: Operators = operators, prev?: Record<string, number>, prevAt?: Record<string, { x: number; y: number }>, prevEdges?: Layout["edges"], prevK?: number): Omit<Layout, "key"> {
  const hasSubdags = g.nodes.some((n) => n.subdag && n.subdag.nodes.length > 0);
  const hasGroups = g.nodes.some((n) => typeof n.group === "string" && n.group !== "");
  if (!hasSubdags && !hasGroups) {
    return layoutOnce(g, ops, prev, prevAt, prevEdges, prevK, false)!;
  }
  const sublayouts: Record<string, SubLayout> = {};
  const sizedNodes = g.nodes.map((n) => {
    if (!n.subdag || n.subdag.nodes.length === 0) return n;
    const { outerW, outerH, sublayout } = layoutSubDag(n.subdag, n.w, n.headerH ?? 96);
    sublayouts[n.id] = sublayout;
    return { ...n, w: outerW, h: outerH };
  });
  const sizedGraph: Graph = { nodes: sizedNodes, edges: g.edges };
  const base = layoutOnce(sizedGraph, ops, prev, prevAt, prevEdges, prevK, false)!;
  const result = hasGroups ? applyGroupBands(base, sizedNodes) : base;
  if (hasSubdags) result.sublayouts = sublayouts;
  return result;
}

// The boxes' centers of a layout, as a relayout reads them (prevAt).
const centers = (l: Omit<Layout, "key">) => Object.fromEntries(Object.entries(l.boxes).map(([id, b]) => [id, { x: b.x, y: b.y }]));

// One layout. With earlierOnly set it is the relayout that settles a layout
// from scratch (DAGVIEW-first-relayout-x, see the end of this function): it
// draws only from the earlier layout and returns undefined where a relayout
// would go back to scratch.
function layoutOnce(g: Graph, ops: Operators, prev: Record<string, number> | undefined, prevAt: Record<string, { x: number; y: number }> | undefined, prevEdges: Layout["edges"] | undefined, prevK: number | undefined, earlierOnly: boolean): Omit<Layout, "key"> | undefined {
  const known = new Map(g.nodes.map((n, i) => [n.id, i]));
  const edges = g.edges.filter(([a, b]) => known.has(a) && known.has(b));
  const out: number[][] = g.nodes.map(() => []);
  for (const [a, b] of edges) if (a !== b) out[known.get(a)!].push(known.get(b)!);
  const back = new Set<string>();
  // 0: not seen, 1: on the path, 2: finished.
  const mark = new Uint8Array(g.nodes.length);
  for (let r = 0; r < g.nodes.length; r++) {
    if (mark[r]) continue;
    const stack: [number, number][] = [[r, 0]];
    mark[r] = 1;
    while (stack.length) {
      const top = stack[stack.length - 1];
      const [v, i] = top;
      if (i === out[v].length) { mark[v] = 2; stack.pop(); continue; }
      top[1]++;
      const w = out[v][i];
      if (mark[w] === 1) back.add(`${v} ${w}`);
      else if (mark[w] === 0) { mark[w] = 1; stack.push([w, 0]); }
    }
  }
  // The pair of nodes an edge is laid out between, top to bottom, and whether it was turned.
  const pair = (a: string, b: string): [number, number, boolean] => {
    const s = known.get(a)!, t = known.get(b)!;
    return back.has(`${s} ${t}`) ? [t, s, true] : [s, t, false];
  };

  const dag = graph<{ id: string; w: number; h: number }, undefined>();
  const nodes = g.nodes.map((n) => dag.node({ id: n.id, w: n.w, h: n.h }));
  const links = new Map<string, any>();
  for (const [a, b] of edges) {
    if (a === b) continue;
    const [s, t] = pair(a, b);
    const k = `${s} ${t}`;
    if (!links.has(k)) links.set(k, dag.link(nodes[s], nodes[t]));
  }
  const index = new Map(nodes.map((n, i) => [n, i]));
  const parents = nodes.map((n) => [...n.parents()].map((p) => index.get(p)!));
  const children = nodes.map((n) => [...n.children()].map((c) => index.get(c)!));
  // sugiyama with the layers fixed: d3-dag 1.2.2 calls layering(graph,
  // layerSeparation) and takes the value returned as the last layer's index.
  const run = (y: Int32Array, decross: any) => sugiyama()
    .layering(() => { let last = 0; nodes.forEach((n, i) => { n.y = y[i]; last = Math.max(last, y[i]); }); return last; })
    .decross(decross)
    .coord(ops.coord)
    .nodeSize((n: any) => [n.data.w, n.data.h])
    .gap(GAP)(dag as any);
  const had = (n: any) => prev && prevAt && Object.hasOwn(prevAt, n.data.id) && Object.hasOwn(prev, n.data.id);
  // A piece of a long edge starts where the earlier drawing of that edge
  // crossed its layer's earlier height (the mean y of the layer's nodes), so
  // the seeded order is the earlier picture's order.
  const route = new Map<string, Point[]>();
  for (const e of prevEdges ?? []) {
    const p = e.points;
    if (e.from !== e.to && p.length) route.set(`${e.from} ${e.to}`, p[0].y <= p[p.length - 1].y ? p : [...p].reverse());
  }
  const alongIn = (rows: Int32Array) => {
    if (!prevAt || !prevEdges) return undefined;
    const sum = new Map<number, [number, number]>();
    nodes.forEach((n, i) => { if (had(n)) { const v = sum.get(rows[i]) ?? [0, 0]; v[0] += prevAt[n.data.id].y; v[1]++; sum.set(rows[i], v); } });
    return (s: number, t: number, l: number) => {
      const ids = [nodes[s].data.id, nodes[t].data.id];
      const p = route.get(`${ids[0]} ${ids[1]}`) ?? route.get(`${ids[1]} ${ids[0]}`);
      const h = sum.get(l);
      if (!p || !h) return NaN;
      const yy = h[0] / h[1];
      if (yy < p[0].y || yy > p[p.length - 1].y) return NaN;
      // The first point at or below yy, by binary search: a route has a point
      // in each layer it crosses, so a scan would be O(span) per piece and
      // O(span^2) per edge; this is O(log span) per piece.
      let lo = 1, hi = p.length - 1;
      while (lo < hi) { const mid = (lo + hi) >> 1; if (p[mid].y >= yy) hi = mid; else lo = mid + 1; }
      return p[lo - 1].x + ((yy - p[lo - 1].y) / (p[lo].y - p[lo - 1].y || 1)) * (p[lo].x - p[lo - 1].x);
    };
  };
  const groupOrder = orderedGroups(g.nodes);
  const groupRankMap = new Map(groupOrder.map((id, idx) => [id, idx]));
  const nodeGroupRanks = groupOrder.length > 1
    ? Int32Array.from(g.nodes, (n) => (n.group ? (groupRankMap.get(n.group) ?? -1) : -1))
    : null;
  const enforceGroups = (y: Int32Array): Int32Array =>
    nodeGroupRanks ? enforceGroupBands(y, nodeGroupRanks, parents, children) : y;

  const seedX = () => Float64Array.from(nodes, (n) => (had(n) ? prevAt![n.data.id].x : NaN));
  // Draws layers balanced at row limit rowLimitUsed, seeded from the earlier
  // layout or from scratch.
  const draw = (balancedRaw: Int32Array, rowLimitUsed: number, seeded: boolean): Omit<Layout, "key"> => {
    const balanced = enforceGroups(balancedRaw);
    // From an earlier layout the x that splitRows reads is the seeded one (see
    // seedPlaces), and the layout runs once, after the split; from scratch it
    // runs on the unsplit layers first to find x.
    // Complexity tradeoff: a run is a crossing reduction and a placement, about
    // 0.5 s on the plan of 2026-11-11 from a seed; the seeded x costs
    // O(n + m log d).
    let width = 0, height = 0;
    let x: Float64Array;
    if (seeded) x = seedPlaces(seedX(), parents, children);
    else {
      ({ width, height } = run(balanced, ops.decross));
      x = Float64Array.from(nodes, (n) => n.x);
    }
    // A node in the lower of the two rows its earlier layer was drawn in is 1,
    // in the upper or a row not split 0, and a node with no earlier place -1.
    let half: Int8Array | undefined;
    if (seeded) {
      const top = new Map<number, number>();
      for (const n of nodes) if (had(n)) top.set(prev![n.data.id], Math.min(top.get(prev![n.data.id]) ?? Infinity, prevAt![n.data.id].y));
      half = Int8Array.from(nodes, (n) => (had(n) ? (prevAt![n.data.id].y > top.get(prev![n.data.id])! ? 1 : 0) : -1));
    }
    const split = splitRows(balanced, x, half, parents, children, rowLimitUsed);
    // From an earlier layout, the rows after the split start from the earlier
    // picture in the same way, so that a relayout moves few nodes.
    if (seeded) {
      const rows = split ?? balanced;
      ({ width, height } = run(rows, decrossSeeded(index, x, rows, alongIn(rows))));
    } else if (split) ({ width, height } = run(split, decrossFrom(index, x, split)));

    // Left sides and tops, and each link's route from the source's bottom to
    // the target's top. d3-dag's points run from the source's center to the
    // target's center through one point in each layer between.
    let kids = nodes.map((n) => ({ id: n.data.id, x: n.x - n.data.w / 2, y: n.y - n.data.h / 2, width: n.data.w, height: n.data.h }));
    const routes = new Map<string, Point[]>();
    for (const [k, link] of links) {
      const p: Point[] = link.points.map(([x, y]: [number, number]) => ({ x, y }));
      const [s, t] = k.split(" ").map(Number);
      p[0] = { x: p[0].x, y: kids[s].y + kids[s].height };
      p[p.length - 1] = { x: p[p.length - 1].x, y: kids[t].y };
      routes.set(k, p);
    }
    let w = width;
    if (ops.narrow) {
      // narrow reads an ELK layout: each point in a layer between is a short
      // vertical run through the layer's middle, which it takes for an edge lane.
      const ks = [...links.keys()];
      const placed = narrow({
        children: kids,
        edges: ks.map((k, i) => {
          const [s, t] = k.split(" ").map(Number);
          const p = routes.get(k)!;
          return {
            id: `e${i}`, sources: [kids[s].id], targets: [kids[t].id],
            sections: [{ startPoint: p[0], endPoint: p[p.length - 1], bendPoints: p.slice(1, -1).flatMap((q) => [{ x: q.x, y: q.y - 1 }, { x: q.x, y: q.y + 1 }]) }],
          };
        }),
      });
      kids = placed.children;
      placed.edges.forEach((e, i) => {
        const sec = e.sections![0];
        routes.set(ks[i], [sec.startPoint, ...(sec.bendPoints ?? []), sec.endPoint]);
      });
      w = 0;
      for (const c of kids) w = Math.max(w, c.x + c.width);
      for (const p of routes.values()) for (const q of p) w = Math.max(w, q.x);
    }

    const boxes: Layout["boxes"] = {};
    for (const c of kids) boxes[c.id] = { x: c.x + c.width / 2 + PAD, y: c.y + c.height / 2 + PAD, w: c.width, h: c.height };
    const drawn: Layout["edges"] = [];
    for (const [a, b] of edges) {
      if (a === b) {
        const A = boxes[a], x = A.x + A.w / 2, d = GAP[0] / 2;
        drawn.push({ from: a, to: b, points: [{ x, y: A.y - 8 }, { x: x + d, y: A.y - 8 }, { x: x + d, y: A.y + 8 }, { x, y: A.y + 8 }] });
        continue;
      }
      const [s, t, flip] = pair(a, b);
      const p = routes.get(`${s} ${t}`)!.map((q) => ({ x: q.x + PAD, y: q.y + PAD }));
      if (flip) p.reverse();
      drawn.push({ from: a, to: b, points: p });
    }
    const kept: Record<string, number> = {};
    nodes.forEach((n, i) => { kept[n.data.id] = balanced[i]; });
    return { w: w + 2 * PAD, h: height + 2 * PAD, boxes, edges: drawn, layers: kept, rowLimit: rowLimitUsed };
  };

  // From an earlier layout with its K, the layers at that K (see layers) are
  // drawn from the earlier picture and kept if the drawing is within BAND and
  // the rows within ROOM of what the graph needs, so an unchanged graph keeps
  // its layout and a small change moves few nodes. Otherwise, and with no earlier layout, the graph is laid out from
  // scratch at the K fitLayers chooses, and drawn; while the drawing is
  // outside BAND, e (the drawn w/h over the estimate, shapeOf) corrects the
  // estimate and fitLayers chooses again. It stops at a K already drawn, or
  // when the estimate says the new K would come no nearer the band than the
  // best drawing so far (as for a graph whose longest path is too long for
  // the band), and keeps the drawing nearest the band (distance from it,
  // measured as a ratio; of equals the earlier). There are at most as many
  // drawings as values of K; from scratch the plans of 2026-11-10, 11 and 13
  // and the plan-shaped graphs of 500 and 4,000 nodes each took one.
  // The earlier layers are never kept outside the band: before, the rows
  // only grew (fromPrevious keeps at least the earlier number of layers) and K
  // only fell (see layersAt), so the page's relayouts drew the live plan
  // taller each time (1:21 on 2026-11-13). From scratch the rows can shrink
  // back toward the longest path.
  const size = sizesOf(nodes);
  const ratio = (l: Omit<Layout, "key">) => l.w / l.h;
  const old = prev ? fromPrevious(nodes.map((n) => (Object.hasOwn(prev, n.data.id) ? prev[n.data.id] : undefined)), parents, children) : null;
  let best: Omit<Layout, "key"> | undefined, e = 1;
  let base: Int32Array | undefined;
  const scratch = () => (base ??= scratchLayers(dag, nodes, parents, children));
  if (old) {
    const { y, K } = prevK === undefined ? fitLayers(old, size, parents, children, 1) : { K: scaledK(prevK, nodes.length, prev!), y: layersAt(old, parents, children, scaledK(prevK, nodes.length, prev!)) };
    const R = counts(y).length;
    // The settling relayout (earlierOnly) starts from layers fitLayers just
    // chose from scratch, which the bound would only check against themselves
    // at the cost of a second network simplex.
    if (earlierOnly || R <= ROOM * pathNodes(parents, children) || R <= ROOM * counts(fitLayers(scratch(), size, parents, children, 1).y).length) {
      best = draw(y, K, !!prevAt);
      if (!outside(ratio(best)) || earlierOnly) return best;
    }
  }
  if (earlierOnly) return undefined;
  scratch();
  const drawnAt = new Set<number>();
  for (;;) {
    const f = fitLayers(base!, size, parents, children, e);
    if (drawnAt.has(f.K) || (best && outside(f.ratio) >= outside(ratio(best)))) break;
    drawnAt.add(f.K);
    const l = draw(f.y, f.K, false);
    if (!best || outside(ratio(l)) < outside(ratio(best))) best = l;
    if (!outside(ratio(l))) break;
    e = ratio(l) / (f.ratio / e);
  }
  // DAGVIEW-first-relayout-x: the first relayout of an unchanged graph after
  // a layout from scratch kept the layers and K but moved boxes sideways (on
  // the 500-node synthetic graph the width went from 3,600 to 3,582 px), as
  // from scratch the order in each row starts from d3-dag's crossing
  // reduction (decrossFrom) and on a relayout from the earlier x (seedPlaces,
  // decrossSeeded). So the layout from scratch ends with that relayout of
  // itself, and the page's first relayout is then the second relayout of the
  // scratch drawing, which the tests found to be a fixed point.
  // Why the second relayout keeps the boxes (argument, not a proof): a
  // relayout from layout l keeps l's layers when they are the fixed point
  // layersAt reaches at their K (see layersAt). It sorts each row by l's x,
  // which, if narrow and the placement keep the order within each row, is the
  // order l was drawn in, and decrossSeeded then runs a pass of swaps from
  // that order; the order l was drawn in ended where a pass removed no
  // crossing, and the sweeps are deterministic, so the same pass removes none
  // again and is undone. The same order, layers and split give the same
  // placement. Unproved steps: that narrow keeps the order of boxes and
  // lanes within a row, and that splitRows, which reads x values and not only
  // the order, picks the same rows from l's narrowed x as from the x it was
  // drawn from. The tests check the result on the plan of 2026-11-10 and the
  // 500-node synthetic graph (aspect.test.ts, exact) and over 20 generations
  // (aspect-*.test.ts). If the relayout changes the layers or the height, or
  // leaves the band the scratch drawing was in, the scratch drawing is kept
  // as before.
  // Literature (P324, searched 2026-11-22 with allpapers-search, keyword
  // "incremental layered graph drawing stability mental map Sugiyama" and a
  // semantic query on relayouts of an unchanged graph, 245 and 250 hits, all
  // titles read): no paper states a relayout-is-a-fixed-point rule for
  // Sugiyama layouts. Nearest: S. Domroes and R. von Hanxleden, "Diagram
  // Control and Model Order for Sugiyama Layouts", arXiv:2406.11393 (2024),
  // which seeds crossing minimization with the input ("model") order so that
  // the result follows it, as decrossSeeded seeds from the earlier x; read:
  // title and metadata only, not the text. The incremental DynaDAG of S. C.
  // North ("Incremental Layout in DynaDAG", Graph Drawing 1995, LNCS 1027,
  // doi:10.1007/BFb0021828) also starts each relayout from the last drawing;
  // from memory, not found by the search and not checked.
  // Complexity tradeoff: one more seeded drawing per layout from scratch, a
  // crossing reduction and a placement (the scratch drawing runs two, on the
  // unsplit and on the split rows), plus fromPrevious and layersAt, O(n log n
  // + m) (see each); relayouts, which the page runs on every change, cost
  // the same as before. It skips the room bound of the earlier path (a second
  // network simplex; see there). Measured 2026-11-22 at load about 50 on
  // planLike(n, 2.7n): 0.98 s before and 1.32 s after at 1,000 nodes, 1.68 s
  // and 3.0 s at 2,000, the settling relayout most of the difference
  // (decrossSeeded runs its passes until one removes no crossing).
  const settled = layoutOnce(g, ops, best!.layers, centers(best!), best!.edges, best!.rowLimit, true);
  if (settled && JSON.stringify(settled.layers) === JSON.stringify(best!.layers) && settled.h === best!.h && outside(ratio(settled)) <= outside(ratio(best!))) return settled;
  return best!;
}

// The most rows an earlier layering keeps, as a multiple of the rows the
// graph needs: the larger of its longest path (in nodes) and the rows of a
// layout from scratch at the K fitLayers chooses. fromPrevious never gives
// rows back (it keeps at least the earlier number), so without this bound the
// rows grow with each relayout while the drawing stays in BAND: on the
// plan-shaped graph of 500 nodes 48 rows became 60 in 20 relayouts (longest
// path 46), its edges longer by as much. 1.25 is the bound the task set
// (row count at most 1.25 x the longest path, or the count the shape needs);
// it leaves room for the earlier layers to hold while nodes come and go.
const ROOM = 1.25;

// A topological order by Kahn's algorithm: the nodes with no parent first, then
// each node once all its parents are placed. The first `len` entries of `order`
// are placed; on a graph with a cycle the nodes on it and after it are not, and
// `order` holds 0 past `len`. `edges` counts the edges out of the placed nodes.
// Complexity: O(n + m).
export function topoOrder(parents: number[][], children: number[][]): { order: Int32Array; len: number; edges: number } {
  const n = parents.length, order = new Int32Array(n), waiting = Int32Array.from(parents, (p) => p.length);
  let len = 0, edges = 0;
  for (let i = 0; i < n; i++) if (!waiting[i]) order[len++] = i;
  for (let k = 0; k < len; k++) for (const c of children[order[k]]) { edges++; if (--waiting[c] === 0) order[len++] = c; }
  return { order, len, edges };
}

// The number of nodes on the longest path, by a topological order.
// Complexity: O(n + m).
export function pathNodes(parents: number[][], children: number[][]): number {
  const { order, len } = topoOrder(parents, children), depth = new Int32Array(parents.length).fill(1);
  let most = 0;
  for (let k = 0; k < len; k++) {
    const v = order[k];
    most = Math.max(most, depth[v]);
    for (const c of children[v]) depth[c] = Math.max(depth[c], depth[v] + 1);
  }
  return most;
}

// How far w/h r lies outside BAND, as a ratio: 0 inside, log(BAND[0] / r)
// below and log(r / BAND[1]) above, so that 1:5 and 2:1 (a factor of two
// from the band's ends) count alike.
function outside(r: number): number {
  return Math.max(0, Math.log(BAND[0] / r), Math.log(r / BAND[1]));
}

// The shape the author asked for (2026-11-13): "find some sort of constraint
// that forces the DAG into an approximately 1:2 w:h ratio", and then "1:2.5 is
// also acceptable". So the drawn width over height (Layout.w / Layout.h) is
// held to [0.4, 0.6], and 0.4 counts as fully inside, not as its edge. A
// layout outside the band is corrected toward 1:2 (TARGET); one inside it is
// kept, and rows are never inserted only to move w/h from 0.4 toward 0.5.
// Within the band fewer rows would be better still (shorter edges, fewer
// crossings), but finding the largest K within it took probes growing with
// log K (see fitLayers), so the first K found within it is kept. A graph
// whose longest path alone makes it taller than 1:2.5 is drawn with the
// fewest rows the layering gives (the nearest shape it can reach).
export const BAND: [number, number] = [0.4, 0.6];
const TARGET = 0.5;

// The layers, top = 0, every edge going down at least one layer, every source
// (no parents, some children) exactly one layer above its highest child unless
// that layer holds K nodes, and K, the row limit they were balanced at.
// From an earlier layering with its K (prev, prevK) they start from it
// (fromPrevious, which puts an added source directly above its highest
// child), at K = prevK times the number of nodes over the earlier number,
// rounded to the nearest: for an unchanged graph the same layers and K.
// Otherwise they start from base layers (scratchLayers, or fromPrevious when
// prev comes without a K) and K is chosen for the shape (fitLayers).
// d3dagLayout then draws them and, if the drawing is outside BAND, lays the
// graph out from scratch with K corrected by the drawn shape.
export function layers(dag: any, nodes: any[], parents: number[][], children: number[][], prev?: Record<string, number>, prevK?: number, work?: Work): { y: Int32Array; K: number } {
  const old = prev ? fromPrevious(nodes.map((n) => (Object.hasOwn(prev, n.data.id) ? prev[n.data.id] : undefined)), parents, children, work) : null;
  if (old && prevK !== undefined) {
    const K = scaledK(prevK, nodes.length, prev!);
    return { y: layersAt(old, parents, children, K, work), K };
  }
  const base = old ?? scratchLayers(dag, nodes, parents, children, work);
  const { y, K } = fitLayers(base, sizesOf(nodes), parents, children, 1, work);
  return { y, K };
}

// The earlier row limit for n nodes: prevK times n over the earlier number of
// nodes, rounded to the nearest, so a one-node change keeps K both ways (it
// was rounded down until 2026-11-13, and each removed and re-added node took
// one off it).
function scaledK(prevK: number, n: number, prev: Record<string, number>): number {
  return Math.max(1, Math.round((prevK * n) / Object.keys(prev).length));
}

// Box widths and heights by node index.
function sizesOf(nodes: any[]): { w: Float64Array; h: Float64Array } {
  return { w: Float64Array.from(nodes, (n) => n.data.w), h: Float64Array.from(nodes, (n) => n.data.h) };
}

// Layers from scratch, before any row limit: network simplex, then nodes other
// than sources moved to less crowded layers until none can (balanceCounts),
// then every source put directly above its highest child (lowerSources).
// None of it depends on K, so fitLayers tries every K from the same base.
export function scratchLayers(dag: any, nodes: any[], parents: number[][], children: number[][], work?: Work): Int32Array {
  // network simplex is d3-dag's and its steps are not counted.
  layeringSimplex()(dag, layerSeparation);
  const y = Int32Array.from(nodes, (n) => n.y);
  balanceCounts(y, parents, children, undefined, work);
  lowerSources(y, parents, children, work);
  return y;
}

// The layers at row limit K from base (left as it is): makeRoom inserts empty
// layers above each row over K, then, until neither moves a node, nodes move
// to less full rows and to shorten their edges into rows with room
// (balanceLayers) and sources move with their only highest child out of rows
// over K (spreadSources); last, empty layers are dropped (compactLayers),
// which keeps the order of the layers.
// The two rules of the author's and how they meet (see balanceLayers): a
// source sits directly above its highest child (2026-11-11), and a row over K
// sheds nodes into less full rows before any edge is shortened (2026-11-13).
// The second overrides the first only for rows over K. A source leaves the
// row above its child only to leave a row over K, for a row with room further
// up, and the spring of its edge brings it back down whenever a row nearer
// its child has room; spreadSources moves a source only with its only
// highest child. balanceLayers never moves a source's only highest child
// (another highest child may move, as one stays), and a child moving up to
// the layer below a source becomes one of its highest children.
// lowerSources runs only from scratch: on the earlier path it would put back
// every source that left a row over K, refilling that row, and the passes
// would then move different sources out of it, so an unchanged graph would
// not keep its layers. A source whose child moved since is brought down by
// balanceLayers instead, as far as rows with room allow.
// An unchanged graph keeps its layers: they are a fixed point at their K,
// balanceLayers and spreadSources each making no move, and makeRoom inserts
// nothing where no row is over K. With balanceCounts on the earlier path too
// it did not: from an unchanged graph 14 nodes moved.
// Until 2026-11-13 a second, outer loop lowered K to the split rule's limit
// of the result (1.5 x the median count, rowLimit in d3dag.test.ts) and ran again whenever
// that was below K. The rows makeRoom inserts lower the median, so K only
// fell, and the next layout started from that K: on the live plan K went
// from 27 to 4 over the page's relayouts, 774 rows against a longest path of
// 114, 3,868 x 82,548 px (w/h 0.047), edge spans median 8, 90th percentile
// 181 and max 703 rows. Its only purpose was to keep rows under the split
// limit; K now comes from the shape, so the loop is gone.
// Complexity tradeoff: the loop alternates balanceLayers and spreadSources
// (see each for its cost) and ends as both lower the same (Q, F) (see
// spreadSources); makeRoom is O(n + L) and inserts at most n / K layers. Each
// call ends where it can move nothing, so the loop stops at the first call
// after the first that moves nothing (returns 1); until
// DAGVIEW-spread-scaling it ran pairs until a pair moved nothing, one call
// more, which changes no layer. Measured then, on the plan and the live plan
// of 2026-11-11 the loop ran 4 pairs in all, with 11 passes of balanceLayers
// (384 to 417 moves, 56 to 69 ms) and 9 to 10 of spreadSources (28 to 36
// moves, 45 ms); on the plan-shaped graph of 4,000 nodes 2 pairs, 6 and 2
// passes. On the wide family of aspect.test.ts, with K growing with n,
// layersAt now grows 9.2 to 10.2 times in steps at 8n (d3dag.test.ts).
// DAGVIEW-relayout-stable: one round (layersOnce) can end with a row still
// over K, and a round from its result then inserted rows again and moved
// nodes into them: on fanIn(40) of d3dag.test.ts (a spine whose layers hold 11
// nodes that no move can take out, K = 11) a row of 12 was left, and the
// page's first relayout of the unchanged graph moved 201 nodes down a row.
// So rounds run from the result while a row is over K and the round lowers
// Q, the sum over rows of max(0, c - K)^2 (balanceLayers' Q).
// Why the result is the layers a relayout of the unchanged graph gives: a
// relayout reads them through fromPrevious, which keeps a layering in which
// every edge goes down (see fromPrevious), and then runs layersAt at the same
// K. If no row is over K, makeRoom inserts nothing, and balanceLayers and
// spreadSources make no move, as the round that gave y ended where neither
// could move and compactLayers removed only empty layers, which no move
// reads (layersAt's comment above); so the round gives y back, and the loop
// below makes no round. Unproved sub-case: the loop stops at a round that
// leaves a row over K and does not lower Q; then a relayout's round can still
// move nodes. It ends: Q is a nonnegative integer and each kept round lowers
// it, so there are at most Q(first round) + 1 rounds after the first.
// Complexity tradeoff: each round costs what layersAt cost before (above);
// the bound Q + 1 on the rounds is not O(log n), and a graph whose rounds each
// lower Q by one would cost O(Q) rounds. On the graphs measured (fanIn(40) and
// fanIn(80), the plans of 2026-11-10 and 2026-11-13, the plan-shaped graphs)
// there are at most two rounds; the steps at n and 8n of the scaling tests in
// aspect.test.ts and d3dag.test.ts include the extra rounds. A round that
// only checked the layers left by the first would not be enough: here the
// second round lowered Q from 1 to 0.
export function layersAt(base: Int32Array, parents: number[][], children: number[][], K: number, work?: Work): Int32Array {
  let y = layersOnce(base, parents, children, K, work);
  let q = excess(y, K);
  while (q > 0) {
    const z = layersOnce(y, parents, children, K, work);
    const r = excess(z, K);
    if (r >= q) break;
    y = z;
    q = r;
  }
  return y;
}

// balanceLayers' Q for layers y at K: the sum over rows of max(0, c - K)^2.
function excess(y: Int32Array, K: number): number {
  let q = 0;
  for (const c of counts(y)) if (c > K) q += (c - K) * (c - K);
  return q;
}

// One round of layersAt (see its comment above for the rounds).
function layersOnce(base: Int32Array, parents: number[][], children: number[][], K: number, work?: Work): Int32Array {
  const y = Int32Array.from(base);
  makeRoom(y, K, work);
  // Each call ends where it can move nothing, so once a call after the first
  // moves nothing (returns 1, or 0 for no nodes), neither can move: the other
  // ended at these same layers.
  for (let k = 0; ; k++) if ((k % 2 ? spreadSources(y, parents, children, K, undefined, undefined, work) : balanceLayers(y, parents, children, K, undefined, undefined, work)) <= 1 && k > 0) break;
  compactLayers(y, work);
  return y;
}

// The width and height the page would draw layers y at, estimated without
// drawing (a drawing costs a crossing reduction and a placement, 0.5 to 3 s
// on the live plan): the rows splitRows draws (with the nodes in index order
// for x), each row's height its tallest box with GAP[1] between rows, and the
// width that of the widest row packed as narrow.ts packs it, the box widths
// with GAP[0] between them and LANE for each edge passing through the row.
// The estimate ignores the order of nodes and lanes in a row (a lane between
// two boxes takes 16 px of the 26 between them in narrow.ts), so d3dagLayout
// corrects it by the drawn shape (see fitLayers). Measured against the
// drawing on the live plan of 2026-11-13, the plan of 2026-11-10 and the
// plan-shaped graph of 500 nodes at K from 6 to 50: the height exact, the
// width 1 to 5 percent over (drawn over estimated w/h 0.957 to 0.991), and 9
// percent over on the 500-node graph at K = 6 (0.912).
// Complexity tradeoff: O(n log n + m), the sorts of splitRows and one pass
// over the edges with a difference array for the lanes; counting each edge's
// lanes row by row would cost the total edge span, O(m L).
const LANE = 8;
export function shapeOf(y: Int32Array, size: { w: ArrayLike<number>; h: ArrayLike<number> }, parents: number[][], children: number[][], work?: Work, minLimit = 0): { w: number; h: number } {
  const n = y.length;
  if (!n) return { w: 2 * PAD, h: 2 * PAD };
  const rows = splitRows(y, Int32Array.from({ length: n }, (_, i) => i), undefined, parents, children, minLimit) ?? y;
  let R = 0;
  for (const v of rows) R = Math.max(R, v + 1);
  const sum = new Float64Array(R), tall = new Float64Array(R), count = new Int32Array(R), lanes = new Int32Array(R + 1);
  let m = 0;
  for (let i = 0; i < n; i++) {
    const r = rows[i];
    sum[r] += size.w[i];
    tall[r] = Math.max(tall[r], size.h[i]);
    count[r]++;
    for (const c of children[i]) { m++; if (rows[c] > r + 1) { lanes[r + 1]++; lanes[rows[c]]--; } }
  }
  let w = 0, h = GAP[1] * (R - 1), run = 0;
  for (let r = 0; r < R; r++) {
    run += lanes[r];
    w = Math.max(w, sum[r] + GAP[0] * (count[r] - 1) + LANE * run);
    h += tall[r];
  }
  // splitRows sorts the counts and each split row: about n log2 n comparisons.
  if (work) work.steps += 3 * n + m + 2 * R + Math.ceil(n * Math.log2(n + 1));
  return { w: w + 2 * PAD, h: h + 2 * PAD };
}

// The layers from base at a row limit K whose estimated w/h, times e (the
// drawn w/h over the estimate, measured by d3dagLayout; 1 before any
// drawing), lies within BAND, K at most the most nodes in a layer of base,
// beyond which makeRoom inserts nothing. A larger K means fewer, fuller rows,
// so w/h grows with K. If even the largest K is under BAND[0] (a longest path
// too long for the band), that K is taken: the fewest rows, the nearest
// shape; if no K lands within BAND (w/h jumps over it between two adjacent
// K), of those two K the one whose estimate lies nearer the band (by
// outside), the smaller on a tie. Until DAGVIEW-shape-edges (c) it was always
// the smaller, under the band: on fanIn(0) of d3dag.test.ts, a spine whose
// layers each hold 11 boxes that cannot move, K = 10 split every layer, 80
// rows at w/h 0.183, where K = 11 draws 41 rows at 0.602; fanIn(200) went
// from 99 rows at 0.367 to 61 at 0.653. Both K are probed already (the
// larger only if it is at most the widest layer, beyond which it is not
// tried), so the choice costs no probe.
// The first probe is at the K where boxes of the mean size give w/h = TARGET,
// in rows of K boxes and max(rows of base, n / K) rows, by bisection on that
// formula. The estimate ignores the lanes of edges passing through a row, so
// it guesses too large a K (32 for 25 and 92 for 68 on the graphs of the
// scaling test in aspect.test.ts). Each probe outside BAND narrows the
// interval (K_lo, known under BAND or 1; K_hi, known over it or past the
// largest K), and the next probe is where w/h ~ K^2 from this probe puts
// TARGET, K' = K sqrt(TARGET / (w/h)), within the interval; after two probes
// in a row that did not halve it, its middle. w/h is not monotone in K in
// theory (balanceLayers is a heuristic), so the result is not proven the
// nearest; d3dagLayout checks the drawing.
// Complexity tradeoff: each probe is a layersAt and a shapeOf, O((n + m) log
// L) per balancing pass. Trying every K would be O(K_max) probes: 29.8 times
// the steps at 8n in the scaling test (the negative control). Bisection for
// the largest K within BAND, the first version of this, needs O(log K_max)
// probes: 8 at 4,000 nodes and 10 at 32,000, 13.6 times the steps, over the
// limit of 10.5. Stopping at the first probe within BAND took 3 probes at
// 4,000, 8,000, 32,000 and 64,000 nodes, 9.16 times the steps at 8n, and
// one drawing from scratch on the plans of 2026-11-10, 11 and 13. It gives
// up some rows within the band: K 23 against 25 (w/h 0.487 against 0.595)
// at 4,000 nodes, 64 against 68 at 32,000.
export function fitLayers(base: Int32Array, size: { w: ArrayLike<number>; h: ArrayLike<number> }, parents: number[][], children: number[][], e: number, work?: Work): { y: Int32Array; K: number; ratio: number } {
  const n = base.length;
  const probed = new Map<number, { y: Int32Array; ratio: number }>();
  const probe = (K: number) => {
    let p = probed.get(K);
    if (!p) {
      const y = layersAt(base, parents, children, K, work);
      const s = shapeOf(y, size, parents, children, work, K);
      probed.set(K, (p = { y, ratio: (e * s.w) / s.h }));
    }
    return p;
  };
  const c = counts(base);
  let most = 1, wide = 0, tall = 0;
  for (const v of c) most = Math.max(most, v);
  for (let i = 0; i < n; i++) { wide += size.w[i]; tall += size.h[i]; }
  const pitchW = n ? wide / n + GAP[0] : 1, pitchH = n ? tall / n + GAP[1] : 1;
  const guessed = (K: number) => (e * K * pitchW) / (Math.max(c.length, Math.ceil(n / K)) * pitchH);
  // The guess grows with K: the largest K in [1, most] where it is at most
  // TARGET, by bisection on the formula.
  let a = 1, b = most;
  while (a < b) { const k = (a + b + 1) >> 1; if (guessed(k) <= TARGET) a = k; else b = k - 1; }
  if (work) work.steps += n + c.length + Math.ceil(Math.log2(most + 1));
  let lo = 1, hi = most + 1, K = a, slow = 0;
  for (;;) {
    const width = hi - lo, r = probe(K).ratio;
    if (r >= BAND[0] && r <= BAND[1]) return { K, ...probe(K) };
    if (r < BAND[0]) lo = K; else hi = K;
    if (hi - lo <= 1) break;
    // w/h ~ K^2 put at TARGET from this probe, or, after two probes in a row
    // that did not halve the interval, its middle.
    slow = 2 * (hi - lo) > width ? slow + 1 : 0;
    K = Math.min(hi - 1, Math.max(lo + 1, slow >= 2 ? (lo + hi) >> 1 : Math.round(K * Math.sqrt(TARGET / r))));
  }
  if (hi <= most && outside(probe(hi).ratio) < outside(probe(lo).ratio)) return { K: hi, ...probe(hi) };
  return { K: lo, ...probe(lo) };
}

// The node count of each layer of y (top at its least value).
function counts(y: Int32Array): Int32Array {
  let top = Infinity, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const c = new Int32Array(y.length ? bottom - top + 1 : 0);
  for (const v of y) c[v - top]++;
  return c;
}

// Layers for the graph from an earlier layering, old[i] being node i's
// earlier layer or undefined for a node added since; null when no node has
// one. With the earlier top layer as layer 0 and H the larger of the earlier
// number of layers and the number of nodes on the longest path, each node has
// an earliest layer (the nodes on the longest path from a source to it, less
// one) and a latest (H - 1 less the nodes on the longest path from it to a
// sink). Each node's earlier layer is moved into that range, and then, in
// topological order, below its lowest parent if an edge added (or turned)
// since would point up or sideways; that pushes it and, by the same rule, its
// descendants down. An added node starts at its earliest layer. Last, an added
// source goes one layer above its highest child.
// The layers stay within H: a node's layer is at most its latest, as its
// moved earlier layer is, and its parents' layers are at most their latest,
// which are below its own. Without the range an added edge from a deep node to
// a high one pushed the high one's descendants below the deep one: on a
// plan-shaped graph of 4,000 nodes one such edge took 372 layers to 694 (a
// layout from scratch has 372) and the layout from 10 s to 32 s. A valid
// earlier layering of an unchanged graph lies within the range already, so it
// is kept. Removed nodes and edges need nothing: removing one never makes an
// edge point up.
// Complexity tradeoff: O(n + m) for a topological order and three sweeps over
// every edge. A worklist from the added edges alone would touch only the nodes
// pushed down, but finding the added edges (a set difference with the earlier
// graph) is O(n + m) already, and the range needs every longest path, so it
// would not change the order of the cost; the balancing passes after it cost
// O((n + m) log L) each.
export function fromPrevious(old: (number | undefined)[], parents: number[][], children: number[][], work?: Work): Int32Array | null {
  const n = old.length;
  let top = Infinity, bottom = -Infinity;
  for (const v of old) if (v !== undefined) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  if (top === Infinity) return null;
  const { order, edges: m } = topoOrder(parents, children);
  const early = new Int32Array(n), late = new Int32Array(n);
  let H = bottom - top + 1;
  for (const v of order) for (const c of children[v]) early[c] = Math.max(early[c], early[v] + 1);
  for (const v of order) H = Math.max(H, early[v] + 1);
  late.fill(H - 1);
  for (let k = n - 1; k >= 0; k--) { const v = order[k]; for (const c of children[v]) late[v] = Math.min(late[v], late[c] - 1); }
  const y = new Int32Array(n);
  for (const v of order) {
    const was = old[v];
    let at = was === undefined ? early[v] : Math.min(Math.max(was - top, early[v]), late[v]);
    for (const p of parents[v]) at = Math.max(at, y[p] + 1);
    y[v] = at;
  }
  for (let i = 0; i < n; i++) {
    if (old[i] !== undefined || parents[i].length || !children[i].length) continue;
    let hi = Infinity;
    for (const c of children[i]) hi = Math.min(hi, y[c]);
    y[i] = hi - 1;
  }
  // Eight sweeps over the nodes and at most four over the edges.
  if (work) work.steps += 8 * n + 4 * m;
  return y;
}

// Puts every source (a node with no parents) one layer above its highest
// child. A source's children are not sources, so moving one source changes no
// other source's place, and one pass in any order gives every source its
// place. A node with neither parents nor children stays where it is.
// Returns the number of sources moved.
export function lowerSources(y: Int32Array, parents: number[][], children: number[][], work?: Work): number {
  let moved = 0, steps = y.length;
  for (let i = 0; i < y.length; i++) {
    if (!isSource(i, parents, children)) continue;
    let hi = Infinity;
    steps += children[i].length;
    for (const c of children[i]) hi = Math.min(hi, y[c]);
    if (y[i] !== hi - 1) moved++;
    y[i] = hi - 1;
  }
  if (work) work.steps += steps;
  return moved;
}

// Elementary steps, for the scaling tests (d3dag.test.ts, decross.test.ts):
// a function given one adds to steps the work it did, each node or edge read,
// each layer of a linear sweep, each node of a segment tree visited and each
// comparison of a sort. The tests compare the steps at n and 8n instead of the
// time: under parallel load a time ratio at 32,000 nodes measured cache and
// CPU contention as much as the algorithm (a plain O(n + m) pass reached 13
// to 28 times at 8n, against 11 alone; batch 133, 2026-11-11). Unused, it
// costs a local integer count in each loop and one test at the end.
export interface Work { steps: number }

// A source here is a node with no parents and at least one child: lowerSources
// puts it directly above its highest child, balanceCounts never moves it, and
// balanceLayers moves it only out of a row over K or, with the spring of its
// edges, down toward that child (see balanceLayers).
function isSource(i: number, parents: number[][], children: number[][]): boolean {
  return !parents[i].length && children[i].length > 0;
}

// Moves nodes other than sources, one at a time, into the least crowded layer
// of their slack, the layers below their lowest parent and above their highest
// child within the current top and bottom layers, so every edge still goes
// down and the number of layers does not grow. Sources are neither moved nor
// counted: lowerSources places them afterward, directly above their highest
// child, wherever that is, so the slack of a child of a source starts at layer
// 1, leaving layer 0 for the source. With c[l] the number of other nodes in
// layer l, node i
// moves from layer a to the layer b of its slack with the fewest nodes only
// if c[b] + 1 < c[a]: it then lands in a layer that, with it, still holds
// fewer nodes than the layer it left did. Of several layers with the fewest
// nodes it takes the one that shortens its edges most (the topmost if it has
// more parents than children, the bottommost if fewer), and with as many
// parents as children, the nearest (the upper one of two equally near).
// Each pass takes the nodes of the most crowded layers first, as counted at
// the pass's start, and passes repeat until one moves nothing; it returns the
// number of passes. onMove, if given, sees each move, for tests. Taking the
// nodes in index order instead gave the same widest layers but more total edge
// span: 22,144 against 21,788 layers on the plan of 2026-11-11 and 100,152
// against 68,875 on the 4,000-node test graph.
//
// It ends: a move changes sum c[l]^2 by (c[b] + 1)^2 - c[b]^2 + (c[a] - 1)^2 -
// c[a]^2 = 2 (c[b] - c[a] + 1) <= -2. That sum is an integer between n^2 / L
// and n^2 (n nodes, L layers), so there are at most (S0 - n^2 / L) / 2 moves,
// S0 the sum at the start, and at most one pass more than moves. No pass count
// is set.
//
// Complexity tradeoff: scanning each node's slack costs O(n L) per pass, as
// the slack can span every layer. A segment tree over c answers the least count
// in a range and the first or last layer at or below a count in O(log L), and
// a move updates it in O(log L), so a pass costs O((n + m) log L). The bound on
// moves above is quadratic in n in the worst case (a sum near n^2 when most
// nodes start in one layer), but the passes measured are few: 12 passes and
// 1,428 moves on the plan of 2026-11-10 (1,661 nodes, sum of squares of the
// nodes other than sources 63,883 to 20,807) and 3 and 90 on the plan-shaped
// graph of 1,000 nodes. Counting sources too, before they were left alone: 13
// and 1,936 on the same plan, 3 and 82 at 1,000 nodes. The scaling test in
// d3dag.test.ts counts its steps (Work) at 4,000 and 32,000 nodes.
export function balanceCounts(y: Int32Array, parents: number[][], children: number[][], onMove?: (i: number, from: number, to: number) => void, work?: Work): number {
  const n = y.length;
  if (!n) return 0;
  let top = Infinity, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const L = bottom - top + 1;
  const c = countsFor(L, work);
  for (let i = 0; i < n; i++) if (!isSource(i, parents, children)) c.add(y[i] - top, 1);
  // A pass reads every node and the edges of every node other than a
  // source: perPass steps, the same in each pass, so the loop below counts
  // nothing per node (see Work).
  let perPass = 4 * n;
  if (work) for (let i = 0; i < n; i++) if (!isSource(i, parents, children)) perPass += parents[i].length + children[i].length;
  let passes = 0, steps = 2 * n;
  for (let moved = true; moved;) {
    moved = false;
    passes++;
    // The nodes of the most crowded layers first, as counted at the start of
    // the pass, by a counting sort (O(n + L)); in index order within a count.
    const start = new Int32Array(n + 2);
    for (let i = 0; i < n; i++) start[n - c.at(y[i] - top) + 1]++;
    for (let k = 1; k <= n + 1; k++) start[k] += start[k - 1];
    const order = new Int32Array(n);
    for (let i = 0; i < n; i++) order[start[n - c.at(y[i] - top)]++] = i;
    steps += perPass;
    for (const i of order) {
      if (isSource(i, parents, children)) continue;
      const a = y[i] - top;
      let lo = 0, hi = L - 1;
      for (const q of parents[i]) lo = Math.max(lo, isSource(q, parents, children) ? 1 : y[q] - top + 1);
      for (const k of children[i]) hi = Math.min(hi, y[k] - top - 1);
      const m = c.min(lo, hi);
      if (m + 1 >= c.at(a)) continue;
      const d = parents[i].length - children[i].length;
      let b: number;
      if (d > 0) b = c.first(lo, hi, m);
      else if (d < 0) b = c.last(lo, hi, m);
      else {
        const up = a > lo ? c.last(lo, a - 1, m) : -1;
        const down = a < hi ? c.first(a + 1, hi, m) : -1;
        b = up < 0 ? down : down < 0 || a - up <= down - a ? up : down;
      }
      c.add(a, -1);
      c.add(b, 1);
      y[i] = b + top;
      onMove?.(i, a + top, b + top);
      moved = true;
    }
  }
  if (work) work.steps += steps;
  return passes;
}

// Moves nodes, one at a time, within their slack (the layers below their
// lowest parent and above their highest child, within layer 0, or the top
// layer if it is above 0, and the bottom layer), so every edge still goes down
// and the number of layers does not grow. A node that is the only highest
// child of a source (the one child in the layer directly below it) is not
// moved, so a source directly above its highest child stays there unless it
// moves itself.
// Two rules of the author's, and how they meet. The source rule (2026-11-11):
// a source sits directly above its highest child. The row rule (2026-11-13):
// a node of a row over K moves to a less full row before its edges are
// shortened. The second wins, and only for rows over K: a source moves only
// out of a row over K (Q falls), up into a row with room (makeRoom inserts
// those directly above a row over K), or down, by the spring of its edge,
// toward its child into a row with room; it never moves up out of a row of K
// or fewer, as that lowers neither Q nor F. So a source sits directly above
// its highest child unless that row holds K nodes. The spring rule
// (2026-11-11): each edge pulls its two ends
// together like a spring, so a node with more edges up than down is pulled
// up and one with more down than up is pulled down, by how much the moves
// shorten its edges; a move to a less crowded row is better than one to a
// more crowded row; and no node moves into a full row. With c[l] the number
// of nodes in layer l, a row is full at K nodes (K from the shape, see
// fitLayers; until 2026-11-13 the split rule's 1.5 times the median count),
// and the moves lower
//   F = (2K + 1) * (sum of edge lengths in layers) + sum over l of c[l]^2.
// Node i, with P parents and C children, from layer a to layer b changes the
// first sum by s (b - a), s = P - C, and the second by 2 (c[b] - c[a] + 1).
// A move must land in a row with room (c[b] <= K - 1) and either leave a full
// row (c[a] > K, where the starting layers can have more than K) or lower F.
// Of the allowed layers it takes the one where F is least; of equals, the
// topmost if s > 0, the bottommost if s < 0 and the nearest if s = 0.
// Since 2 (c[b] - c[a] + 1) <= 2 (K - 1) < 2K + 1 when b has room, any move
// that shortens the edges lowers F, whatever the counts: a node with more
// children than parents moves down to the lowest row with room above its
// highest child, and one with more parents up as far as its slack allows.
// The counts decide only between moves
// that change the edge lengths equally, as for a node with as many parents as
// children: it moves to the least crowded layer if, with it, that holds fewer
// nodes than the layer it left.
// The first round reads every node, those of the most crowded layers first,
// as counted at the start; each later round reads again only the nodes whose
// move a change in the round before may have allowed (see the complexity
// note below), until a round moves nothing. It returns the number of rounds,
// 1 if nothing moved, and ends where no node can move. onMove, if given, sees
// each move, for tests.
//
// It ends, with no pass count set. Let Q = sum over l of max(0, c[l] - K)^2.
// A move out of a row over K (c[a] > K) lowers Q: into a row with room by
// 2 (c[a] - K) - 1 >= 1; into the least crowded layer, at c[b] >= K with
// c[b] + 1 < c[a], by 2 (c[a] - c[b] - 1) >= 2. Every other move starts in a
// row of at most K and ends in one of at most K, so it leaves Q as it was,
// and it lowers the integer F by at least 1. F lies between 0 and
// F_max = (2K + 1) m (L - 1) + n^2 for m edges, so there are at most Q0 moves
// out of rows over K, at most F_max other moves between two of those, and so
// at most Q0 + (Q0 + 1) F_max moves, with at most one round more than moves.
// After balanceCounts and lowerSources, Q0 = 1,554 on the plan of 2026-11-10
// (K = 24, 15 rows over it, the widest 54, sources gathered in it) and 1,289 on
// the live plan of 2026-11-11 (K = 25). Moving sources too keeps the
// argument, which holds for any node. makeRoom changes the layers between
// calls, not during one, so each call keeps it.
// That bound is quadratic or worse in n. The number of rounds can be linear in
// n: in the chain of d3dag.test.ts ("a chain of moves"), each round can move
// only the next node of a chain, as each move frees the row the next one
// needs.
//
// Complexity tradeoff: scanning each node's slack costs O(n L) per read, as
// the slack can span every layer. A segment tree over c answers the least
// count in a range and the first or last layer at or below a count in
// O(log L), and a move updates it in O(log L); the best layer for a node with
// s != 0 is found by Counts.bestLayer in at most K steps of O(log L). The
// number of highest children of each source (highest) costs O(n + m) per
// call and O(deg) per move to keep (a moved source's own count O(C) for its
// C children).
// Which nodes to read again. The naive method, used until
// DAGVIEW-spread-scaling, reads every node in each pass until a pass moves
// nothing: O((n + m) log L + n K log L) a pass, and the passes grow with n
// (a move frees or fills a row that lets another move), so layersAt on the
// wide plan-shaped family of aspect.test.ts grew 10.6 to 17.2 times in steps
// at 8n. Here, as in a worklist solver of dataflow equations [Kildall73], a
// node is read again only when something its move depends on changed:
//   - its slack: a parent's slack widens only when i moved down out of the
//     row above it (i may have been its highest child), a child's only when
//     i moved up; a source's children are held while it has one highest
//     child, so they are read again when that changes or the source moves;
//   - the counts: a read that moves nothing leaves waits for the least change
//     of c[a] (a rise, by a hash map on (layer, count)) or of a count in its
//     slack (a fall, on the O(log L) segment-tree nodes covering the slack,
//     by a hash map on (tree node, count), fired on the path above a layer
//     that falls) that could allow a move; the conditions are derived at
//     each site below. A rise elsewhere never allows a move, nor does a
//     slack that shrinks.
// A read costs O(deg + K log L) as before, a wait O(log L) to make and O(1)
// to fire; each wait fires at most once, and a read made after it voids it
// (ver), so the waits cost no more than the reads that made them. A move
// queues O(deg) nodes. In all O((n + M deg) (K + 1) log L) for M moves,
// against O(passes (n + m) K log L). On the wide family with K = row / 4 and
// row / 2 (4 seeds each, K growing with n as fitLayers chooses it) layersAt
// grows 9.2 to 10.2 times at 8n; at K = 23 for both sizes 12.6 to 13.3 times,
// against 10.4 to 16.9 before, as the excess over K per node grows with n
// there (0.51 to 0.83), and so must the moves. On k sources sharing one child
// after makeRoom (d3dag.test.ts) the steps grow 10.4 times at 8k, the log L
// of the tree; scanning the slack instead grew 57.9 times, and reading again
// every parent of a shared child to test whether its slack widened 62.3
// times (each run once as a control, not kept).
export function balanceLayers(y: Int32Array, parents: number[][], children: number[][], K: number, onMove?: (i: number, from: number, to: number) => void, W = 2 * K + 1, work?: Work): number {
  const n = y.length;
  if (!n) return 0;
  let top = 0, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const L = bottom - top + 1;
  const c = countsFor(L, work);
  for (let i = 0; i < n; i++) c.add(y[i] - top, 1);
  const high = highest(y, parents, children, work);
  let rounds = 0, steps = 2 * n;
  // ver[i] counts the reads of i; a wait holds the version it was made at,
  // so a later read of i voids it.
  const ver = new Int32Array(n);
  // queued[i] = r if i is queued for round r; next holds round r + 1.
  const queued = new Int32Array(n);
  let next: number[] = [];
  const queue = (i: number) => { if (queued[i] !== rounds + 1) { queued[i] = rounds + 1; next.push(i); } };
  // Waits on a rise, key l * (n + 2) + v: nodes of layer l to read again
  // when c[l] rises to v. Waits on a fall, key t * 2S + k for node k of a
  // segment tree over the layers: nodes to read again when a layer under k
  // falls to t. Counts change by 1 per move, so a count that passes a value
  // reaches it.
  let S = 1;
  while (S < L) S *= 2;
  const depth = Math.log2(S) + 1;
  const rises = new Map<number, number[]>(), falls = new Map<number, number[]>();
  // fallsAt[t]: the waits on a fall to t not yet woken (voided ones included),
  // so that a move skips the walk up the tree when none waits on the count
  // its layer falls to.
  const fallsAt = new Int32Array(Math.max(n, K) + 2);
  const hold = (m: Map<number, number[]>, key: number, i: number) => {
    const w = m.get(key);
    if (w) w.push(i, ver[i]); else m.set(key, [i, ver[i]]);
  };
  const wake = (m: Map<number, number[]>, key: number) => {
    const w = m.get(key);
    if (!w) return;
    m.delete(key);
    steps += w.length / 2;
    for (let j = 0; j < w.length; j += 2) if (ver[w[j]] === w[j + 1]) queue(w[j]);
  };
  const onRise = (i: number, l: number, v: number) => { steps++; hold(rises, l * (n + 2) + v, i); };
  const onFall = (i: number, lo: number, hi: number, t: number) => {
    if (t < 0) return;
    for (let x = lo + S, z = hi + S + 1; x < z; x >>= 1, z >>= 1) {
      steps++;
      if (x & 1) { fallsAt[t]++; hold(falls, t * 2 * S + x++, i); }
      if (z & 1) { fallsAt[t]++; hold(falls, t * 2 * S + --z, i); }
    }
  };
  // i, in layer a with slack lo..hi, moves once c[a] - c[l] >= 2 for a layer
  // l of its slack other than a, or, with room >= 0, once a layer of the
  // slack falls to room. With g = c[a] - (the least count of those layers),
  // that takes r rises of a and f falls of the least with r + f >= 2 - g.
  // Waiting for d = ceil((2 - g) / 2) of either misses none, as r, f <= d - 1
  // give r + f <= 2d - 2 < 2 - g.
  const gap = (i: number, a: number, lo: number, hi: number, room: number) => {
    const m = Math.min(a > lo ? c.min(lo, a - 1) : Infinity, a < hi ? c.min(a + 1, hi) : Infinity);
    if (m === Infinity) return;
    const ca = c.at(a), d = Math.ceil((2 - (ca - m)) / 2);
    onRise(i, a, ca + d);
    onFall(i, lo, hi, Math.max(room, m - d));
  };
  // Reads node i: moves it if a move is allowed, else leaves waits for the
  // counts that would allow one. Returns whether it moved.
  const read = (i: number): boolean => {
    ver[i]++;
    steps += 4 + 2 * parents[i].length + children[i].length;
    if (parents[i].some((q) => isSource(q, parents, children) && y[q] === y[i] - 1 && high[q] === 1)) return false;
    const a = y[i] - top;
    let lo = 0, hi = L - 1;
    for (const q of parents[i]) lo = Math.max(lo, y[q] - top + 1);
    for (const k of children[i]) hi = Math.min(hi, y[k] - top - 1);
    if (lo > hi) return false;
    const s = W * (parents[i].length - children[i].length);
    const ca = c.at(a);
    let b: number;
    if (s === 0) {
      // Only the counts matter: a move needs c[b] + 1 < c[a], which leaves
      // room in b when a is not full.
      const m = c.min(lo, hi);
      if (m + 1 >= ca) { gap(i, a, lo, hi, -1); return false; }
      const up = a > lo ? c.last(lo, a - 1, m) : -1;
      const down = a < hi ? c.first(a + 1, hi, m) : -1;
      b = up < 0 ? down : down < 0 || a - up <= down - a ? up : down;
    } else {
      // f(b) = 2 c[b] + s b, so the change in F is f(b) - f(a) + 2.
      b = c.bestLayer(lo, hi, s, 2, ca > K ? Infinity : 2 * ca + s * a - 2, K - 1);
      if (b < 0 && ca > K) {
        // Out of a full row with no room in the slack: to the least crowded
        // layer if, with it, it holds fewer nodes than a did.
        const m = c.min(lo, hi);
        if (m + 1 < ca) b = s > 0 ? c.first(lo, hi, m) : c.last(lo, hi, m);
        else gap(i, a, lo, hi, K - 1);
      } else if (b < 0) {
        // |s| >= 2K + 1 outweighs any difference of counts, so with c[a] <= K
        // i moves iff a layer of its slack on the side its edges pull it to
        // has room: it waits for one to fall to K - 1, or for a to pass K.
        onRise(i, a, K + 1);
        if (s > 0) onFall(i, lo, a - 1, K - 1); else onFall(i, a + 1, hi, K - 1);
      }
      if (b < 0) return false;
    }
    c.add(a, -1);
    c.add(b, 1);
    // The walk up from a, O(log L), only when a wait on its new count exists:
    // on k sources sharing one child it took 9 percent of the steps and grew
    // with log L, while most moves find none (DAGVIEW-rows-under9).
    const t = c.at(a);
    steps++;
    if (fallsAt[t]) {
      steps += depth;
      for (let k = a + S; k; k >>= 1) {
        const w = falls.get(t * 2 * S + k);
        if (w) { fallsAt[t] -= w.length / 2; wake(falls, t * 2 * S + k); }
      }
    }
    wake(rises, b * (n + 2) + c.at(b));
    // A parent's slack widens only if i was its one highest child and moved
    // down, a child's only if i was its one lowest parent and moved up. Both
    // are queued on the direction alone: testing "one highest child" scans
    // the parent's children, O(n) a move when n sources share a child, and
    // grew 62.3 times at 8k on sharedChild (d3dag.test.ts); a needless read
    // costs O(deg + K log L) and moves nothing.
    steps += parents[i].length;
    for (const q of parents[i]) {
      if (b > a) queue(q);
      if (!isSource(q, parents, children)) continue;
      const was = high[q];
      if (a === y[q] - top + 1) high[q]--;
      if (b === y[q] - top + 1) high[q]++;
      // q's children are held below it only while it has one highest child.
      if ((was === 1) !== (high[q] === 1)) { steps += children[q].length; for (const k of children[q]) queue(k); }
    }
    if (b < a) { steps += children[i].length; for (const k of children[i]) queue(k); }
    queue(i);
    y[i] = b + top;
    // A source that moved has new highest children: O(C) for its C children.
    // They need no read for it: moved up, they are queued above; it cannot
    // move down while a child is directly below it, so a move down holds
    // children, never frees one.
    if (isSource(i, parents, children)) {
      high[i] = 0;
      steps += children[i].length;
      for (const k of children[i]) if (y[k] === y[i] + 1) high[i]++;
    }
    onMove?.(i, a + top, b + top);
    return true;
  };
  // Round 1 reads every node, those of the most crowded layers first, as
  // counted at the start, by a counting sort (O(n + L)); in index order
  // within a count. Each later round reads the nodes queued in the one
  // before, in the order queued.
  const start = new Int32Array(n + 2);
  for (let i = 0; i < n; i++) start[n - c.at(y[i] - top) + 1]++;
  for (let k = 1; k <= n + 1; k++) start[k] += start[k - 1];
  const first = new Int32Array(n);
  for (let i = 0; i < n; i++) first[start[n - c.at(y[i] - top)]++] = i;
  steps += n;
  for (let order: ArrayLike<number> = first; order.length; ) {
    rounds++;
    for (let j = 0; j < order.length; j++) read(order[j]);
    order = next;
    next = [];
  }
  if (work) work.steps += steps;
  return rounds;
}

// high[q] for each source q: the number of its children in the layer directly
// below it, its highest children. O(n + m).
function highest(y: Int32Array, parents: number[][], children: number[][], work?: Work): Int32Array {
  const high = new Int32Array(y.length);
  let steps = y.length;
  for (let q = 0; q < y.length; q++) if (isSource(q, parents, children)) for (const k of children[q]) { steps++; if (y[k] === y[q] + 1) high[q]++; }
  if (work) work.steps += steps;
  return high;
}

// Moves a node i whose parents' layer above it is over K (c[a - 1] > K, for
// i in layer a) together with the sources it is the only highest child of
// (its carried sources, w of them, in layer a - 1), so that i lands in layer b
// and they in b - 1: each source stays directly above its highest child, and a
// row over K that sources share is relieved, which balanceLayers cannot do as
// it moves neither sources nor their only highest children. Every edge still
// goes down: b lies above i's children and the carried sources' other
// children, below i's other parents, and b - 1 >= 0. A move is taken only if
// it lowers balanceLayers' Q (the squared excess of rows over K) or keeps Q
// and lowers its F (W times the sum of edge lengths plus the sum of squared
// counts), counted exactly over the rows the move changes (a - 1, a, b - 1 and
// b), with s, the change in edge length per layer moved, +1 for each other
// parent of i, -1 for each child of i and -1 for each other child of a carried
// source (the edge from a carried source to i keeps its length). Candidates,
// in this order, the first that lowers (Q, F) taken: first the nearer and the
// farther of the nearest layers above and below where b - 1 and b have room
// for the move (neither holds more than K - w nodes); only if neither lowers
// (Q, F), b = a - 1 (i into the sources' own row, they into the one above),
// then the nearer and the farther of the nearest layers where neither b nor
// b - 1 holds c[a - 1] - w nodes or more. Passes repeat until one moves
// nothing; it returns the number of passes. onMove, if given, sees each move
// of i.
//
// It ends, with no pass count set: every move lowers (Q, F) in the order of
// first Q then F, as every move of balanceLayers does, Q and F are integers
// at least 0, and F <= F_max as in balanceLayers. So the moves of the two
// together are at most Q0 + (Q0 + 1) F_max, and the loop in layers that runs
// them in turn until neither moves ends. The candidates are a choice of three,
// not the best layer: a move ends where Q or F is lower, so the order of
// trying them changes the result, not the ending.
//
// Complexity tradeoff: scanning every layer of i's slack for the best b is
// O(L) per node and O(n L) per pass. A segment tree over pair(l) = max(c[l -
// 1], c[l]) gives the nearest layer above or below where both b - 1 and b hold
// fewer than a bound in O(log L); a move changes six of its entries, each
// O(log L). A source is carried only by its one highest child, so the carried
// sources' edges are read once per pass: a pass costs O((n + m) + n log L).
// The candidates with room come first, as of DAGVIEW-spread-scaling: tried
// first, b = a - 1 moves a source into the row above, which is then over K
// in turn, so a source moved again and again. On crowdedSources of
// d3dag.test.ts (k sources in one row) that order made 18 passes and 48,912
// moves at k = 4,000 and 24 passes and 559,780 at 32,000 (12 to 17.5 moves a
// source, 14.19 times the steps); with room first, 2 passes and one move a
// source at both sizes, 372,762 and 3,637,168 steps (9.76 times). The layouts
// of the plan, the live plan and the plan-shaped graph of 4,000 nodes came
// out the same either way. fix updates the tree only where pair(l) changed,
// as each update is O(log L) and an entry a move touches can keep its value.
export function spreadSources(y: Int32Array, parents: number[][], children: number[][], K: number, onMove?: (i: number, from: number, to: number) => void, W = 2 * K + 1, work?: Work): number {
  const n = y.length;
  if (!n) return 0;
  let top = Infinity, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const L = bottom - top + 1;
  const c = new Int32Array(L);
  for (let i = 0; i < n; i++) c[y[i] - top]++;
  const pair = (l: number) => (l ? Math.max(c[l - 1], c[l]) : 0x3fffffff);
  const p = countsFor(L, work);
  for (let l = 0; l < L; l++) p.add(l, pair(l));
  const fix = (l: number) => { if (l < 0 || l >= L) return; const d = pair(l) - p.at(l); if (d) p.add(l, d); };
  const over = (v: number) => (v > K ? (v - K) * (v - K) : 0);
  const high = highest(y, parents, children, work);
  const carried: number[] = [], isCarried = new Uint8Array(n);
  const rows: number[] = [], delta: number[] = [];
  let passes = 0, steps = 2 * n + L;
  for (let moved = true; moved;) {
    moved = false;
    passes++;
    // Each node is read once a pass.
    steps += n;
    for (let i = 0; i < n; i++) {
      if (!parents[i].length) continue;
      const a = y[i] - top;
      if (c[a - 1] <= K) continue;
      // The sources that have i as their only highest child move with it.
      for (const q of carried) isCarried[q] = 0;
      // The step counts of a crowded node are added only when counting: as
      // plain adds they cost 0.9 percent more instructions in this function
      // (DAGVIEW-counter-cost, 2026-11-11).
      if (work) steps += carried.length + children[i].length + parents[i].length;
      carried.length = 0;
      let lo = 1, hi = L - 1, s = 0;
      for (const k of children[i]) { hi = Math.min(hi, y[k] - top - 1); s--; }
      for (const q of parents[i]) {
        if (parents[q].length || y[q] !== y[i] - 1 || high[q] !== 1) { lo = Math.max(lo, y[q] - top + 1); s++; continue; }
        carried.push(q);
        isCarried[q] = 1;
        if (work) steps += children[q].length;
        for (const k of children[q]) if (k !== i) { hi = Math.min(hi, y[k] - top - 1); s--; }
      }
      const w = carried.length;
      if (!w) continue;
      // The exact change in Q and F (balanceLayers) over the rows touched by
      // a move to b; true if it lowers Q, or keeps Q and lowers F.
      const lowers = (b: number) => {
        if (b < 0) return false;
        rows.length = 0; delta.length = 0;
        const touch = (l: number, d: number) => { const k = rows.indexOf(l); if (k >= 0) delta[k] += d; else { rows.push(l); delta.push(d); } };
        touch(a, -1); touch(a - 1, -w); touch(b, 1); touch(b - 1, w);
        let dQ = 0, dF = W * s * (b - a);
        for (let k = 0; k < rows.length; k++) {
          const v = c[rows[k]], u = v + delta[k];
          dQ += over(u) - over(v);
          dF += u * u - v * v;
        }
        return dQ < 0 || (dQ === 0 && dF < 0);
      };
      // Candidates, in two rounds, the second only if the first finds no
      // move: first the nearer and the farther of the nearest layers above
      // and below where b - 1 and b have room for the move (neither holds
      // more than K - w nodes); then the layer of the sources themselves, and
      // the nearer and the farther of the nearest layers where neither b - 1
      // nor b holds c[a - 1] - w nodes or more.
      const nearest = (T: number) => {
        const up = T >= 0 && a - 1 > lo ? p.last(lo, a - 2, T) : -1;
        const down = T >= 0 && a < hi ? p.first(a + 1, hi, T) : -1;
        return up < 0 || (down >= 0 && down - a < a - up) ? [down, up] : [up, down];
      };
      let b = -1;
      for (let round = 0; b < 0 && round < 2; round++) {
        const ts = round ? [a - 1 >= lo ? a - 1 : -1, ...nearest(c[a - 1] - w - 1)] : nearest(K - w);
        // Each candidate tried (t >= 0) is 4 steps, counted here so that no
        // closure writes steps, which would keep it in memory, not a register.
        for (const t of ts) {
          if (work && t >= 0) steps += 4;
          if (lowers(t)) { b = t; break; }
        }
      }
      if (b < 0) continue;
      for (let k = 0; k < rows.length; k++) c[rows[k]] += delta[k];
      y[i] = b + top;
      if (work) steps += carried.length + parents[i].length;
      for (const q of carried) y[q] = b + top - 1;
      for (const q of parents[i]) {
        if (parents[q].length || isCarried[q]) continue;
        if (a + top === y[q] + 1) high[q]--;
        if (b + top === y[q] + 1) high[q]++;
      }
      for (const l of [a - 1, a, a + 1, b - 1, b, b + 1]) fix(l);
      onMove?.(i, a + top, b + top);
      moved = true;
    }
  }
  if (work) work.steps += steps;
  return passes;
}

// Node counts per layer in a segment tree of minimums. It adds to `seen` the
// tree nodes add, first and last visit, a field increment per call; only
// CountedCounts, which countsFor gives when the caller passed a Work, reads it.
class Counts {
  protected size = 1;
  protected seen = 0;
  private t: Int32Array;
  constructor(L: number) {
    while (this.size < L) this.size *= 2;
    this.t = new Int32Array(2 * this.size).fill(0x7fffffff);
    for (let l = 0; l < L; l++) this.t[this.size + l] = 0;
    for (let k = this.size - 1; k > 0; k--) this.t[k] = Math.min(this.t[2 * k], this.t[2 * k + 1]);
  }
  at(l: number): number { return this.t[this.size + l]; }
  add(l: number, d: number): void {
    let k = this.size + l, seen = 1;
    this.t[k] += d;
    // An ancestor whose least count is unchanged leaves those above it as
    // they were, so the walk up stops there.
    for (k >>= 1; k; k >>= 1) {
      seen++;
      const v = Math.min(this.t[2 * k], this.t[2 * k + 1]);
      if (v === this.t[k]) break;
      this.t[k] = v;
    }
    this.seen += seen;
  }
  // The least count in layers lo..hi.
  min(lo: number, hi: number): number {
    let r = 0x7fffffff;
    for (let a = lo + this.size, b = hi + this.size + 1; a < b; a >>= 1, b >>= 1) {
      if (a & 1) r = Math.min(r, this.t[a++]);
      if (b & 1) r = Math.min(r, this.t[--b]);
    }
    return r;
  }
  // The layer b in lo..hi with at most cap nodes and the least f(b) = w c[b]
  // + s b below `below`, the topmost of equals for s > 0 and the bottommost
  // for s < 0, or -1 if no such f(b) is below it. For s > 0 that layer has fewer nodes than every layer
  // above it in lo..hi (a layer above with as few would have a smaller f), so
  // it is one of the layers where the count, read from lo down, reaches a new
  // least value; for s < 0 likewise read from hi up. Those layers are visited
  // in order, each found by `first` (or `last`) with the largest count that
  // could still bring f below the best so far, T = min(cap, ceil((B - s b) /
  // w) - 1) at the next layer b. Each layer visited has at most T nodes, and
  // the next T is below that layer's count whether or not it improved B, so
  // the counts visited fall strictly: at most cap + 1 visits, each O(log L).
  // Complexity tradeoff: scanning every layer of the slack is O(L) per node
  // and O(n L) per pass, which the whole-spine test in d3dag.test.ts showed
  // growing 87 times at 8n. A segment tree of f for each distinct s would
  // answer in O(log L) but cost O(S log L) per move for S distinct values
  // of s. This walk is O((cap + 1) log L); its worst case needs a node whose
  // slack holds a staircase of layers of cap, cap - 1, ..., 0 nodes.
  bestLayer(lo: number, hi: number, s: number, w: number, below: number, cap: number): number {
    let B = below, best = -1;
    for (let cur = s > 0 ? lo : hi; s > 0 ? cur <= hi : cur >= lo;) {
      const T = Math.min(cap, Math.ceil((B - s * cur) / w) - 1);
      if (T < 0) break;
      // f(b) >= s b, so only layers with s b < B can improve on B: b < B / s
      // for s > 0, b > B / s for s < 0. Bounding the range so keeps a search
      // from climbing past them to a layer that cannot be taken
      // (DAGVIEW-rows-under9).
      const b = s > 0 ? this.first(cur, Math.min(hi, Math.ceil(B / s) - 1), T) : this.last(Math.max(lo, Math.floor(B / s) + 1), cur, T);
      if (b < 0) break;
      const f = w * this.at(b) + s * b;
      if (f < B) { B = f; best = b; }
      cur = s > 0 ? b + 1 : b - 1;
    }
    return best;
  }
  // The first (last) layer in lo..hi with at most m nodes, or -1. A finger
  // search from lo (hi): climb from that leaf while the subtree to the right
  // (left) of the path holds no count at most m, then descend into the first
  // subtree that does, always taking its leftmost (rightmost) child holding
  // one. On the way up every layer from lo to the right end of the current
  // subtree holds more than m, so the first subtree found holds the answer;
  // a subtree starting past hi (ending before lo) ends the search with -1.
  // Complexity tradeoff: the descent from the root, used until
  // DAGVIEW-rows-under9, visits O(log L) nodes whatever the answer; this
  // visits O(log d) for an answer d layers from lo (hi), or for a range of
  // d layers when there is none. The callers search outward from a node's own layer
  // and mostly find room a few layers away, so the steps of makeRoom and
  // balanceLayers on k sources sharing one child grew 10.36 times at 8k
  // before and see the scaling test of d3dag.test.ts after.
  first(lo: number, hi: number, m: number): number {
    if (lo > hi) return -1;
    const t = this.t, S = this.size;
    let k = lo + S, h = 0, seen = 1;
    if (t[k] > m) {
      for (;;) {
        if (k === 1 || ((k + 1) << h) - S > hi) { this.seen += seen; return -1; }
        if (!(k & 1) && t[k + 1] <= m) { k++; break; }
        k >>= 1; h++; seen++;
      }
      for (; k < S; seen++) k = t[2 * k] <= m ? 2 * k : 2 * k + 1;
    }
    this.seen += seen;
    return k - S <= hi ? k - S : -1;
  }
  last(lo: number, hi: number, m: number): number {
    if (lo > hi) return -1;
    const t = this.t, S = this.size;
    let k = hi + S, h = 0, seen = 1;
    if (t[k] > m) {
      for (;;) {
        if (k === 1 || (k << h) - S - 1 < lo) { this.seen += seen; return -1; }
        if (k & 1 && t[k - 1] <= m) { k--; break; }
        k >>= 1; h++; seen++;
      }
      for (; k < S; seen++) k = t[2 * k + 1] <= m ? 2 * k + 1 : 2 * k;
    }
    this.seen += seen;
    return k - S >= lo ? k - S : -1;
  }
}

// Counts that adds to work.steps the tree nodes it visits (see Work), for the
// scaling tests. The layout passes no Work and uses Counts: counting into a
// Work in Counts itself cost 5 to 9 percent more instructions in
// spreadSources, balanceCounts and layers (DAGVIEW-counter-cost,
// 2026-11-11), so Counts only sums the nodes add, first and last visit in a
// local and adds it to `seen` once per call, which this class moves to the
// steps. min counts by the bounds of Counts' own loop (the same walk up from
// lo and hi), so a change to that loop must change its count here too.
class CountedCounts extends Counts {
  private readonly work: Work;
  constructor(L: number, work: Work) {
    super(L);
    this.work = work;
    work.steps += 2 * this.size;
  }
  add(l: number, d: number): void {
    super.add(l, d);
    this.count();
  }
  min(lo: number, hi: number): number {
    for (let a = lo + this.size, b = hi + this.size + 1; a < b; a = (a + (a & 1)) >> 1, b = (b - (b & 1)) >> 1) this.work.steps++;
    return super.min(lo, hi);
  }
  first(lo: number, hi: number, m: number): number {
    const b = super.first(lo, hi, m);
    this.count();
    return b;
  }
  last(lo: number, hi: number, m: number): number {
    const b = super.last(lo, hi, m);
    this.count();
    return b;
  }
  private count(): void {
    this.work.steps += this.seen;
    this.seen = 0;
  }
}

export const countsFor = (L: number, work?: Work): Counts => (work ? new CountedCounts(L, work) : new Counts(L));

// The author's rule (2026-11-13): a wide row's nodes stagger up or down into
// less full rows, and that takes priority over the spring of their edges.
// makeRoom inserts, directly above each layer l holding c[l] > K nodes,
// ceil((c[l] - K) / K) empty layers, enough to hold its excess in rows of K;
// returns the number inserted (at most n / K, as ceil((c - K) / K) <= c / K).
// Every layer moves down by the empty layers inserted above it and above every
// layer over it, so the order of the layers is kept and every edge still goes
// down; the empty layers above the top one become layers 0 and on, which
// balanceLayers counts from. balanceLayers then fills them: a source in a row
// over K moves to the lowest row with room above its highest child, now a few
// layers up, and other nodes whose slack reaches them follow (see layers).
// Before (2026-11-11), a source stayed directly above its highest child
// whatever the count, so 80 sources over one child made a row of 81; and
// letting balanceLayers move sources within the existing layers alone left
// every row above such a child full (on the live plan of 2026-11-13, the 25
// top layers at 35 or 36 nodes against K = 27).
// Complexity tradeoff: O(n + L), a count per layer and one sweep. Inserting
// the empty layers only above the top layer took the same O(n + L) but put
// raised sources up to 32 layers above their child, against 3 here: 52,362
// crossings against 33,379 on the live plan of 2026-11-13 (top comment). Run
// once per round of layers, not in each balanceLayers call, so every move of
// the inner loop still lowers (Q, F) and the loop ends (see balanceLayers).
// Prior work (allpapers search for DAGVIEW-rows-under9, 2026-11-22, keyword
// and semantic, 238 to 250 hits each): a layering with a bound on the nodes
// per layer is NP-hard to make optimal; Rueegg, Ehlers, Spoenemann and von
// Hanxleden, "A Generalization of the Directed Graph Layering Problem",
// arXiv:1608.07809, on Healy and Nikolov: "The problem is NP-hard, even
// without considering dummy nodes", and they cite heuristics only. North,
// "Incremental Layout in DynaDAG", Graph Drawing 1995, LNCS 1027,
// doi:10.1007/BFb0021824 (full text read), bounds no layer's width: "As a
// simplifying assumption, we compute new rank assignments by DFS and only
// move nodes downward." So makeRoom and balanceLayers are a heuristic of our
// own, as the comments above derive.
export function makeRoom(y: Int32Array, K: number, work?: Work): number {
  const n = y.length;
  if (!n) return 0;
  let top = Infinity, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const count = new Int32Array(bottom - top + 1);
  for (const v of y) count[v - top]++;
  // shift[l]: the empty layers inserted above layer l and every layer above it.
  const shift = new Int32Array(count.length);
  let added = 0;
  for (let l = 0; l < count.length; l++) {
    if (count[l] > K) added += Math.ceil((count[l] - K) / K);
    shift[l] = added;
  }
  if (added) for (let i = 0; i < n; i++) y[i] += shift[y[i] - top];
  if (work) work.steps += 3 * n + 2 * count.length;
  return added;
}

// Drops empty layers and puts the top layer at 0, keeping the order of the
// layers; returns the number of layers. An edge that went down still goes down.
export function compactLayers(y: Int32Array, work?: Work): number {
  if (!y.length) return 0;
  let top = Infinity, bottom = -Infinity;
  for (const v of y) { top = Math.min(top, v); bottom = Math.max(bottom, v); }
  const to = new Int32Array(bottom - top + 1);
  for (const v of y) to[v - top] = 1;
  let k = 0;
  for (let l = 0; l < to.length; l++) to[l] = to[l] ? k++ : -1;
  for (let i = 0; i < y.length; i++) y[i] = to[y[i] - top];
  if (work) work.steps += 3 * y.length + 2 * to.length;
  return k;
}

// The author's rule (2026-11-11): a row with more than 1.5 times the median
// number of nodes per row is split in two. An empty row goes in directly below
// it, which moves every later row down one, and every other node of the row,
// in its order from left to right (x), moves into it, starting with the
// second; given half (a node's half in an earlier layout, 1 lower, 0 upper,
// -1 none), a node keeps its earlier half, and one with none takes the other
// half from the node to its left, so a relayout does not move every node to
// the right of an added one to the other half. No edge joins two nodes of one row, and every child of a split row's
// node was at least one row below it, so it is now at least two rows below the
// split row and one below the new row: every edge still goes down. The median
// is of the rows of y (compacted, so none is empty), the mean of the two
// middle counts when the number of rows is even. Returns the new rows, or null
// if no row is split. Rows are not split again: the cutoff is the author's,
// for one split of each long row.
// Given parents and children, sources stay directly above their highest child
// in the drawn rows: a source in a split row goes to its lower half, and of a
// source's highest children in a split row the leftmost goes to the upper
// half; the other nodes of a split row then fill the upper half to half the
// row, evenly from left to right. Without that rule, 173 sources of the live
// plan of 2026-11-11 were more than one drawn row above their highest child
// where the layers had 141.
// Complexity tradeoff: O(n log n + m) for sorting the counts and each split
// row by x and reading each source's children once, against O(n + m) with a
// selection algorithm for the median; n log n is milliseconds here.
export function splitRows(y: Int32Array, x: ArrayLike<number>, half?: Int8Array, parents?: number[][], children?: number[][], minLimit = 0): Int32Array | null {
  const n = y.length;
  let L = 0;
  for (const v of y) L = Math.max(L, v + 1);
  const c = new Int32Array(L);
  for (const v of y) c[v]++;
  const sorted = Int32Array.from(c).sort();
  const median = L % 2 ? sorted[(L - 1) / 2] : (sorted[L / 2 - 1] + sorted[L / 2]) / 2;
  // Never split rows that are already at or under min(minLimit, 6) cards wide,
  // so small/medium DAGs with a low median row count (1-3) keep sibling cards
  // on one horizontal row instead of stacking 4-6 cards vertically.
  const limit = Math.max(1.5 * median, Math.min(minLimit, 6));
  const rows = new Map<number, number[]>();
  for (let i = 0; i < n; i++) {
    if (c[y[i]] > limit) {
      let r = rows.get(y[i]);
      if (!r) rows.set(y[i], (r = []));
      r.push(i);
    }
  }
  // 1 for a node going to the lower half, 0 for the upper, -1 not decided.
  const lower = new Int8Array(n).fill(-1);
  // A source in a split row is directly above its highest child only from the
  // lower half, and a child in a split row only from the upper half, so every
  // source of a split row goes to the lower half, and for every source whose
  // children in the layer just below are in a split row, the leftmost of them
  // goes to the upper half. Children are never sources, so no node is asked
  // for both halves.
  if (children) {
    for (let i = 0; i < n; i++) {
      if (!isSource(i, parents!, children)) continue;
      if (c[y[i]] > limit) lower[i] = 1;
      let pick = -1;
      for (const k of children[i]) {
        if (y[k] !== y[i] + 1 || !(c[y[k]] > limit)) continue;
        if (pick < 0 || x[k] < x[pick] || (x[k] === x[pick] && k < pick)) pick = k;
      }
      if (pick >= 0) lower[pick] = 0;
    }
  }
  for (const r of rows.values()) {
    r.sort((p, q) => x[p] - x[q] || p - q);
    // The other nodes, F of them in x order, fill the upper half to half the
    // row, ceil(|r| / 2), spread evenly from left to right: free node j goes up
    // when floor((j + 1) u / F + 1/2) > floor(j u / F + 1/2), for u of them going up. With
    // no forced node that is every other node, starting with the first. Given
    // half, a node keeps its earlier half and one with none takes the other
    // half from the node to its left.
    let up = Math.ceil(r.length / 2), F = 0;
    for (const i of r) if (lower[i] === 0) up--; else if (lower[i] < 0) F++;
    const u = Math.max(0, Math.min(F, up));
    let j = 0, last = 1;
    for (const i of r) {
      if (lower[i] >= 0) continue;
      if (half) last = half[i] >= 0 ? half[i] : 1 - last;
      else last = Math.floor((2 * (j + 1) * u + F) / (2 * F)) > Math.floor((2 * j * u + F) / (2 * F)) ? 0 : 1;
      lower[i] = last;
      j++;
    }
  }
  // A row is split only if both halves get a node. A row whose nodes all go
  // to one half (a row of sources all go to the lower) stays one row: split,
  // it would leave an empty row, and over row 0 no edge passes through it,
  // a layer d3-dag rejects.
  const both = new Uint8Array(L);
  for (const [l, r] of rows) if (r.some((i) => lower[i] === 0) && r.some((i) => lower[i] === 1)) both[l] = 1;
  const shift = new Int32Array(L);
  let s = 0;
  for (let l = 0; l < L; l++) { shift[l] = s; s += both[l]; }
  if (!s) return null;
  const out = new Int32Array(n);
  for (let i = 0; i < n; i++) out[i] = y[i] + shift[y[i]] + (both[y[i]] ? lower[i] : 0);
  return out;
}

// Crossing reduction for the rows after splitRows, starting from the order of
// the run before the split: each node at its x there, each piece of a long edge
// at the point of the straight line between its ends' x in its row, so the
// rows that were not split start as they were and a split row's halves keep
// their order. Two-layer sweeps then improve on it (SPLIT_PASSES).
const SPLIT_PASSES = 4;
function decrossFrom(index: Map<any, number>, x: Float64Array, y: Int32Array): any {
  const at = (s: any): number => {
    if (s.data.role === "node") return x[index.get(s.data.node)!];
    const a = index.get(s.data.link.source)!, b = index.get(s.data.link.target)!;
    return x[a] + ((s.data.layer - y[a]) / (y[b] - y[a])) * (x[b] - x[a]);
  };
  const start = (rows: any[][]) => {
    for (const row of rows) {
      const k = new Map(row.map((s) => [s, at(s)]));
      row.sort((p, q) => k.get(p)! - k.get(q)!);
    }
  };
  return decrossSweeps([start], SPLIT_PASSES);
}

// Each node's starting x for a layout from an earlier one (the author's rule,
// 2026-11-11): prevX[i] is node i's earlier x, NaN for a node added since. An
// added node starts at the median x of its neighbors already placed, taken in
// breadth-first order from the nodes with an earlier x, so a chain of added
// nodes is placed from its placed end in; one that no placed node reaches goes
// to the right, in index order. Removed nodes are not in the graph, so they
// drop out.
// Complexity tradeoff: O(n + m log d), a sort of each added node's placed
// neighbors for the median; a barycenter (mean) would save the sort but lets
// one far neighbor pull the node across the picture.
export function seedPlaces(prevX: Float64Array, parents: number[][], children: number[][]): Float64Array {
  const n = prevX.length;
  const x = Float64Array.from(prevX);
  // Breadth-first from every node with an earlier x, with a visited set.
  const seen = new Uint8Array(n);
  const queue = new Int32Array(n);
  let len = 0;
  for (let i = 0; i < n; i++) if (!Number.isNaN(x[i])) { seen[i] = 1; queue[len++] = i; }
  let right = -Infinity;
  for (let i = 0; i < n; i++) if (!Number.isNaN(x[i])) right = Math.max(right, x[i]);
  if (right === -Infinity) right = 0;
  for (let k = 0; k < len; k++) {
    const v = queue[k];
    if (Number.isNaN(x[v])) {
      const xs: number[] = [];
      for (const u of parents[v]) if (!Number.isNaN(x[u])) xs.push(x[u]);
      for (const u of children[v]) if (!Number.isNaN(x[u])) xs.push(x[u]);
      xs.sort((p, q) => p - q);
      x[v] = xs.length % 2 ? xs[(xs.length - 1) / 2] : (xs[xs.length / 2 - 1] + xs[xs.length / 2]) / 2;
    }
    for (const u of parents[v]) if (!seen[u]) { seen[u] = 1; queue[len++] = u; }
    for (const u of children[v]) if (!seen[u]) { seen[u] = 1; queue[len++] = u; }
  }
  for (let i = 0; i < n; i++) if (Number.isNaN(x[i])) x[i] = right + 1 + i;
  return x;
}

// Crossing reduction from an earlier layout's order: each node starts at x
// (seedPlaces), each piece of a long edge where along says the earlier drawing
// of its edge crossed its layer, or else on the straight line between its
// ends' x. Each layer is sorted by these, which keeps the earlier
// left-to-right order of the nodes kept. Then passes of greedy adjacent swaps
// (sweeper with no base, so a pass changes the order only where a swap lowers
// the crossings between two layers), each a sweep down and one up, run until a
// pass does not lower the crossings below the fewest seen, and the order with
// the fewest, the seeded one included, is kept: the result never has more
// crossings than the seeded order. No pass count is set: the crossings are a
// nonnegative integer that falls at each pass but the last, so there are at
// most (crossings of the seed) + 1 passes; on the plan of 2026-11-11 a one-node
// change took 22 passes, the last 18 removing one to seven crossings each.
// Complexity tradeoff: the sort is O(N log w) for N pieces; the median order
// (twolayerAgg) as a base would place each layer from the layer above, which
// discards the earlier order and moves most nodes (it is what decrossSweeps
// does from scratch). The first pass costs O(N + E log d) (sweeper's trees
// and sorted neighbor lists); each later step costs what its swaps and the
// swaps since its last run changed (sweeper), and a pass is judged by the
// crossings its swaps removed (sweeper's removed), not by a count.
// Complexity tradeoff (DAGVIEW-seeded-scale): the earlier form ran every pass
// in full, O(N log w): it rebuilt each step's gains, counted all crossings
// with a Fenwick tree, O(E log w), and copied the order, O(N), at the end of
// each pass. The passes until no gain grow slowly with the width (4 at 12
// layers of 150 nodes, 5 at 12 of 1200, decross.test.ts), while the swaps fall
// about tenfold from each pass to the next (10,638, 1,514, 63, 2 and 0 at
// 1200), so the steps grew 10.7 times at 8 times the nodes. Now the passes
// after the first cost about their swaps, and a pass with no gain is undone
// swap by swap (sweeper's undo) instead of restored from a copy; the orders
// are the same. work, if given, counts the steps (see Work) of the sorts and
// the sweeps, each call of along as one.
export function decrossSeeded(index: Map<any, number>, x: Float64Array, y: Int32Array, along?: (s: number, t: number, l: number) => number, work?: Work): any {
  const at = (s: any): number => {
    if (s.data.role === "node") return x[index.get(s.data.node)!];
    const a = index.get(s.data.link.source)!, b = index.get(s.data.link.target)!;
    const e = along ? along(a, b, s.data.layer) : NaN;
    return Number.isNaN(e) ? x[a] + ((s.data.layer - y[a]) / (y[b] - y[a])) * (x[b] - x[a]) : e;
  };
  return (layers: any[][]) => {
    let N = 0;
    for (const row of layers) {
      const k = new Map(row.map((s) => [s, at(s)]));
      row.sort(work ? (p, q) => (work.steps++, k.get(p)! - k.get(q)!) : (p, q) => k.get(p)! - k.get(q)!);
      N += row.length;
    }
    if (work) work.steps += 3 * N;
    const { step, removed, keep, undo } = sweeper(layers, undefined, work);
    // The crossings removed at the best order seen; the seeded order is 0.
    let most = 0;
    for (;;) {
      for (let k = 0; k + 1 < layers.length; k++) step(k + 1, true);
      for (let k = layers.length - 1; k > 0; k--) step(k - 1, false);
      const now = removed();
      if (now <= most) { undo(); break; }
      most = now;
      keep();
    }
  };
}

// d3-dag's decrossTwoLayer, with the crossings counted in O(E log w) instead
// of by its nested loop. For each initial order (inits), up to `passes`
// passes, each a sweep down the layers then one up, each followed by a count
// of crossings; a pass that changes no layer ends that init's passes, and the
// order with the fewest crossings seen, the starting one included, is kept.
// This is d3-dag 1.2.2's algorithm step for step (its function X$), so it gives
// the same orders; only the count differs in cost.
// Complexity tradeoff: d3-dag counts the crossings between two layers by
// comparing every pair of nodes in the upper layer and every pair of their
// children, O(w^2 d^2) for w nodes (and pieces of long edges) per layer of
// degree d; on the plan of 2026-11-11 that count took 34 of 43 s of the layout,
// as balanced layers have about three times the pieces of long edges. Here the
// edges between two layers are sorted by their upper then lower position and
// the crossings are the inversions of the lower positions, counted with a
// Fenwick tree in O(E log w) for E edges (Barth, Juenger and Mutzel 2004).
export function decrossSweeps(inits: ((layers: any[][]) => void)[], passes: number): (layers: any[][]) => void {
  const agg = twolayerAgg();
  return (layers) => {
    let best = crossings(layers), kept = layers.map((l) => l.slice());
    for (const init of inits) {
      init(layers);
      const { step, count } = sweeper(layers, agg);
      let changed = true;
      for (let p = 0; p < passes && changed; p++) {
        changed = false;
        for (let k = 0; k + 1 < layers.length; k++) if (step(k + 1, true)) changed = true;
        let now = count();
        if (now < best) { best = now; kept = layers.map((l) => l.slice()); }
        for (let k = layers.length - 1; k > 0; k--) if (step(k - 1, false)) changed = true;
        now = count();
        if (now < best) { best = now; kept = layers.map((l) => l.slice()); }
      }
    }
    layers.splice(0, layers.length, ...kept);
  };
}

// d3-dag 1.2.2's twolayerGreedy with scan off (its functions M5 and M7), step
// for step, as one two-layer step of a sweep: step(k, true) orders layer k
// against layer k - 1 above it, step(k, false) against layer k + 1 below, and
// returns whether layer k changed. After the base step (if any), in a range of
// the layer it swaps the adjacent pair whose swap removes the most crossings
// (the first such pair on a tie, none if no swap removes any), then does the
// same in the two parts left and right of the swap. The gain of swapping u, v
// is the sum over their neighbors a of u, b of v of sign(pos a - pos b) times
// the two edge counts. The layers' pieces and edges do not change while the
// steps run, only their order, and layers is kept in that order at each swap.
// count(work) is crossings(layers, work) for the current order. Without a
// base, removed() is the number of crossings the swaps have removed so far,
// keep() marks the current order, and undo() returns to the order last marked
// (or the first).
// Complexity tradeoff: d3-dag forms each pair's gain with a nested loop over
// the two neighbor lists, O(du dv), rebuilding the lists and a map of the
// fixed layer's positions on each call; on the plan of 2026-11-11 that was
// 60 % of a relayout. Here each piece gets an integer id and its neighbors'
// ids once, O(N + E) for N pieces, each list is sorted by its neighbors'
// positions once, O(E log d), and a gain is a merge of the two sorted lists,
// O(du + dv); the best pair of a range is found in O(log w) (see the segment
// tree below). The orders are the same. work, if given, counts the steps (see
// Work), the base step's not.
// Complexity tradeoff (DAGVIEW-aspect-plan-time): the steps and the counts
// read integer arrays only: each layer's order as ids and the neighbor lists
// as flat arrays. The earlier form looked up each piece's id in a Map at
// every step, kept the gains in a Map keyed by pair, rescanned each range
// after a swap, and counted crossings through a Map of positions per layer
// and d3-dag's childCounts generator per piece: on the plan of 2026-11-10 its
// 20 relayouts (16 to 46 passes each over about 17,000 pieces, 70 ms a pass)
// took 28 of the 47 s of aspect-plan.test.ts. With these arrays and the
// segment tree below, aspect-plan.test.ts took 23 to 27 s against 36 to 53 s
// before, run back to back at load 29 to 37, and the layouts are the same.
// Complexity tradeoff (DAGVIEW-seeded-scale): a step's gains are kept from
// one step to the next, not rebuilt. The naive form, which DAGVIEW-aspect-
// plan-time had, sorted every list and built every tree at each step, O(w +
// E_k log d), so each pass cost O(N + E log d) however few pairs it swapped.
// Here the trees of all layers live as long as the sweeper, and a swap of u, v
// in layer k marks the leaves whose gain it can change: the pairs next to it
// in layer k's two trees, and in the trees of layers k - 1 and k + 1 the
// pairs next to each neighbor of u or v, whose order against u and v is the
// only thing that changed: swapping two adjacent nodes changes only the
// crossings between their own edges, which is what makes the adjacent swaps
// of Eades and Kelly's greedy switch cheap to judge (P. Eades and D. Kelly,
// "Heuristics for reducing crossings in 2-layered networks", Ars
// Combinatoria 21-A (1986) 89-98). For the same reason removed() is the sum
// of the gains of the swaps against both neighbor layers.
// A step first recomputes its tree's marked leaves and then the largest gains
// above them, level by level, each node once: O(m (d + log(w / m)) + m) for
// m marks. The sorted lists into layer k are kept sorted at each swap: u and
// v are next to each other in every list that holds both, found by binary
// search, O(d log d) per swap. So a step costs O(log w) plus O(d log d +
// log w) per swap, its own and those since it last ran. Within a step a swap
// writes the two new pairs' gains into their leaves but not into the nodes
// above (as DAGVIEW-aspect-plan-time did, O(log w) each): a range's first and
// last pairs are the only ones a swap in it can change, so a range's largest
// gain is the larger of those two leaves and of the nodes over its other
// pairs, which still hold the gains of the step's start. Tested as
// decross.test.ts's seeded scaling test (the steps grew 10.73 times at 8 times
// the nodes before, see decrossSeeded); the orders are those of the earlier
// form on the layouts of layout.test.ts and on 4,000 random graphs, both with
// and without a base.
type Lists = { at: Int32Array; id: Int32Array; count: Float64Array };
type Gains = { most: Float64Array; size: number; stale: Int32Array; n: number; marked: Uint8Array; seen: Int32Array; epoch: number };
function sweeper(layers: any[][], base?: (top: any[], bottom: any[], down: boolean) => void, work?: Work): { step: (k: number, down: boolean) => boolean; count: (work?: Work) => number; removed: () => number; keep: () => void; undo: () => void } {
  const id = new Map<any, number>(), piece: any[] = [], order: Int32Array[] = [];
  let widest = 0;
  for (const l of layers) {
    const o = new Int32Array(l.length);
    l.forEach((s, i) => { o[i] = piece.length; id.set(s, piece.length); piece.push(s); });
    order.push(o);
    widest = Math.max(widest, l.length);
  }
  const n = piece.length, L = order.length;
  // Each piece's neighbors in the layer above (ups) and below (downs), as ids
  // with edge counts: piece v's are at at[v] ..< at[v + 1], in order of their
  // positions (sortList).
  const lists = (read: (s: any) => Iterable<[any, number]>): Lists => {
    const at = new Int32Array(n + 1), ids: number[] = [], counts: number[] = [];
    for (let v = 0; v < n; v++) {
      for (const [e, c] of read(piece[v])) { ids.push(id.get(e)!); counts.push(c); }
      at[v + 1] = ids.length;
    }
    return { at, id: Int32Array.from(ids), count: Float64Array.from(counts) };
  };
  const ups = lists((s) => s.parentCounts()), downs = lists((s) => s.childCounts());
  if (work) work.steps += 2 * n + ups.id.length + downs.id.length;
  const pos = new Int32Array(n);
  for (const o of order) o.forEach((v, i) => { pos[v] = i; });
  // Most pieces are pieces of long edges, with one neighbor and nothing to sort.
  const sortList = (nb: Lists, v: number) => {
    const a = nb.at[v], d = nb.at[v + 1] - a;
    if (d < 2) return;
    const by = Array.from({ length: d }, (_, q) => a + q).sort(work ? (p, q) => (work.steps++, pos[nb.id[p]] - pos[nb.id[q]]) : (p, q) => pos[nb.id[p]] - pos[nb.id[q]]);
    const ids = by.map((e) => nb.id[e]), counts = by.map((e) => nb.count[e]);
    for (let q = 0; q < d; q++) { nb.id[a + q] = ids[q]; nb.count[a + q] = counts[q]; }
    if (work) work.steps += 2 * d;
  };
  for (let v = 0; v < n; v++) { sortList(ups, v); sortList(downs, v); }
  // The gain of swapping u, v (u left of v) against the layer of their
  // neighbors in nb.
  const gain = (nb: Lists, u: number, v: number): number => {
    const a0 = nb.at[u], a1 = nb.at[u + 1], b0 = nb.at[v], b1 = nb.at[v + 1];
    let total = 0, below = 0, j = b0, all = 0, read = 0;
    for (let q = b0; q < b1; q++) all += nb.count[q];
    for (let p = a0; p < a1; p++) {
      const at = pos[nb.id[p]];
      while (j < b1 && pos[nb.id[j]] < at) below += nb.count[j++];
      let same = 0, q = j;
      for (; q < b1 && pos[nb.id[q]] === at; q++) same += nb.count[q];
      read += q - j;
      total += nb.count[p] * (below - (all - below - same));
    }
    if (work) work.steps += 1 + a1 - a0 + 2 * (b1 - b0) + read;
    return total;
  };
  // The gains of the pairs at positions 0 ..< w - 1 of a layer against the
  // layer above (tree 2k) and below (tree 2k + 1), as the leaves of a max
  // segment tree: node v (from 1) holds the largest gain below it, leaf i is
  // node size + i, and leaves past w - 2 hold -Infinity. stale[0 ..< n] are
  // the leaves marked since the tree was last brought up to date (marked[i]
  // is 1 for each), seen and epoch mark the nodes lift has visited. A tree is
  // built when its first step runs, and dropped when a base step reorders a
  // layer it reads.
  // Complexity tradeoff (DAGVIEW-aspect-plan-time): d3-dag scans the whole
  // range for its best pair after each swap, O(range) per swap and O(w^2) per
  // step when each swap splits off a short part; a range here is the
  // O(log w) nodes that cover it, and the first of them holding the largest
  // gain is followed down to its leftmost leaf of that gain, so the first
  // pair of the largest gain, as d3-dag picks it. A swap at i makes new pairs
  // only at i - 1 and i + 1, and splits the range at i, so the pair at i is
  // never read again in the step.
  const trees: (Gains | null)[] = new Array(2 * L).fill(null);
  const lefts = new Int32Array(32), rights = new Int32Array(32);
  const lower = new Int32Array(Math.max(1, widest)), upper = new Int32Array(Math.max(1, widest));
  // The nodes above leaves stale[0 ..< m] get the larger gain of their two
  // children, level by level from the leaves, each node once.
  const lift = (t: Gains) => {
    const { most, seen } = t, e = ++t.epoch;
    let from = lower, to = upper, len = t.n, steps = 0;
    for (let q = 0; q < len; q++) from[q] = t.size + t.stale[q];
    while (len) {
      let m = 0;
      for (let q = 0; q < len; q++) {
        const p = from[q] >> 1;
        if (p && seen[p] !== e) { seen[p] = e; most[p] = Math.max(most[2 * p], most[2 * p + 1]); to[m++] = p; }
      }
      steps += len;
      [from, to] = [to, from];
      len = m;
    }
    if (work) work.steps += steps;
  };
  // Layer k's tree against the layer above (down) or below, built or brought
  // up to date.
  const gainsOf = (k: number, down: boolean): Gains => {
    const j = 2 * k + (down ? 0 : 1), nb = down ? ups : downs, o = order[k], w = o.length;
    const t = trees[j];
    if (t) {
      for (let q = 0; q < t.n; q++) {
        const i = t.stale[q];
        t.marked[i] = 0;
        t.most[t.size + i] = gain(nb, o[i], o[i + 1]);
      }
      lift(t);
      t.n = 0;
      return t;
    }
    let size = 1;
    while (size < w - 1) size <<= 1;
    const most = new Float64Array(2 * size).fill(-Infinity);
    for (let i = 0; i + 1 < w; i++) most[size + i] = gain(nb, o[i], o[i + 1]);
    for (let v = size - 1; v > 0; v--) most[v] = Math.max(most[2 * v], most[2 * v + 1]);
    if (work) work.steps += 2 * size;
    const pairs = Math.max(0, w - 1);
    return (trees[j] = { most, size, stale: new Int32Array(pairs), n: 0, marked: new Uint8Array(pairs), seen: new Int32Array(size), epoch: 0 });
  };
  const mark = (t: Gains | null, i: number) => {
    if (t && i >= 0 && i < t.marked.length && !t.marked[i]) { t.marked[i] = 1; t.stale[t.n++] = i; }
  };
  // Marks in t the pairs on both sides of each of u's neighbors in nb.
  const near = (t: Gains | null, nb: Lists, u: number): number => {
    if (!t) return 0;
    for (let e = nb.at[u]; e < nb.at[u + 1]; e++) { const i = pos[nb.id[e]]; mark(t, i - 1); mark(t, i); }
    return nb.at[u + 1] - nb.at[u];
  };
  // u at b and v at b + 1 are next to each other in the list (back) of each
  // neighbor p of u (from) whose list also holds v: they change places there.
  const relink = (from: Lists, back: Lists, u: number, v: number, b: number): number => {
    let steps = 0;
    for (let e = from.at[u]; e < from.at[u + 1]; e++) {
      const p = from.id[e], end = back.at[p + 1];
      let lo = back.at[p], hi = end - 1;
      while (lo < hi) {
        const mid = (lo + hi) >> 1;
        if (pos[back.id[mid]] < b) lo = mid + 1;
        else hi = mid;
        steps++;
      }
      steps++;
      if (lo + 1 < end && back.id[lo + 1] === v) {
        back.id[lo] = v; back.id[lo + 1] = u;
        const c = back.count[lo]; back.count[lo] = back.count[lo + 1]; back.count[lo + 1] = c;
      }
    }
    return steps;
  };
  // The swaps since keep(), as layer and position, and the crossings removed.
  const log: number[] = [];
  let gone = 0, kept = 0, logging = !base;
  // Swaps the pieces at b and b + 1 of layer k, in the layer, the order and
  // the sorted lists, and marks the leaves the swap can change.
  const swap = (k: number, b: number) => {
    const o = order[k], u = o[b], v = o[b + 1], row = layers[k];
    if (logging) { gone += gain(ups, u, v) + gain(downs, u, v); log.push(k, b); }
    let steps = 8 + relink(ups, downs, u, v, b) + relink(downs, ups, u, v, b);
    o[b] = v; o[b + 1] = u; pos[v] = b; pos[u] = b + 1;
    const s = row[b]; row[b] = row[b + 1]; row[b + 1] = s;
    for (let i = b - 1; i <= b + 1; i++) { mark(trees[2 * k], i); mark(trees[2 * k + 1], i); }
    if (k > 0) steps += near(trees[2 * k - 1], ups, u) + near(trees[2 * k - 1], ups, v);
    if (k + 1 < L) steps += near(trees[2 * k + 2], downs, u) + near(trees[2 * k + 2], downs, v);
    if (work) work.steps += steps;
  };
  const step = (k: number, down: boolean): boolean => {
    const layer = layers[k], o = order[k], w = o.length;
    let changed = false, steps = 0;
    // A base step and the swaps after it could, in principle, give back the
    // order before the step; changed compares with it, as d3-dag does.
    const before = base ? o.slice() : null;
    if (base) {
      if (down) base(layers[k - 1], layer, true);
      else base(layer, layers[k + 1], false);
      for (let i = 0; i < w; i++) {
        const v = id.get(layer[i])!;
        if (v !== o[i]) { changed = true; o[i] = v; }
        pos[v] = i;
      }
      steps += 2 * w;
      if (changed) {
        // Every position in layer k may have changed: the lists into it are
        // sorted again and the trees that read it built again.
        if (k > 0) { for (const p of order[k - 1]) sortList(downs, p); steps += order[k - 1].length; trees[2 * k - 1] = null; }
        if (k + 1 < L) { for (const p of order[k + 1]) sortList(ups, p); steps += order[k + 1].length; trees[2 * k + 2] = null; }
        trees[2 * k] = trees[2 * k + 1] = null;
      }
    }
    const { most, size } = gainsOf(k, down), nb = down ? ups : downs;
    // The ranges still to scan, each of two or more pieces, disjoint, so at
    // most w / 2 at once: range q is los[q] ..< his[q].
    const los = new Int32Array(w >> 1), his = new Int32Array(w >> 1);
    let ranges = 0;
    if (w >= 2) { los[0] = 0; his[0] = w; ranges = 1; }
    while (ranges) {
      // The pairs lo ..< hi - 1 of the range lo ..< hi, left to right: the
      // leaf of the first, the nodes over the pairs between (lefts[0 ..< nl]
      // then rights[nr - 1 ... 0]), the leaf of the last.
      const lo = los[--ranges], hi = his[ranges];
      let top = 0, at = 0, nl = 0, nr = 0;
      if (most[size + lo] > top) { top = most[size + lo]; at = size + lo; }
      for (let a = size + lo + 1, b = size + hi - 2; a < b; a >>= 1, b >>= 1) {
        if (a & 1) lefts[nl++] = a++;
        if (b & 1) rights[nr++] = --b;
        steps++;
      }
      for (let q = 0; q < nl; q++) if (most[lefts[q]] > top) { top = most[lefts[q]]; at = lefts[q]; }
      for (let q = nr - 1; q >= 0; q--) if (most[rights[q]] > top) { top = most[rights[q]]; at = rights[q]; }
      if (hi - 2 > lo && most[size + hi - 2] > top) { top = most[size + hi - 2]; at = size + hi - 2; }
      steps += 3 + nl + nr;
      if (!at) continue;
      for (; at < size; steps++) at = most[2 * at] === top ? 2 * at : 2 * at + 1;
      const best = at - size;
      swap(k, best);
      changed = true;
      // The new pairs at best - 1 and best + 1, where they lie in the range.
      if (best - 1 >= lo) most[size + best - 1] = gain(nb, o[best - 1], o[best]);
      if (best + 1 <= hi - 2) most[size + best + 1] = gain(nb, o[best + 1], o[best + 2]);
      if (best + 1 - lo >= 2) { los[ranges] = lo; his[ranges++] = best + 1; }
      if (hi - best - 1 >= 2) { los[ranges] = best + 1; his[ranges++] = hi; }
    }
    if (before) {
      changed = false;
      for (let i = 0; i < w; i++) if (o[i] !== before[i]) changed = true;
      steps += 2 * w;
    }
    if (work) work.steps += steps;
    return changed;
  };
  const removed = () => gone;
  const keep = () => { log.length = 0; kept = gone; };
  const undo = () => {
    logging = false;
    for (let q = log.length - 2; q >= 0; q -= 2) swap(log[q], log[q + 1]);
    logging = !base;
    log.length = 0;
    gone = kept;
  };
  // The crossings between each two adjacent layers: the edges from the upper
  // layer in order of their upper end, each list of one piece in order of the
  // lower end, and the crossings the inversions of the lower ends, counted
  // with a Fenwick tree (Barth, Juenger and Mutzel 2004). Steps as crossings
  // counts them.
  const tree = new Float64Array(widest + 1);
  const count = (work?: Work): number => {
    let total = 0, steps = 0;
    for (let k = 0; k + 1 < L; k++) {
      const top = order[k], w = order[k + 1].length;
      tree.fill(0, 0, w + 1);
      let seen = 0;
      steps += 2 * w;
      for (let t = 0; t < top.length; t++) {
        const a = downs.at[top[t]], b = downs.at[top[t] + 1];
        // Edges of earlier upper pieces ending right of c cross this one;
        // edges of the same piece do not, so they are added after all are
        // counted.
        for (let e = a; e < b; e++) {
          const c = pos[downs.id[e]];
          let atMost = 0;
          for (let i = c + 1; i > 0; i -= i & -i) atMost += tree[i];
          total += downs.count[e] * (seen - atMost);
        }
        for (let e = a; e < b; e++) {
          const c = pos[downs.id[e]], m = downs.count[e];
          for (let i = c + 1; i <= w; i += i & -i) tree[i] += m;
          seen += m;
        }
        // The Fenwick tree nodes the two loops above visit, walked again only
        // when counting: a count inside them cost 1.3 percent more
        // instructions in decrossSeeded (DAGVIEW-counter-cost, 2026-11-11). A
        // change to either loop must change its walk here too.
        if (work) {
          steps += 1 + b - a;
          for (let e = a; e < b; e++) {
            const c = pos[downs.id[e]];
            for (let i = c + 1; i > 0; i -= i & -i) steps++;
            for (let i = c + 1; i <= w; i += i & -i) steps++;
          }
        }
      }
    }
    if (work) work.steps += steps;
    return total;
  };
  return { step, count, removed, keep, undo };
}

// Crossings between each two adjacent layers, each edge counted with its
// multiplicity, as d3-dag counts them. work, if given, counts the steps (see
// Work): each piece and edge read, each comparison of a sort and each node of
// the Fenwick tree visited.
// Complexity tradeoff: O(N + E log w) for N pieces and E edges, the
// neighbor lists read once into flat arrays (sweeper); the passes of
// decrossSeeded and decrossSweeps count on their sweeper's arrays instead.
export function crossings(layers: any[][], work?: Work): number {
  return sweeper(layers).count(work);
}

// ============================================================================
// Compound sub-DAG layout and Russian-doll group band separation
// ============================================================================

const SUB_PAD_X = 12;
const SUB_PAD_Y = 12;
const SUB_GAP_X = 12;
const SUB_GAP_Y = 22;
const SUB_LANE_W = 8;
const SUB_LANE_GAP = 10;
const SUB_BOX_PAD_X = 12;
const SUB_BOX_PAD_TOP = 8;
const SUB_BOX_PAD_BOT = 12;
const SUB_MAX_ROW_NODES = 4;

const BAND_HEADER_H = 72;
const BAND_PAD_TOP = 18;
const BAND_PAD_BOT = 24;
const BAND_GAP = 32;
const BAND_EXTRA_PAD_X = 22;
const BAND_TOP_MARGIN = 18;

function orderedGroups(nodes: Graph["nodes"]): string[] {
  const seen = new Set<string>();
  const list: string[] = [];
  for (const n of nodes) {
    if (n.group && !seen.has(n.group)) {
      seen.add(n.group);
      list.push(n.group);
    }
  }
  const allDolls = list.every((g) => /^R\d+$/.test(g));
  if (allDolls) list.sort((a, b) => Number(a.slice(1)) - Number(b.slice(1)));
  return list;
}

// Ensures every group occupies a strictly disjoint, monotonically ordered
// range of layers whenever all inter-group edges agree with group order.
export function enforceGroupBands(
  balanced: Int32Array,
  groupRanks: Int32Array,
  parents: number[][],
  children: number[][],
): Int32Array {
  const n = balanced.length;
  for (let u = 0; u < n; u++) {
    const ru = groupRanks[u];
    if (ru < 0) continue;
    for (const v of children[u]) {
      const rv = groupRanks[v];
      if (rv >= 0 && ru > rv) return balanced;
    }
  }
  const y = new Int32Array(balanced);
  const { order, len } = topoOrder(parents, children);
  const topoPos = new Int32Array(n);
  for (let k = 0; k < len; k++) topoPos[order[k]] = k;

  let maxRank = -1;
  for (let i = 0; i < n; i++) if (groupRanks[i] > maxRank) maxRank = groupRanks[i];
  const byRank: number[][] = Array.from({ length: maxRank + 1 }, () => []);
  for (let i = 0; i < n; i++) if (groupRanks[i] >= 0) byRank[groupRanks[i]].push(i);

  let minStart = 0;
  for (let r = 0; r <= maxRank; r++) {
    const members = byRank[r];
    if (members.length === 0) continue;
    members.sort((a, b) => topoPos[a] - topoPos[b]);
    let curMin = Infinity;
    for (const v of members) curMin = Math.min(curMin, y[v]);
    const shift = Math.max(0, minStart - curMin);
    if (shift > 0) for (const v of members) y[v] += shift;
    let groupMax = minStart;
    for (const v of members) {
      let lb = minStart;
      for (const p of parents[v]) lb = Math.max(lb, y[p] + 1);
      if (y[v] < lb) y[v] = lb;
      if (y[v] > groupMax) groupMax = y[v];
    }
    minStart = groupMax + 1;
  }
  // Propagate to any ungrouped nodes so every edge still runs downward.
  for (let k = 0; k < len; k++) {
    const v = order[k];
    for (const p of parents[v]) if (y[v] <= y[p]) y[v] = y[p] + 1;
  }
  // Compact empty layers while preserving strict layer ordering.
  const used = [...new Set(y)].sort((a, b) => a - b);
  const remap = new Map(used.map((val, idx) => [val, idx]));
  for (let i = 0; i < n; i++) y[i] = remap.get(y[i])!;
  return y;
}

// Inserts vertical header clearance and inter-band gaps between Russian-doll
// groups, shifting boxes and edge points piecewise-linearly so edges remain
// exact and zero boxes cross any band boundary.
function applyGroupBands(layout: Omit<Layout, "key">, nodes: Graph["nodes"]): Omit<Layout, "key"> {
  const groupOrder = orderedGroups(nodes);
  if (groupOrder.length === 0) return layout;

  const groupNodes = new Map<string, string[]>();
  const groupOf = new Map<string, string>();
  for (const n of nodes) {
    if (!n.group || !layout.boxes[n.id]) continue;
    groupOf.set(n.id, n.group);
    let list = groupNodes.get(n.group);
    if (!list) groupNodes.set(n.group, (list = []));
    list.push(n.id);
  }
  const activeGroups = groupOrder.filter((g) => (groupNodes.get(g)?.length ?? 0) > 0);
  if (activeGroups.length === 0) return layout;

  const rawMin: number[] = [];
  const rawMax: number[] = [];
  for (const g of activeGroups) {
    let mn = Infinity, mx = -Infinity;
    for (const id of groupNodes.get(g)!) {
      const b = layout.boxes[id];
      mn = Math.min(mn, b.y - b.h / 2);
      mx = Math.max(mx, b.y + b.h / 2);
    }
    rawMin.push(mn);
    rawMax.push(mx);
  }
  // Check strict vertical separation before piecewise shifting.
  for (let i = 1; i < activeGroups.length; i++) {
    if (rawMax[i - 1] >= rawMin[i]) return layout;
  }

  const dy = new Array<number>(activeGroups.length).fill(0);
  dy[0] = Math.max(0, BAND_TOP_MARGIN + BAND_HEADER_H + BAND_PAD_TOP - rawMin[0]);
  for (let i = 1; i < activeGroups.length; i++) {
    const prevBandBot = rawMax[i - 1] + dy[i - 1] + BAND_PAD_BOT;
    const needMin = prevBandBot + BAND_GAP + BAND_HEADER_H + BAND_PAD_TOP;
    dy[i] = Math.max(dy[i - 1], needMin - rawMin[i]);
  }

  const shiftY = (y: number): number => {
    if (y <= rawMax[0]) return y + dy[0];
    for (let i = 1; i < activeGroups.length; i++) {
      if (y < rawMin[i]) {
        const span = Math.max(1e-6, rawMin[i] - rawMax[i - 1]);
        const t = (y - rawMax[i - 1]) / span;
        const y0 = rawMax[i - 1] + dy[i - 1];
        const y1 = rawMin[i] + dy[i];
        return y0 + t * (y1 - y0);
      }
      if (y <= rawMax[i]) return y + dy[i];
    }
    return y + dy[activeGroups.length - 1];
  };

  const groupIdx = new Map(activeGroups.map((g, i) => [g, i]));
  const boxes: Layout["boxes"] = {};
  for (const [id, b] of Object.entries(layout.boxes)) {
    const gi = groupIdx.get(groupOf.get(id) ?? "");
    boxes[id] = {
      x: b.x + BAND_EXTRA_PAD_X,
      y: gi !== undefined ? b.y + dy[gi] : shiftY(b.y),
      w: b.w,
      h: b.h,
    };
  }
  const edges = layout.edges.map((e) => ({
    from: e.from,
    to: e.to,
    points: e.points.map((pt) => ({ x: pt.x + BAND_EXTRA_PAD_X, y: shiftY(pt.y) })),
  }));
  const bands: BandRect[] = activeGroups.map((id, i) => {
    const y0 = rawMin[i] + dy[i];
    const y1 = rawMax[i] + dy[i];
    const y = y0 - BAND_HEADER_H - BAND_PAD_TOP;
    return { id, y, h: (y1 + BAND_PAD_BOT) - y, headerH: BAND_HEADER_H };
  });
  let maxH = layout.h;
  for (const b of Object.values(boxes)) maxH = Math.max(maxH, b.y + b.h / 2 + BAND_PAD_BOT + BAND_TOP_MARGIN);
  for (const band of bands) maxH = Math.max(maxH, band.y + band.h + BAND_TOP_MARGIN);
  return {
    ...layout,
    w: layout.w + 2 * BAND_EXTRA_PAD_X,
    h: maxH,
    boxes,
    edges,
    bands,
  };
}

// Layered Sugiyama layout for an internal code-module sub-DAG inside a macro
// node box. Guarantees zero sub-node overlaps, zero viewport clipping, and
// edge-lane routing around intermediate layers.
export function layoutSubDag(
  sub: SubGraph,
  minOuterW: number,
  headerH: number,
): { outerW: number; outerH: number; sublayout: SubLayout } {
  const n = sub.nodes.length;
  if (n === 0) {
    const outerW = Math.ceil(minOuterW);
    const outerH = Math.ceil(headerH);
    return {
      outerW,
      outerH,
      sublayout: { headerH, padX: SUB_BOX_PAD_X, padTop: SUB_BOX_PAD_TOP, padBot: SUB_BOX_PAD_BOT, w: 0, h: 0, boxes: {}, edges: [] },
    };
  }

  const indexOf = new Map(sub.nodes.map((node, i) => [node.id, i]));
  const rawEdges = sub.edges.filter(([a, b]) => a !== b && indexOf.has(a) && indexOf.has(b));

  // Cycle-safe DFS orientation so malformed sub-DAGs never stall layout.
  const rawOut: number[][] = Array.from({ length: n }, () => []);
  for (const [a, b] of rawEdges) rawOut[indexOf.get(a)!].push(indexOf.get(b)!);
  const back = new Set<string>();
  const mark = new Uint8Array(n);
  for (let r = 0; r < n; r++) {
    if (mark[r]) continue;
    const stack: [number, number][] = [[r, 0]];
    mark[r] = 1;
    while (stack.length > 0) {
      const top = stack[stack.length - 1];
      const [v, idx] = top;
      if (idx === rawOut[v].length) {
        mark[v] = 2;
        stack.pop();
        continue;
      }
      top[1]++;
      const w = rawOut[v][idx];
      if (mark[w] === 1) back.add(`${v} ${w}`);
      else if (mark[w] === 0) {
        mark[w] = 1;
        stack.push([w, 0]);
      }
    }
  }

  const parents: number[][] = Array.from({ length: n }, () => []);
  const children: number[][] = Array.from({ length: n }, () => []);
  const oriented: { s: number; t: number; flip: boolean; from: string; to: string }[] = [];
  const dedup = new Set<string>();
  for (const [a, b] of rawEdges) {
    const ia = indexOf.get(a)!, ib = indexOf.get(b)!;
    const flip = back.has(`${ia} ${ib}`);
    const s = flip ? ib : ia;
    const t = flip ? ia : ib;
    oriented.push({ s, t, flip, from: a, to: b });
    const key = `${s} ${t}`;
    if (!dedup.has(key)) {
      dedup.add(key);
      children[s].push(t);
      parents[t].push(s);
    }
  }

  // Step 1: Longest-path layering from roots, then pull nodes with slack down
  // toward their highest child when that target layer stays within SUB_MAX_ROW_NODES.
  const { order, len } = topoOrder(parents, children);
  const layer = new Int32Array(n);
  for (let k = 0; k < len; k++) {
    const v = order[k];
    for (const c of children[v]) if (layer[c] < layer[v] + 1) layer[c] = layer[v] + 1;
  }
  let numLayers = 1;
  for (let i = 0; i < n; i++) numLayers = Math.max(numLayers, layer[i] + 1);
  const rowCounts = new Int32Array(numLayers);
  for (let i = 0; i < n; i++) rowCounts[layer[i]]++;

  for (let k = len - 1; k >= 0; k--) {
    const v = order[k];
    if (children[v].length === 0) continue;
    let maxAllowed = numLayers - 1;
    for (const c of children[v]) maxAllowed = Math.min(maxAllowed, layer[c] - 1);
    if (maxAllowed > layer[v]) {
      let bestL = layer[v];
      for (let cand = maxAllowed; cand > layer[v]; cand--) {
        if (rowCounts[cand] < SUB_MAX_ROW_NODES) {
          bestL = cand;
          break;
        }
      }
      if (bestL !== layer[v]) {
        rowCounts[layer[v]]--;
        layer[v] = bestL;
        rowCounts[bestL]++;
      }
    }
  }
  // Place isolated nodes in the least-crowded existing layer.
  for (let i = 0; i < n; i++) {
    if (parents[i].length === 0 && children[i].length === 0 && numLayers > 1) {
      rowCounts[layer[i]]--;
      let bestL = 0;
      for (let l = 1; l < numLayers; l++) {
        if (rowCounts[l] <= rowCounts[bestL]) bestL = l;
      }
      layer[i] = bestL;
      rowCounts[bestL]++;
    }
  }
  // Compact empty layers.
  const usedLayers = [...new Set(layer)].sort((a, b) => a - b);
  const layerMap = new Map(usedLayers.map((l, idx) => [l, idx]));
  for (let i = 0; i < n; i++) layer[i] = layerMap.get(layer[i])!;
  numLayers = usedLayers.length;

  // Step 2: Build layered item graph with virtual edge-lane dummies for edges spanning > 1 layer.
  interface LayerItem {
    idx: number;
    layer: number;
    realNode: number; // -1 for dummy lane
    w: number;
    h: number;
    up: number[];
    down: number[];
  }
  const items: LayerItem[] = sub.nodes.map((node, i) => ({
    idx: i,
    layer: layer[i],
    realNode: i,
    w: node.w,
    h: node.h,
    up: [],
    down: [],
  }));
  const edgeChains = new Map<string, number[]>();
  for (const key of dedup) {
    const [s, t] = key.split(" ").map(Number);
    const chain: number[] = [s];
    let prevItem = s;
    for (let l = layer[s] + 1; l < layer[t]; l++) {
      const id = items.length;
      items.push({ idx: id, layer: l, realNode: -1, w: SUB_LANE_W, h: 0, up: [prevItem], down: [] });
      items[prevItem].down.push(id);
      chain.push(id);
      prevItem = id;
    }
    items[prevItem].down.push(t);
    items[t].up.push(prevItem);
    chain.push(t);
    edgeChains.set(key, chain);
  }

  const rows: number[][] = Array.from({ length: numLayers }, () => []);
  for (const it of items) rows[it.layer].push(it.idx);

  // Step 3: Crossing minimization (barycenter sweeps + adjacent swaps).
  const pos = new Int32Array(items.length);
  const refreshPos = (r: number) => {
    const row = rows[r];
    for (let i = 0; i < row.length; i++) pos[row[i]] = i;
  };
  for (let r = 0; r < numLayers; r++) refreshPos(r);

  const pairCrossings = (r: number, a: number, b: number, dir: "up" | "down"): number => {
    const la = dir === "up" ? items[a].up : items[a].down;
    const lb = dir === "up" ? items[b].up : items[b].down;
    let c = 0;
    for (const pa of la) for (const pb of lb) if (pos[pa] > pos[pb]) c++;
    return c;
  };

  for (let sweep = 0; sweep < 6; sweep++) {
    const downSweep = sweep % 2 === 0;
    for (let step = 0; step < numLayers; step++) {
      const r = downSweep ? step : numLayers - 1 - step;
      if ((downSweep && r === 0) || (!downSweep && r === numLayers - 1)) continue;
      const dir = downSweep ? "up" : "down";
      const bary = new Map<number, number>();
      for (let i = 0; i < rows[r].length; i++) {
        const it = items[rows[r][i]];
        const nbrs = dir === "up" ? it.up : it.down;
        if (nbrs.length === 0) bary.set(it.idx, i);
        else bary.set(it.idx, nbrs.reduce((sum, q) => sum + pos[q], 0) / nbrs.length);
      }
      rows[r].sort((a, b) => (bary.get(a)! - bary.get(b)!) || (a - b));
      refreshPos(r);
      // Local adjacent swaps to remove residual crossings.
      let improved = true;
      while (improved) {
        improved = false;
        for (let i = 0; i + 1 < rows[r].length; i++) {
          const a = rows[r][i], b = rows[r][i + 1];
          const cur = (r > 0 ? pairCrossings(r, a, b, "up") : 0) + (r + 1 < numLayers ? pairCrossings(r, a, b, "down") : 0);
          const swp = (r > 0 ? pairCrossings(r, b, a, "up") : 0) + (r + 1 < numLayers ? pairCrossings(r, b, a, "down") : 0);
          if (swp < cur) {
            rows[r][i] = b;
            rows[r][i + 1] = a;
            pos[b] = i;
            pos[a] = i + 1;
            improved = true;
          }
        }
      }
    }
  }

  // Step 4: Vertical geometry per row.
  const rowH = new Float64Array(numLayers);
  for (let r = 0; r < numLayers; r++) {
    let mh = 0;
    for (const id of rows[r]) if (items[id].realNode >= 0) mh = Math.max(mh, items[id].h);
    rowH[r] = mh || 24;
  }
  const rowTop = new Float64Array(numLayers);
  const rowBot = new Float64Array(numLayers);
  const rowCenter = new Float64Array(numLayers);
  let curY = SUB_PAD_Y;
  for (let r = 0; r < numLayers; r++) {
    rowTop[r] = curY;
    rowBot[r] = curY + rowH[r];
    rowCenter[r] = curY + rowH[r] / 2;
    curY = rowBot[r] + SUB_GAP_Y;
  }
  const vpH = Math.ceil(rowBot[numLayers - 1] + SUB_PAD_Y);

  // Step 5: Horizontal packing & symmetric PAV alignment within [SUB_PAD_X, vpW - SUB_PAD_X].
  const itemSep = (a: number, b: number) =>
    items[a].realNode >= 0 && items[b].realNode >= 0 ? SUB_GAP_X : SUB_LANE_GAP;
  let maxRowW = 0;
  for (let r = 0; r < numLayers; r++) {
    const row = rows[r];
    let rw = 0;
    for (let i = 0; i < row.length; i++) {
      rw += items[row[i]].w + (i > 0 ? itemSep(row[i - 1], row[i]) : 0);
    }
    maxRowW = Math.max(maxRowW, rw);
  }
  const minVpW = Math.max(0, minOuterW - 2 * SUB_BOX_PAD_X);
  const vpW = Math.ceil(Math.max(minVpW, maxRowW + 2 * SUB_PAD_X));
  const innerLo = SUB_PAD_X;
  const innerHi = vpW - SUB_PAD_X;

  // Store item left-edge coordinates in xLeft.
  const xLeft = new Float64Array(items.length);
  const centerX = (id: number) => xLeft[id] + items[id].w / 2;

  // Initialize every row centered cleanly inside [innerLo, innerHi].
  for (let r = 0; r < numLayers; r++) {
    const row = rows[r];
    let rw = 0;
    for (let i = 0; i < row.length; i++) rw += items[row[i]].w + (i > 0 ? itemSep(row[i - 1], row[i]) : 0);
    let cx = innerLo + (innerHi - innerLo - rw) / 2;
    for (let i = 0; i < row.length; i++) {
      xLeft[row[i]] = cx;
      cx += items[row[i]].w + (i + 1 < row.length ? itemSep(row[i], row[i + 1]) : 0);
    }
  }

  // Monotonic Pool-Adjacent-Violators placement guaranteeing strict order,
  // minimum separation, and containment in [innerLo, innerHi].
  const placeRow = (row: number[], targets: Float64Array, weights: Float64Array) => {
    const k = row.length;
    if (k === 0) return;
    const off = new Float64Array(k);
    for (let i = 1; i < k; i++) off[i] = off[i - 1] + items[row[i - 1]].w + itemSep(row[i - 1], row[i]);
    const pv: number[] = [], pw: number[] = [], pn: number[] = [];
    for (let i = 0; i < k; i++) {
      let v = targets[i] - off[i], vw = weights[i], cnt = 1;
      while (pv.length > 0 && pv[pv.length - 1] >= v) {
        const v2 = pv.pop()!, w2 = pw.pop()!;
        v = (v * vw + v2 * w2) / (vw + w2);
        vw += w2;
        cnt += pn.pop()!;
      }
      pv.push(v);
      pw.push(vw);
      pn.push(cnt);
    }
    const maxV = innerHi - (off[k - 1] + items[row[k - 1]].w);
    for (let p = 0, i = 0; p < pv.length; p++) {
      const v = Math.min(maxV, Math.max(innerLo, pv[p]));
      for (let j = 0; j < pn[p]; j++, i++) xLeft[row[i]] = v + off[i];
    }
  };

  for (let sweep = 0; sweep < 6; sweep++) {
    const downSweep = sweep % 2 === 0;
    for (let step = 0; step < numLayers; step++) {
      const r = downSweep ? step : numLayers - 1 - step;
      const row = rows[r];
      const targets = new Float64Array(row.length);
      const weights = new Float64Array(row.length);
      for (let i = 0; i < row.length; i++) {
        const it = items[row[i]];
        const nbrs = sweep < 2 ? (downSweep ? it.up : it.down) : [...it.up, ...it.down];
        if (nbrs.length === 0) {
          targets[i] = xLeft[it.idx];
          weights[i] = 0.05;
        } else {
          const avgCenter = nbrs.reduce((sum, q) => sum + centerX(q), 0) / nbrs.length;
          targets[i] = avgCenter - it.w / 2;
          weights[i] = it.realNode < 0 ? 4 : nbrs.length;
        }
      }
      placeRow(row, targets, weights);
    }
  }

  // Step 6: Build boxes and routed edges with cleanly distributed ports.
  const boxes: SubLayout["boxes"] = {};
  for (let i = 0; i < n; i++) {
    const node = sub.nodes[i];
    boxes[node.id] = {
      x: centerX(i),
      y: rowCenter[layer[i]],
      w: node.w,
      h: node.h,
    };
  }

  // Distribute outgoing/incoming port x-offsets sorted by opposite endpoint x.
  const outPortX = new Map<string, number>();
  const inPortX = new Map<string, number>();
  const outByNode: { key: string; nextX: number }[][] = Array.from({ length: n }, () => []);
  const inByNode: { key: string; prevX: number }[][] = Array.from({ length: n }, () => []);
  for (const [key, chain] of edgeChains) {
    const s = chain[0], t = chain[chain.length - 1];
    outByNode[s].push({ key, nextX: centerX(chain[1]) });
    inByNode[t].push({ key, prevX: centerX(chain[chain.length - 2]) });
  }
  const spreadPorts = (nodeIdx: number, entries: { key: string; sortX: number }[], targetMap: Map<string, number>) => {
    if (entries.length === 0) return;
    entries.sort((a, b) => a.sortX - b.sortX || (a.key < b.key ? -1 : 1));
    const cx = centerX(nodeIdx);
    const span = items[nodeIdx].w * 0.52;
    const count = entries.length;
    for (let i = 0; i < count; i++) {
      const frac = count === 1 ? 0 : (i / (count - 1)) - 0.5;
      targetMap.set(entries[i].key, cx + frac * span);
    }
  };
  for (let i = 0; i < n; i++) {
    spreadPorts(i, outByNode[i].map((e) => ({ key: e.key, sortX: e.nextX })), outPortX);
    spreadPorts(i, inByNode[i].map((e) => ({ key: e.key, sortX: e.prevX })), inPortX);
  }

  const edges: SubLayout["edges"] = [];
  for (const e of oriented) {
    const key = `${e.s} ${e.t}`;
    const chain = edgeChains.get(key)!;
    const sb = boxes[sub.nodes[e.s].id];
    const tb = boxes[sub.nodes[e.t].id];
    const pts: Point[] = [{ x: outPortX.get(key) ?? sb.x, y: sb.y + sb.h / 2 }];
    for (let k = 1; k < chain.length - 1; k++) {
      const d = chain[k];
      const dx = centerX(d);
      const r = items[d].layer;
      pts.push({ x: dx, y: rowTop[r] }, { x: dx, y: rowBot[r] });
    }
    pts.push({ x: inPortX.get(key) ?? tb.x, y: tb.y - tb.h / 2 });
    if (e.flip) pts.reverse();
    edges.push({ from: e.from, to: e.to, points: pts });
  }

  const outerW = Math.ceil(vpW + 2 * SUB_BOX_PAD_X);
  const outerH = Math.ceil(headerH + SUB_BOX_PAD_TOP + vpH + SUB_BOX_PAD_BOT);
  return {
    outerW,
    outerH,
    sublayout: {
      headerH,
      padX: SUB_BOX_PAD_X,
      padTop: SUB_BOX_PAD_TOP,
      padBot: SUB_BOX_PAD_BOT,
      w: vpW,
      h: vpH,
      boxes,
      edges,
    },
  };
}
