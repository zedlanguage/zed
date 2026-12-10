"use strict";

const EDGE_DATA = 0;
const EDGE_BACK = 1;
const EDGE_REACTIVE = 2;
const MAX_TRACK_CAP = 16;

const STRATUM_COLORS = Object.freeze({
  0: "#64748b",
  1: "#0ea5e9",
  2: "#f59e0b",
});

/**
 * Extracts the expression text from a tool-only pure watch-probe line (`//> <expr>`),
 * returning `null` if the line is not a non-empty watch probe.
 * @param {string} lineText
 * @returns {string | null}
 */
function extractWatchProbeExpr(lineText) {
  if (typeof lineText !== "string") {
    return null;
  }
  const trimmed = lineText.trimStart();
  if (!trimmed.startsWith("//>")) {
    return null;
  }
  const expr = trimmed.slice(3).trim();
  return expr.length > 0 ? expr : null;
}

/**
 * Scans a Zed document for all pure watch probes (`//> <expr>`), returning
 * `{ line, expr, rawLine }[]` in ascending line order (`O(|source|)`).
 * @param {string} source
 * @returns {Array<{ line: number, expr: string, rawLine: string }>}
 */
function parseWatchProbes(source) {
  if (typeof source !== "string" || source.length === 0) {
    return [];
  }
  const lines = source.split(/\r?\n/);
  const probes = [];
  for (let i = 0; i < lines.length; i += 1) {
    const expr = extractWatchProbeExpr(lines[i]);
    if (expr !== null) {
      probes.push({ line: i, expr, rawLine: lines[i] });
    }
  }
  return probes;
}

/**
 * Formats an inline inlay label for a pure watch probe (`//> expr => value`).
 * @param {string} expr
 * @param {string} result
 * @returns {string}
 */
function formatWatchProbeInlay(expr, result) {
  return `//> ${expr} => ${result}`;
}

/**
 * Promotes a pure watch probe (`//> fn_name(args)` or `//> expr`) and its
 * observed value into a structured inline `test { input -> expected }` row.
 * @param {string} source
 * @param {number} probeLine
 * @param {string} observedValue
 * @returns {{ ok: boolean, targetFn: string | null, rowText: string, updatedSource: string }}
 */
function promoteWatchProbeToTest(source, probeLine, observedValue) {
  const lines = source.split(/\r?\n/);
  if (probeLine < 0 || probeLine >= lines.length) {
    return { ok: false, targetFn: null, rowText: "", updatedSource: source };
  }
  const expr = extractWatchProbeExpr(lines[probeLine]);
  if (expr === null) {
    return { ok: false, targetFn: null, rowText: "", updatedSource: source };
  }
  const callMatch = /^([A-Za-z_][A-Za-z0-9_]*)\((.*)\)$/.exec(expr);
  const targetFn = callMatch ? callMatch[1] : null;
  const inputText = callMatch ? callMatch[2].trim() : expr;
  const rowText = `${inputText} -> ${String(observedValue).trim()}`;

  // Attach into an existing `test { ... }` block on `targetFn` if present, else replace probe line.
  const outLines = lines.slice();
  if (targetFn) {
    const fnRe = new RegExp(`^\\s*${targetFn}\\s*\\(`);
    for (let i = 0; i < outLines.length; i += 1) {
      if (!fnRe.test(outLines[i])) {
        continue;
      }
      for (let j = i; j < Math.min(outLines.length, i + 8); j += 1) {
        if (/\btest\s*\{/.test(outLines[j])) {
          for (let k = j; k < Math.min(outLines.length, j + 32); k += 1) {
            if (/^\s*\}/.test(outLines[k])) {
              outLines.splice(k, 0, `    ${rowText},`);
              outLines.splice(probeLine >= k ? probeLine + 1 : probeLine, 1);
              return { ok: true, targetFn, rowText, updatedSource: outLines.join("\n") };
            }
          }
        }
      }
    }
  }
  outLines[probeLine] = `// promoted test row: test { ${rowText} }`;
  return { ok: true, targetFn, rowText, updatedSource: outLines.join("\n") };
}

/**
 * Extracts a line-level binding dependency graph from a Zed buffer in `O(V + E)`
 * for visual DAG margin layout and cone folding.
 * @param {string} source
 * @returns {object}
 */
function extractLineDependencyGraph(source) {
  const lines = typeof source === "string" ? source.split(/\r?\n/) : [];
  const numLines = lines.length;
  const lineStrata = new Array(numLines).fill(0);
  const lineDirty = new Array(numLines).fill(false);
  const lineCutoff = new Array(numLines).fill(false);
  const lineRankGroup = new Array(numLines).fill(0);
  const defLineByName = new Map();

  // Pass 1: record binding definitions and rank-sensitive constructs (match/emit).
  let rankGroup = 0;
  for (let i = 0; i < numLines; i += 1) {
    const trimmed = lines[i].trim();
    if (trimmed.startsWith("//") || trimmed.length === 0) {
      continue;
    }
    if (/^(?:match\b|emit\b|return\b)/.test(trimmed)) {
      rankGroup += 1;
      lineRankGroup[i] = rankGroup;
    }
    if (trimmed.includes("<-") || trimmed.includes("Stream")) {
      lineStrata[i] = 2;
    } else if (trimmed.includes("initial ")) {
      lineStrata[i] = 1;
    }
    const bindMatch = /^(?:local\s+)?\.?([A-Za-z_][A-Za-z0-9_]*)\s*(?::[^=]+)?=(?!=)/.exec(trimmed);
    const fnMatch = /^(?:local\s+)?([A-Za-z_][A-Za-z0-9_]*)\s*\(/.exec(trimmed);
    const name = bindMatch ? bindMatch[1] : fnMatch ? fnMatch[1] : null;
    if (name && !defLineByName.has(name)) {
      defLineByName.set(name, i);
    }
  }

  // Pass 2: connect referenced identifiers to defining lines (distinguishing back-edges).
  const edgeSrc = [];
  const edgeDst = [];
  const edgeKind = [];
  const seenEdges = new Set();
  for (let i = 0; i < numLines; i += 1) {
    const codePart = lines[i].split("//")[0];
    const eqIdx = codePart.indexOf("=");
    const rhs = eqIdx !== -1 ? codePart.slice(eqIdx + 1) : codePart;
    const tokens = rhs.match(/\b[A-Za-z_][A-Za-z0-9_]*\b/g);
    if (!tokens) {
      continue;
    }
    for (const tok of tokens) {
      const defLine = defLineByName.get(tok);
      if (defLine === undefined || defLine === i) {
        continue;
      }
      const key = `${defLine}:${i}`;
      if (seenEdges.has(key)) {
        continue;
      }
      seenEdges.add(key);
      edgeSrc.push(defLine);
      edgeDst.push(i);
      const isBack = defLine > i || tok.endsWith("'");
      edgeKind.push(isBack ? EDGE_BACK : lineStrata[defLine] === 2 ? EDGE_REACTIVE : EDGE_DATA);
    }
  }

  return {
    numLines,
    lineStrata,
    lineDirty,
    lineCutoff,
    lineRankGroup,
    edgeSrc,
    edgeDst,
    edgeKind,
  };
}

/**
 * Performs `O(V + E)` greedy interval lane assignment mirroring `dag_margin.zed`.
 * @param {object} inp
 * @returns {object}
 */
function computeDagMarginLayout(inp) {
  const n = inp && Number.isInteger(inp.numLines) ? inp.numLines : -1;
  if (
    n < 0 ||
    !Array.isArray(inp.lineStrata) ||
    inp.lineStrata.length !== n ||
    inp.lineDirty.length !== n ||
    inp.lineCutoff.length !== n ||
    inp.lineRankGroup.length !== n ||
    inp.edgeSrc.length !== inp.edgeDst.length ||
    inp.edgeSrc.length !== inp.edgeKind.length
  ) {
    return { ok: false, err: -1, numLines: 0, maxLanes: 0, backEdgeCount: 0, dirtyCount: 0, cutoffCount: 0 };
  }

  const m = inp.edgeSrc.length;
  const edgeLanes = new Array(m).fill(0);
  const edgeKindsEff = new Array(m).fill(EDGE_DATA);
  const laneEnd = [];
  let backEdgeCount = 0;

  for (let e = 0; e < m; e += 1) {
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s < 0 || s >= n || d < 0 || d >= n) {
      return { ok: false, err: -2, numLines: n, maxLanes: 0, backEdgeCount: 0, dirtyCount: 0, cutoffCount: 0 };
    }
    const lo = Math.min(s, d);
    const hi = Math.max(s, d);
    const isBack = inp.edgeKind[e] === EDGE_BACK || s > d;
    edgeKindsEff[e] = isBack ? EDGE_BACK : inp.edgeKind[e];
    if (isBack) {
      backEdgeCount += 1;
    }
    let assigned = -1;
    for (let lane = 0; lane < laneEnd.length; lane += 1) {
      if (laneEnd[lane] < lo) {
        laneEnd[lane] = hi;
        assigned = lane;
        break;
      }
    }
    if (assigned === -1) {
      if (laneEnd.length < MAX_TRACK_CAP) {
        assigned = laneEnd.length;
        laneEnd.push(hi);
      } else {
        assigned = MAX_TRACK_CAP - 1;
        laneEnd[assigned] = Math.max(laneEnd[assigned], hi);
      }
    }
    edgeLanes[e] = assigned;
  }

  let dirtyCount = 0;
  let cutoffCount = 0;
  for (let i = 0; i < n; i += 1) {
    if (inp.lineDirty[i]) {
      dirtyCount += 1;
    }
    if (inp.lineCutoff[i]) {
      cutoffCount += 1;
    }
  }

  return {
    ok: true,
    err: 0,
    numLines: n,
    edgeLanes,
    edgeKindsEff,
    lineStrata: inp.lineStrata.slice(),
    lineDirty: inp.lineDirty.slice(),
    lineCutoff: inp.lineCutoff.slice(),
    maxLanes: laneEnd.length,
    backEdgeCount,
    dirtyCount,
    cutoffCount,
  };
}

/**
 * Computes exact cyclic-safe upstream + downstream dependency cone from
 * `selectedLine` in iterative `O(V + E)` time using visited sets.
 * @param {object} inp
 * @param {number} selectedLine
 * @returns {object}
 */
function selectDependencyCone(inp, selectedLine) {
  const n = inp.numLines;
  if (selectedLine < 0 || selectedLine >= n) {
    return { ok: false, err: -2, selectedLine, inCone: [], upstreamCount: 0, downstreamCount: 0, foldedVisibleCount: 0 };
  }
  const fwd = Array.from({ length: n }, () => []);
  const rev = Array.from({ length: n }, () => []);
  for (let e = 0; e < inp.edgeSrc.length; e += 1) {
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s >= 0 && s < n && d >= 0 && d < n) {
      fwd[s].push(d);
      rev[d].push(s);
    }
  }

  const bfs = (adj) => {
    const seen = new Array(n).fill(false);
    const queue = [selectedLine];
    seen[selectedLine] = true;
    let head = 0;
    let count = 0;
    while (head < queue.length) {
      const u = queue[head++];
      for (const v of adj[u]) {
        if (!seen[v]) {
          seen[v] = true;
          count += 1;
          queue.push(v);
        }
      }
    }
    return { seen, count };
  };

  const up = bfs(rev);
  const down = bfs(fwd);
  const inCone = new Array(n);
  let visible = 0;
  for (let i = 0; i < n; i += 1) {
    inCone[i] = up.seen[i] || down.seen[i];
    if (inCone[i]) {
      visible += 1;
    }
  }
  return {
    ok: true,
    err: 0,
    selectedLine,
    inCone,
    upstreamCount: up.count,
    downstreamCount: down.count,
    foldedVisibleCount: visible,
  };
}

/**
 * Validates whether dragging `srcLine` to `dstLine` preserves rank-sensitive
 * constructs and partial-order dependency edges (`dag_margin.zed`).
 * @param {object} inp
 * @param {number} srcLine
 * @param {number} dstLine
 * @returns {{ allowed: boolean, err: number, srcLine: number, dstLine: number }}
 */
function canDragLine(inp, srcLine, dstLine) {
  const n = inp.numLines;
  if (srcLine < 0 || srcLine >= n || dstLine < 0 || dstLine >= n) {
    return { allowed: false, err: -2, srcLine, dstLine };
  }
  if (inp.lineRankGroup[srcLine] !== 0) {
    return { allowed: false, err: -4, srcLine, dstLine };
  }
  const lo = Math.min(srcLine, dstLine);
  const hi = Math.max(srcLine, dstLine);
  for (let i = lo; i <= hi; i += 1) {
    if (i !== srcLine && inp.lineRankGroup[i] !== 0) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
  }
  for (let e = 0; e < inp.edgeSrc.length; e += 1) {
    if (inp.edgeKind[e] === EDGE_BACK) {
      continue;
    }
    const s = inp.edgeSrc[e];
    const d = inp.edgeDst[e];
    if (s === srcLine && dstLine >= d) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
    if (d === srcLine && dstLine <= s) {
      return { allowed: false, err: -4, srcLine, dstLine };
    }
  }
  return { allowed: true, err: 0, srcLine, dstLine };
}

/**
 * Builds a canonical `zed/dagMargin` notification payload matching `vscode_proto.zed`.
 * @param {string} uri
 * @param {number} revision
 * @param {object} layout
 */
function buildDagMarginNotification(uri, revision, layout) {
  return {
    jsonrpc: "2.0",
    method: "zed/dagMargin",
    params: {
      uri,
      revision,
      maxLanes: layout.maxLanes,
      dirtyCount: layout.dirtyCount,
      cutoffCount: layout.cutoffCount,
      backEdges: layout.backEdgeCount,
    },
  };
}

/**
 * Manages visual DAG margin toggle state, per-URI layouts, watch-probe caches,
 * and VS Code editor decorations when running inside VS Code.
 */
class DagMarginManager {
  constructor(vscodeApi) {
    this.vscode = vscodeApi || null;
    this.enabled = true;
    this.layoutsByUri = new Map();
    this.probesByUri = new Map();
    this.decorationType =
      this.vscode && this.vscode.window && this.vscode.window.createTextEditorDecorationType
        ? this.vscode.window.createTextEditorDecorationType({
            isWholeLine: false,
            after: { margin: "0 0 0 1.2em", color: "#64748b" },
          })
        : null;
  }

  toggle(editor) {
    this.enabled = !this.enabled;
    if (editor) {
      this.refreshEditor(editor);
    }
    return this.enabled;
  }

  applyServerNotification(params) {
    if (!params || typeof params.uri !== "string") {
      return;
    }
    this.layoutsByUri.set(params.uri, params);
  }

  applyWatchProbeNotification(params) {
    if (!params || typeof params.uri !== "string") {
      return;
    }
    if (!this.probesByUri.has(params.uri)) {
      this.probesByUri.set(params.uri, new Map());
    }
    this.probesByUri.get(params.uri).set(params.line, params);
  }

  refreshEditor(editor) {
    if (!editor || !editor.document) {
      return null;
    }
    const uri = editor.document.uri.toString();
    const source = editor.document.getText();
    const graph = extractLineDependencyGraph(source);
    const layout = computeDagMarginLayout(graph);
    this.layoutsByUri.set(uri, {
      uri,
      revision: editor.document.version || 0,
      maxLanes: layout.maxLanes,
      dirtyCount: layout.dirtyCount,
      cutoffCount: layout.cutoffCount,
      backEdges: layout.backEdgeCount,
      graph,
      layout,
    });
    if (this.decorationType && typeof editor.setDecorations === "function") {
      if (!this.enabled) {
        editor.setDecorations(this.decorationType, []);
      } else {
        const decs = [];
        const probeMap = this.probesByUri.get(uri);
        for (const p of parseWatchProbes(source)) {
          const cached = probeMap ? probeMap.get(p.line) : null;
          const label = cached ? ` => ${cached.result}` : " [watch probe]";
          if (this.vscode && this.vscode.Range && this.vscode.Position) {
            const endCol = p.rawLine.length;
            decs.push({
              range: new this.vscode.Range(
                new this.vscode.Position(p.line, endCol),
                new this.vscode.Position(p.line, endCol)
              ),
              renderOptions: { after: { contentText: label } },
            });
          }
        }
        editor.setDecorations(this.decorationType, decs);
      }
    }
    return layout;
  }

  foldConeForEditor(editor) {
    if (!editor || !editor.document) {
      return null;
    }
    const graph = extractLineDependencyGraph(editor.document.getText());
    const line = editor.selection && editor.selection.active ? editor.selection.active.line : 0;
    return selectDependencyCone(graph, line);
  }

  dispose() {
    if (this.decorationType && typeof this.decorationType.dispose === "function") {
      this.decorationType.dispose();
    }
    this.layoutsByUri.clear();
    this.probesByUri.clear();
  }
}

module.exports = {
  DagMarginManager,
  EDGE_BACK,
  EDGE_DATA,
  EDGE_REACTIVE,
  STRATUM_COLORS,
  buildDagMarginNotification,
  canDragLine,
  computeDagMarginLayout,
  extractLineDependencyGraph,
  extractWatchProbeExpr,
  formatWatchProbeInlay,
  parseWatchProbes,
  promoteWatchProbeToTest,
  selectDependencyCone,
};
