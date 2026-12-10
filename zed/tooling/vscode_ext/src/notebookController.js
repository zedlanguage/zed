"use strict";

const { spawn } = require("child_process");
const { parseJsonLines } = require("./lspClient");

const NOTEBOOK_TYPE = "zed-sketchbook-notebook";
const RENDERER_MIME_SKETCHBOOK = "application/vnd.zed.sketchbook+json";
const RENDERER_MIME_DAG_MARGIN = "application/vnd.zed.dag-margin+json";

/**
 * Deterministic 32-bit FNV-1a digest for cell outputs and live-doc ZIR checks.
 * @param {string} text
 * @returns {string}
 */
function fnv1aHex(text) {
  let hash = 0x811c9dc5;
  const buf = Buffer.from(String(text), "utf8");
  for (let i = 0; i < buf.length; i += 1) {
    hash ^= buf[i];
    hash = Math.imul(hash, 0x01000193) >>> 0;
  }
  return hash.toString(16).padStart(8, "0");
}

/**
 * Computes `O(V + E)` Kahn topological order over notebook cells (`deps: number[]`),
 * rejecting cycles fail-closed with `{ ok: false, err: "#cellCycle" }`.
 * @param {Array<{ id: number, deps?: number[] }>} cells
 * @returns {{ ok: boolean, err: string | null, order: number[] }}
 */
function topoSortCells(cells) {
  const n = cells.length;
  const indeg = new Array(n).fill(0);
  const adj = Array.from({ length: n }, () => []);
  for (let i = 0; i < n; i += 1) {
    const deps = Array.isArray(cells[i].deps) ? cells[i].deps : [];
    for (const dep of deps) {
      if (!Number.isInteger(dep) || dep < 0 || dep >= n) {
        return { ok: false, err: "#invalidCellId", order: [] };
      }
      adj[dep].push(i);
      indeg[i] += 1;
    }
  }
  const queue = [];
  for (let i = 0; i < n; i += 1) {
    if (indeg[i] === 0) {
      queue.push(i);
    }
  }
  const order = [];
  let head = 0;
  while (head < queue.length) {
    const u = queue[head++];
    order.push(u);
    for (const v of adj[u]) {
      indeg[v] -= 1;
      if (indeg[v] === 0) {
        queue.push(v);
      }
    }
  }
  if (order.length !== n) {
    return { ok: false, err: "#cellCycle", order: [] };
  }
  return { ok: true, err: null, order };
}

/**
 * Zero-dependency `.znb` notebook serializer implementing VS Code's
 * `NotebookSerializer` contract (`deserializeNotebook` / `serializeNotebook`).
 */
class ZnbSerializer {
  deserializeNotebook(content) {
    const raw = Buffer.isBuffer(content) ? content.toString("utf8") : String(content || "");
    if (raw.trim().length === 0) {
      return { cells: [] };
    }
    const parsed = JSON.parse(raw);
    if (!parsed || parsed.format !== "znb" || !Array.isArray(parsed.cells)) {
      throw new Error("Malformed .znb sketchbook file: expected { format: 'znb', cells: [...] }");
    }
    const cells = parsed.cells.map((cell, idx) => ({
      kind: cell.kind === "markdown" ? 1 : 2,
      languageId: cell.kind === "markdown" ? "markdown" : "zed",
      value: typeof cell.source === "string" ? cell.source : "",
      metadata: {
        cellId: Number.isInteger(cell.id) ? cell.id : idx,
        deps: Array.isArray(cell.deps) ? cell.deps.slice() : [],
        stratum: typeof cell.stratum === "string" ? cell.stratum : "WaveReactive",
      },
    }));
    return { cells };
  }

  serializeNotebook(data) {
    const cells = (data && Array.isArray(data.cells) ? data.cells : []).map((cell, idx) => {
      const meta = cell.metadata || {};
      return {
        id: Number.isInteger(meta.cellId) ? meta.cellId : idx,
        kind: cell.kind === 1 ? "markdown" : "code",
        stratum: typeof meta.stratum === "string" ? meta.stratum : "WaveReactive",
        deps: Array.isArray(meta.deps) ? meta.deps.slice() : [],
        source: typeof cell.value === "string" ? cell.value : "",
      };
    });
    const payload = {
      format: "znb",
      schemaVersion: 1,
      cellCount: cells.length,
      cells,
    };
    return Buffer.from(JSON.stringify(payload, null, 2) + "\n", "utf8");
  }
}

/**
 * Lightweight stdio JSON-line client for `zedc kernel`.
 */
class ZedKernelClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.dotAssign = Boolean(opts.dotAssign);
    this.proc = null;
    this.queue = [];
    this.rxText = "";
  }

  start() {
    if (this.proc) {
      return;
    }
    const args = ["kernel"];
    if (this.dotAssign) {
      args.push("--dot-assign");
    }
    const child = spawn(this.binaryPath, args, {
      stdio: ["pipe", "pipe", "ignore"],
    });
    this.proc = child;
    child.stdout.setEncoding("utf8");
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc kernel exited")));
    child.on("error", (err) => this._rejectAll(err));
  }

  _onData(chunk) {
    this.rxText += chunk;
    let parsed;
    try {
      parsed = parseJsonLines(this.rxText);
    } catch (err) {
      this._rejectAll(err);
      return;
    }
    this.rxText = parsed.remainder;
    for (const msg of parsed.messages) {
      const entry = this.queue.shift();
      if (entry) {
        entry.resolve(msg);
      }
    }
  }

  _rejectAll(err) {
    while (this.queue.length > 0) {
      this.queue.shift().reject(err);
    }
    this.proc = null;
  }

  send(msg) {
    this.start();
    const line = JSON.stringify(msg) + "\n";
    return new Promise((resolve, reject) => {
      this.queue.push({ resolve, reject });
      this.proc.stdin.write(line, "utf8");
    });
  }

  execute(code) {
    return this.send({ msg_type: "execute_request", code });
  }

  inspect(code) {
    return this.send({ msg_type: "inspect_request", code });
  }

  async shutdown() {
    if (!this.proc) {
      return;
    }
    const child = this.proc;
    try {
      await this.send({ msg_type: "shutdown_request" });
      child.stdin.end();
    } catch (_) {
      child.kill();
    }
    this.proc = null;
  }
}

/**
 * Reactive Sketchbook notebook controller with early-cutoff digest tracking
 * and VS Code `NotebookController` integration.
 */
class SketchbookNotebookController {
  constructor(vscodeApi, options) {
    const opts = options || {};
    this.vscode = vscodeApi || null;
    this.binaryPath = opts.binaryPath || "zedc";
    this.dotAssign = Boolean(opts.dotAssign);
    this.evaluator = opts.evaluator || null;
    this.kernel = null;
    this.lastDigests = new Map();
    this.executionOrder = 0;
    this.controller = null;

    if (this.vscode && this.vscode.notebooks && this.vscode.notebooks.createNotebookController) {
      this.controller = this.vscode.notebooks.createNotebookController(
        "zed-sketchbook-controller",
        NOTEBOOK_TYPE,
        "Zed Reactive Sketchbook"
      );
      this.controller.supportedLanguages = ["zed"];
      this.controller.supportsExecutionOrder = true;
      this.controller.executeHandler = (cells, notebook) =>
        this.executeCells(cells, notebook);
    }
  }

  async _evaluateCode(code) {
    if (typeof this.evaluator === "function") {
      return this.evaluator(code);
    }
    if (!this.kernel) {
      this.kernel = new ZedKernelClient(this.binaryPath, { dotAssign: this.dotAssign });
    }
    return this.kernel.execute(code);
  }

  /**
   * Executes cells in topological dependency order with early-cutoff detection.
   * @param {Array<object>} cells
   * @param {object} [notebook]
   * @returns {Promise<{ ok: boolean, err: string | null, results: Array<object> }>}
   */
  async executeCells(cells, notebook) {
    const cellList = Array.isArray(cells) ? cells : [];
    const graphCells = cellList.map((cell, idx) => ({
      id: idx,
      deps: cell.metadata && Array.isArray(cell.metadata.deps) ? cell.metadata.deps : [],
    }));
    const topo = topoSortCells(graphCells);
    if (!topo.ok) {
      return { ok: false, err: topo.err, results: [] };
    }

    const results = [];
    for (const idx of topo.order) {
      const cell = cellList[idx];
      const exec = this.controller ? this.controller.createNotebookCellExecution(cell) : null;
      this.executionOrder += 1;
      if (exec) {
        exec.executionOrder = this.executionOrder;
        exec.start(Date.now());
      }
      const code = cell.document ? cell.document.getText() : String(cell.value || "");
      const meta = cell.metadata || {};
      const cellKey = `${notebook && notebook.uri ? notebook.uri.toString() : "mem"}#${idx}`;

      try {
        const reply = await this._evaluateCode(code);
        const valueStr =
          reply && typeof reply.output === "string"
            ? reply.output
            : reply && typeof reply.value !== "undefined"
              ? String(reply.value)
              : "";
        const digest = fnv1aHex(valueStr);
        const earlyCutoff = this.lastDigests.get(cellKey) === digest;
        this.lastDigests.set(cellKey, digest);

        const payload = {
          kind: "sketchbook-cell",
          cellId: Number.isInteger(meta.cellId) ? meta.cellId : idx,
          stratum: meta.stratum || "WaveReactive",
          value: valueStr,
          digest,
          earlyCutoff,
          status: reply && reply.status ? reply.status : "ok",
        };
        if (exec && this.vscode && this.vscode.NotebookCellOutput && this.vscode.NotebookCellOutputItem) {
          const items = [
            this.vscode.NotebookCellOutputItem.json(payload, RENDERER_MIME_SKETCHBOOK),
            this.vscode.NotebookCellOutputItem.text(valueStr, "text/plain"),
          ];
          exec.replaceOutput([new this.vscode.NotebookCellOutput(items)]);
          exec.end(payload.status === "ok", Date.now());
        }
        results.push(payload);
      } catch (err) {
        const msg = err && err.message ? err.message : String(err);
        if (exec && this.vscode && this.vscode.NotebookCellOutput && this.vscode.NotebookCellOutputItem) {
          exec.replaceOutput([
            new this.vscode.NotebookCellOutput([
              this.vscode.NotebookCellOutputItem.text(msg, "text/plain"),
            ]),
          ]);
          exec.end(false, Date.now());
        }
        results.push({ cellId: idx, status: "error", error: msg, earlyCutoff: false });
      }
    }
    return { ok: true, err: null, results };
  }

  dispose() {
    if (this.controller && typeof this.controller.dispose === "function") {
      this.controller.dispose();
    }
    if (this.kernel) {
      this.kernel.shutdown().catch(() => {});
    }
    this.lastDigests.clear();
  }
}

/**
 * Parses a reactive live document (`.zmd`) into prose, fenced `zed` code blocks,
 * and `{@eval expr}` slots, preserving a prose-invariant ZIR digest over code only.
 * @param {string} source
 */
function syncLiveDocument(source, evalFn) {
  const text = typeof source === "string" ? source : "";
  const codeBlocks = [];
  const fenceRe = /```zed\r?\n([\s\S]*?)```/g;
  let match;
  while ((match = fenceRe.exec(text)) !== null) {
    codeBlocks.push(match[1].trim());
  }
  const zirDigest = fnv1aHex(codeBlocks.join("\n---\n"));

  let syncedEvals = 0;
  let staleRemaining = 0;
  const updated = text.replace(/\{@eval\s+([^}]+)\}/g, (full, expr) => {
    if (typeof evalFn !== "function") {
      staleRemaining += 1;
      return full;
    }
    syncedEvals += 1;
    const val = evalFn(expr.trim(), codeBlocks);
    return `{@eval ${expr.trim()} /* = ${val} */}`;
  });

  return {
    zirDigest,
    codeBlockCount: codeBlocks.length,
    syncedEvals,
    staleRemaining,
    updatedText: updated,
  };
}

module.exports = {
  NOTEBOOK_TYPE,
  RENDERER_MIME_DAG_MARGIN,
  RENDERER_MIME_SKETCHBOOK,
  SketchbookNotebookController,
  ZedKernelClient,
  ZnbSerializer,
  fnv1aHex,
  syncLiveDocument,
  topoSortCells,
};
