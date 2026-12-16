"use strict";

const assert = require("assert");
const path = require("path");
const { EventEmitter } = require("events");
const { PassThrough } = require("stream");

const extRoot = path.resolve(__dirname, "..");
const { ZedLspClient } = require(path.join(extRoot, "src/lspClient.js"));
const ext = require(path.join(extRoot, "src/extension.js"));

function frame(obj) {
  const body = Buffer.from(JSON.stringify(obj), "utf8");
  return Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`, "utf8"), body]);
}

function createFakeProc() {
  const proc = new EventEmitter();
  proc.stdin = new PassThrough();
  proc.stdout = new PassThrough();
  proc.stderr = new PassThrough();
  proc.kill = () => {
    proc.killed = true;
  };
  return proc;
}

// 1. Strict Content-Length framing rejects malformed headers like "10abc" and resets cleanly.
(async () => {
  const client = new ZedLspClient("zedc", {
    workspaceFolders: [{ uri: "file:///ws-a", name: "ws-a" }],
  });
  const proc = createFakeProc();
  const sent = [];
  proc.stdin.on("data", (chunk) => sent.push(chunk.toString("utf8")));
  client.proc = proc;
  client.initialized = true;
  proc.stdout.on("data", (chunk) => client._onData(chunk));

  // Negative control: malformed Content-Length ("10abc") rejects pending & resets rxBuffer.
  const badPending = new Promise((resolve, reject) => {
    client.pending.set(98, { resolve, reject });
  });
  proc.stdout.write(Buffer.from("Content-Length: 10abc\r\n\r\n0123456789", "utf8"));
  await assert.rejects(badPending, /Invalid or missing Content-Length header/);
  assert.strictEqual(client.rxBuffer.length, 0);
  const pending = new Promise((resolve, reject) => {
    client.pending.set(99, { resolve, reject });
  });
  proc.stdout.write(frame({ jsonrpc: "2.0", id: 99, result: { ok: true } }));
  const res = await pending;
  assert.deepStrictEqual(res, { ok: true }, "valid frame must resolve cleanly");

  // _rejectAll resets rxBuffer, docTexts, and docVersions.
  client.rxBuffer = Buffer.from("stale-bytes", "utf8");
  client.docTexts.set("file:///a.zed", "x = 1;");
  client.docVersions.set("file:///a.zed", 3);
  client._rejectAll(new Error("boom"));
  assert.strictEqual(client.rxBuffer.length, 0);
  assert.strictEqual(client.docTexts.size, 0);
  assert.strictEqual(client.docVersions.size, 0);

  // 2. ensureOpen sends didOpen once, skips duplicate when unchanged, and sends didChange on dirty edit.
  const sent2 = [];
  const proc2 = createFakeProc();
  proc2.stdin.on("data", (chunk) => sent2.push(chunk.toString("utf8")));
  const client2 = new ZedLspClient("zedc", {
    workspaceFolders: [{ uri: "file:///ws-a", name: "ws-a" }],
  });
  client2.proc = proc2;
  client2.initialized = true;
  const uri2 = "file:///ws-a/main.zed";
  client2.ensureOpen(uri2, "f() -> int = 1;\n");
  assert.strictEqual(sent2.length, 1);
  assert.ok(sent2[0].includes("textDocument/didOpen"));

  client2.ensureOpen(uri2, "f() -> int = 1;\n");
  assert.strictEqual(sent2.length, 1, "unchanged doc must not re-send didOpen/didChange");

  client2.ensureOpen(uri2, "f() -> int = 2;\n");
  assert.strictEqual(sent2.length, 2, "dirty doc text must sync via didChange");
  assert.ok(sent2[1].includes("textDocument/didChange"));
  assert.ok(sent2[1].includes("f() -> int = 2;"));

  // 3. onDidCloseTextDocument clears stale diagnostics via delete(doc.uri) and deactivate clears all.
  const diagDeleted = [];
  let diagCleared = 0;
  let closeHandler = null;
  const fakeDiagCollection = {
    set() {},
    delete(uri) {
      diagDeleted.push(uri.toString());
    },
    clear() {
      diagCleared += 1;
    },
    dispose() {},
  };
  const fakeDoc = {
    uri: { toString: () => "file:///ws-a/closed.zed" },
    languageId: "zed",
    version: 1,
    lineCount: 1,
    getText: () => "x = 1;\n",
    lineAt: () => ({ text: "x = 1;" }),
  };
  const mockVscode = {
    Position: class {
      constructor(l, c) {
        this.line = l;
        this.character = c;
      }
    },
    Range: class {
      constructor(s, e) {
        this.start = s;
        this.end = e;
      }
    },
    Selection: class {
      constructor(a, b) {
        this.anchor = a;
        this.active = b;
        this.isEmpty = true;
      }
    },
    TextEdit: class {},
    NotebookCellOutput: class {},
    NotebookCellOutputItem: { json: () => ({}), text: () => ({}) },
    workspace: {
      workspaceFolders: [{ uri: { toString: () => "file:///ws-a" }, name: "ws-a" }],
      getConfiguration: () => ({ get: (_k, d) => d }),
      registerNotebookSerializer: () => ({ dispose() {} }),
      onDidOpenTextDocument: () => ({ dispose() {} }),
      onDidChangeTextDocument: () => ({ dispose() {} }),
      onDidCloseTextDocument(cb) {
        closeHandler = cb;
        return { dispose() {} };
      },
    },
    languages: {
      registerDocumentFormattingEditProvider: () => ({ dispose() {} }),
      createDiagnosticCollection: () => fakeDiagCollection,
    },
    window: {
      activeTextEditor: null,
      createTextEditorDecorationType: () => ({ dispose() {} }),
    },
    notebooks: {
      createNotebookController: () => ({ dispose() {} }),
    },
    commands: {
      registerCommand: () => ({ dispose() {} }),
    },
  };

  const ctx = { subscriptions: [] };
  ext.activate(ctx, mockVscode);
  assert.strictEqual(typeof closeHandler, "function", "close handler must be registered");
  closeHandler(fakeDoc);
  assert.deepStrictEqual(diagDeleted, ["file:///ws-a/closed.zed"]);
  ext.deactivate();
  assert.ok(diagCleared >= 1, "deactivate must clear diagnostic collection");

  // 7. Pull diagnostics (textDocument/diagnostic) compatibility + push-only fallback (-32601)
  const { pullDocumentDiagnostics } = require("../src/lspProviders");
  const pulled = [];
  const pullDiagCol = { set: (u, ds) => pulled.push({ u, ds }) };
  const fakePullClient = {
    async initialize() { return {}; },
    ensureOpen() {},
    async request(method, params) {
      assert.strictEqual(method, "textDocument/diagnostic");
      return {
        kind: "full",
        items: [{
          range: { start: { line: 0, character: 0 }, end: { line: 0, character: 4 } },
          severity: 1,
          code: "E_TYPE_MISMATCH",
          message: "pull diagnostic test",
        }],
      };
    },
  };
  await pullDocumentDiagnostics(
    mockVscode,
    pullDiagCol,
    fakePullClient,
    { uri: { toString: () => "file:///ws-a/pull.zed" }, getText: () => "main() = 1;" }
  );
  assert.strictEqual(pulled.length, 1);
  assert.strictEqual(pulled[0].ds[0].code, "E_TYPE_MISMATCH");

  const fakePushOnlyClient = {
    async initialize() { return {}; },
    ensureOpen() {},
    async request() { throw new Error("LSP error -32601: method not found"); },
  };
  const fallbackRes = await pullDocumentDiagnostics(
    mockVscode,
    pullDiagCol,
    fakePushOnlyClient,
    { uri: { toString: () => "file:///ws-a/push.zed" }, getText: () => "main() = 1;" }
  );
  assert.strictEqual(fallbackRes, null);

  console.log("audit_regressions.test.js: PASS");
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
