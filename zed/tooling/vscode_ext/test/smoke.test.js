"use strict";

const assert = require("assert");
const fs = require("fs");
const path = require("path");

const extRoot = path.resolve(__dirname, "..");
const pkgPath = path.join(extRoot, "package.json");
const pkg = JSON.parse(fs.readFileSync(pkgPath, "utf8"));

// 1. Verify every declared entrypoint & resource in package.json exists on disk.
const mainPath = path.resolve(extRoot, pkg.main);
assert.ok(fs.existsSync(mainPath), `Missing main entrypoint: ${pkg.main}`);

const grammarPath = path.resolve(extRoot, pkg.contributes.grammars[0].path);
assert.ok(fs.existsSync(grammarPath), `Missing TextMate grammar: ${grammarPath}`);
const grammar = JSON.parse(fs.readFileSync(grammarPath, "utf8"));
assert.strictEqual(grammar.scopeName, "source.zed");

const rendererEntry = pkg.contributes.notebookRenderer[0].entrypoint;
const rendererPath = path.resolve(extRoot, rendererEntry);
assert.ok(fs.existsSync(rendererPath), `Missing notebook renderer: ${rendererEntry}`);

const ext = require(mainPath);
const renderer = require(rendererPath);

// 2. Verify all 6 contributed commands + activation hooks via a headless mock VS Code host.
function createMockVscode(initialText) {
  const registeredCommands = new Map();
  const registeredSerializers = new Map();
  const registeredFormatters = [];
  let openedNotebooks = 0;

  class Position {
    constructor(line, character) {
      this.line = line;
      this.character = character;
    }
  }
  class Range {
    constructor(start, end) {
      this.start = start;
      this.end = end;
    }
  }
  class Selection {
    constructor(anchor, active) {
      this.anchor = anchor;
      this.active = active;
      this.isEmpty = anchor.line === active.line && anchor.character === active.character;
    }
  }
  class TextEdit {
    constructor(range, newText) {
      this.range = range;
      this.newText = newText;
    }
  }
  class NotebookCellOutput {
    constructor(items) {
      this.items = items;
    }
  }
  const NotebookCellOutputItem = {
    json(value, mime) {
      return { mime, data: value };
    },
    text(value, mime) {
      return { mime: mime || "text/plain", data: value };
    },
  };

  let docText = initialText;
  const mockDoc = {
    uri: { toString: () => "file:///demo.zed" },
    languageId: "zed",
    version: 1,
    get lineCount() {
      return docText.split("\n").length;
    },
    getText() {
      return docText;
    },
    lineAt(idx) {
      return { text: docText.split("\n")[idx] || "" };
    },
  };
  const mockEditor = {
    document: mockDoc,
    selection: new Selection(new Position(2, 0), new Position(2, 0)),
    selections: [new Selection(new Position(2, 0), new Position(2, 0))],
    decorations: [],
    setDecorations(_type, decs) {
      this.decorations = decs;
    },
    async edit(cb) {
      cb({
        replace(_range, nextText) {
          docText = nextText;
          mockDoc.version += 1;
        },
      });
      return true;
    },
  };

  const api = {
    Position,
    Range,
    Selection,
    TextEdit,
    NotebookCellOutput,
    NotebookCellOutputItem,
    registeredCommands,
    registeredSerializers,
    registeredFormatters,
    mockEditor,
    get openedNotebooks() {
      return openedNotebooks;
    },
    workspace: {
      getConfiguration() {
        return {
          get(_k, defVal) {
            return defVal;
          },
        };
      },
      registerNotebookSerializer(type, serializer) {
        registeredSerializers.set(type, serializer);
        return { dispose() {} };
      },
      async openNotebookDocument(type, content) {
        openedNotebooks += 1;
        return { notebookType: type, content, uri: { toString: () => "untitled:sketch.znb" } };
      },
      onDidOpenTextDocument() {
        return { dispose() {} };
      },
      onDidCloseTextDocument() {
        return { dispose() {} };
      },
      onDidChangeTextDocument() {
        return { dispose() {} };
      },
    },
    languages: {
      registerDocumentFormattingEditProvider(lang, provider) {
        registeredFormatters.push({ lang, provider });
        return { dispose() {} };
      },
    },
    window: {
      activeTextEditor: mockEditor,
      createTextEditorDecorationType() {
        return { dispose() {} };
      },
      async showNotebookDocument(doc) {
        return doc;
      },
    },
    notebooks: {
      createNotebookController(id, notebookType, label) {
        return {
          id,
          notebookType,
          label,
          createNotebookCellExecution() {
            return {
              executionOrder: 0,
              start() {},
              replaceOutput() {},
              end() {},
            };
          },
          dispose() {},
        };
      },
    },
    commands: {
      registerCommand(id, handler) {
        registeredCommands.set(id, handler);
        return { dispose() {} };
      },
    },
  };
  return api;
}

const sampleZed = [
  "inc(x: int) -> int = x + 1",
  "test { 1 -> 2, }",
  "//> inc(41)",
  "a = 10;",
  "b = a + 5;",
  "c = b * 2;",
].join("\n");

const mockVs = createMockVscode(sampleZed);
const ctx = { subscriptions: [] };
const activated = ext.activate(ctx, mockVs);
assert.ok(activated, "activate() must return extension handles under VS Code host");
assert.ok(ctx.subscriptions.length >= 10, "activate() must register disposables");

// Every command declared in package.json MUST be registered on activation.
for (const cmd of pkg.contributes.commands) {
  assert.ok(
    mockVs.registeredCommands.has(cmd.command),
    `Command from package.json not registered in activate(): ${cmd.command}`
  );
}
assert.strictEqual(mockVs.registeredCommands.size, pkg.contributes.commands.length);
assert.ok(mockVs.registeredSerializers.has("zed-sketchbook-notebook"));
assert.strictEqual(mockVs.registeredFormatters.length, 1);

// 3. Test DAG margin layout, cone folding, rank-sensitive drag validation, and watch probes.
const toggledOff = mockVs.registeredCommands.get("zed.dagMargin.toggle")();
assert.strictEqual(toggledOff, false);
const toggledOn = mockVs.registeredCommands.get("zed.dagMargin.toggle")();
assert.strictEqual(toggledOn, true);

const graph = ext.extractLineDependencyGraph(sampleZed);
const layout = ext.computeDagMarginLayout(graph);
assert.strictEqual(layout.ok, true);
assert.ok(layout.maxLanes >= 1);

const cone = ext.selectDependencyCone(graph, 4);
assert.strictEqual(cone.ok, true);
assert.strictEqual(cone.inCone[3], true);
assert.strictEqual(cone.inCone[4], true);
assert.strictEqual(cone.inCone[5], true);
assert.strictEqual(ext.canDragLine(graph, 3, 4).allowed, false);
assert.strictEqual(ext.canDragLine(graph, 5, 3).allowed, false);

const probes = ext.parseWatchProbes(sampleZed);
assert.deepStrictEqual(
  probes.map((p) => ({ line: p.line, expr: p.expr })),
  [{ line: 2, expr: "inc(41)" }]
);
assert.strictEqual(ext.isCommentLineText("//> inc(41)"), false);
assert.strictEqual(ext.formatWatchProbeInlay("inc(41)", "42"), "//> inc(41) => 42");
const promoted = ext.promoteWatchProbeToTest(sampleZed, 2, "42");
assert.strictEqual(promoted.ok, true);
assert.strictEqual(promoted.targetFn, "inc");
assert.ok(promoted.updatedSource.includes("41 -> 42"));

// 4. Test `.znb` serializer, reactive topological notebook execution, early cutoff, and cycles.
const serializer = new ext.ZnbSerializer();
const rawZnb = serializer.serializeNotebook({
  cells: [
    { kind: 2, value: "x = 10;", metadata: { cellId: 0, deps: [], stratum: "Static" } },
    { kind: 2, value: "y = x + 32;", metadata: { cellId: 1, deps: [0], stratum: "WaveReactive" } },
  ],
});
const roundTrip = serializer.deserializeNotebook(rawZnb);
assert.strictEqual(roundTrip.cells.length, 2);
assert.deepStrictEqual(roundTrip.cells[1].metadata.deps, [0]);
assert.throws(() => serializer.deserializeNotebook('{"format":"bad","cells":[]}'));

const cyc = ext.topoSortCells([
  { id: 0, deps: [1] },
  { id: 1, deps: [0] },
]);
assert.strictEqual(cyc.ok, false);
assert.strictEqual(cyc.err, "#cellCycle");

// 5. Test live-doc prose invariance and `{@eval}` sync.
const docA = "Intro prose.\n```zed\nf(x: int) -> int = x + 1;\n```\nValue: {@eval f(41)}\n";
const docB = "Updated prose!\n```zed\nf(x: int) -> int = x + 1;\n```\nValue: {@eval f(41)}\n";
const syncA = ext.syncLiveDocument(docA, () => "42");
const syncB = ext.syncLiveDocument(docB, () => "42");
assert.strictEqual(syncA.zirDigest, syncB.zirDigest);
assert.strictEqual(syncA.syncedEvals, 1);
assert.strictEqual(syncA.staleRemaining, 0);
assert.ok(syncA.updatedText.includes("/* = 42 */"));

// 6. Test LSP notification routing & MCP JSON-line framing.
const lsp = new ext.ZedLspClient("zedc");
let seenMargin = null;
lsp.onNotification("zed/dagMargin", (params) => {
  seenMargin = params;
});
const notif = ext.buildDagMarginNotification("file:///a.zed", 3, layout);
lsp._onData(ext.frameMessage(notif));
assert.ok(seenMargin && seenMargin.uri === "file:///a.zed" && seenMargin.revision === 3);

const mcpLines = ext.parseJsonLines('{"jsonrpc":"2.0","id":1,"result":{"ok":true}}\n{"partial":');
assert.strictEqual(mcpLines.messages.length, 1);
assert.strictEqual(mcpLines.remainder, '{"partial":');

// 7. Test notebook renderer entrypoint (`./out/renderer.js`) for all 3 declared MIME types.
const rend = renderer.activate();
const el1 = { textContent: "" };
rend.renderOutputItem(
  {
    mime: "application/vnd.zed.sketchbook+json",
    json: () => ({ cellId: 1, stratum: "WaveReactive", value: "42", digest: "abcd1234", earlyCutoff: true }),
  },
  el1
);
assert.ok(el1.textContent.includes("Cell #1") && el1.textContent.includes("42"));

const el2 = { textContent: "" };
rend.renderOutputItem(
  {
    mime: "application/vnd.zed.dag-margin+json",
    json: () => ({ numLines: 3, maxLanes: 2, lineStrata: [0, 1, 2], lineDirty: [false, true, false] }),
  },
  el2
);
assert.ok(el2.textContent.startsWith("<svg") && el2.textContent.includes("L3"));

const el3 = { textContent: "" };
rend.renderOutputItem({ mime: "text/plain", text: () => "hello" }, el3);
assert.strictEqual(el3.textContent, "hello");

// 8. Execute async notebook controller + open command + clean deactivate().
(async () => {
  const opened = await mockVs.registeredCommands.get("zed.sketchbook.open")();
  assert.ok(opened && mockVs.openedNotebooks === 1);

  const nbCtrl = new ext.SketchbookNotebookController(mockVs, {
    evaluator: async (code) => ({ status: "ok", output: `eval(${code.trim()})` }),
  });
  const cells = [
    { value: "b = a + 1;", metadata: { cellId: 0, deps: [1], stratum: "WaveReactive" } },
    { value: "a = 41;", metadata: { cellId: 1, deps: [], stratum: "Static" } },
  ];
  const run1 = await nbCtrl.executeCells(cells, { uri: { toString: () => "file:///s.znb" } });
  assert.strictEqual(run1.ok, true);
  assert.deepStrictEqual(
    run1.results.map((r) => r.cellId),
    [1, 0]
  );
  assert.strictEqual(run1.results[0].earlyCutoff, false);

  const run2 = await nbCtrl.executeCells(cells, { uri: { toString: () => "file:///s.znb" } });
  assert.strictEqual(run2.ok, true);
  assert.strictEqual(run2.results[0].earlyCutoff, true);
  assert.strictEqual(run2.results[1].earlyCutoff, true);

  nbCtrl.dispose();
  await ext.deactivate();

  // 9. Verify standard LSP providers (hover, definition, completion, diagnostics).
  const providers = require("../src/lspProviders");
  const regSubs = [];
  const diagMap = new Map();
  let hoverProv = null;
  let defProv = null;
  let compProv = null;
  const mockLspVs = {
    Position: mockVs.Position,
    Range: mockVs.Range,
    DiagnosticSeverity: { Error: 0, Warning: 1, Information: 2, Hint: 3 },
    Uri: { parse: (s) => s },
    languages: {
      createDiagnosticCollection: () => ({ set: (u, ds) => diagMap.set(u, ds), dispose() {} }),
      registerHoverProvider: (_lang, p) => {
        hoverProv = p;
        return { dispose() {} };
      },
      registerDefinitionProvider: (_lang, p) => {
        defProv = p;
        return { dispose() {} };
      },
      registerCompletionItemProvider: (_lang, p) => {
        compProv = p;
        return { dispose() {} };
      },
    },
  };
  const stubClient = {
    hover: async () => ({ contents: { value: "inc: int -> int" } }),
    definition: async () => ({ uri: "file:///a.zed", range: { start: { line: 0, character: 0 }, end: { line: 0, character: 3 } } }),
    completion: async () => ({ items: [{ label: "inc", kind: 3, detail: "int -> int", insertText: "inc($1)", sortText: "00000", documentation: { kind: "markdown", value: "Increment" } }] }),
  };
  const dcoll = providers.registerLspLanguageProviders(mockLspVs, { subscriptions: regSubs }, () => stubClient);
  assert.ok(dcoll && hoverProv && defProv && compProv);
  assert.strictEqual((await hoverProv.provideHover(mockVs.mockEditor.document, new mockVs.Position(0, 1))).contents, "inc: int -> int");
  assert.strictEqual((await defProv.provideDefinition(mockVs.mockEditor.document, new mockVs.Position(0, 1))).length, 1);
  const compItems = await compProv.provideCompletionItems(mockVs.mockEditor.document, new mockVs.Position(0, 1));
  assert.strictEqual(compItems[0].label, "inc");
  assert.strictEqual(compItems[0].insertText, "inc($1)");
  assert.strictEqual(compItems[0].sortText, "00000");
  assert.strictEqual(compItems[0].documentation, "Increment");
  assert.strictEqual(providers.mapCompletionKind({ CompletionItem: class {} }, 3), 2);
  providers.applyPublishedDiagnostics(mockLspVs, dcoll, {
    uri: "file:///a.zed",
    diagnostics: [{ range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } }, message: "E_TEST", severity: 1 }],
  });
  assert.strictEqual(diagMap.get("file:///a.zed").length, 1);

  // 10. Verify Marketplace metadata, modern Zed TextMate tokens, and canonical grammar sync.
  const fs = require("node:fs");
  const path = require("node:path");
  const extRoot = path.resolve(__dirname, "..");
  const pkg = JSON.parse(fs.readFileSync(path.join(extRoot, "package.json"), "utf8"));
  assert.strictEqual(pkg.publisher, "zedpl");
  assert.strictEqual(pkg.name, "zed-language-server");
  assert.strictEqual(pkg.repository.url, "https://github.com/ZedPL/zedc.git");
  assert.strictEqual(pkg.homepage, "https://zedpl.org/");
  assert.strictEqual(pkg.bugs.url, "https://github.com/ZedPL/zedc/issues");
  assert.ok(fs.existsSync(path.join(extRoot, pkg.icon)), "extension icon missing");
  const extGrammarRaw = fs.readFileSync(path.join(extRoot, "syntaxes/zed.tmLanguage.json"), "utf8");
  const repoGrammarPath = path.resolve(extRoot, "../../../editors/textmate/zed.tmLanguage.json");
  if (fs.existsSync(repoGrammarPath)) {
    assert.strictEqual(extGrammarRaw, fs.readFileSync(repoGrammarPath, "utf8"), "TextMate grammar out of sync");
  }
  const grammar = JSON.parse(extGrammarRaw);
  const docRe = new RegExp(grammar.repository["doc-comment"].match);
  assert.ok(docRe.test("/// item doc"), "/// must match doc-comment");
  assert.ok(docRe.test("//! module doc"), "//! must match doc-comment");
  assert.strictEqual(docRe.test("//// not doc"), false, "//// must not match doc-comment");
  const opNames = grammar.repository.operators.patterns.map((p) => p.match);
  assert.ok(opNames.indexOf("<->") !== -1 && opNames.indexOf("<->") < opNames.indexOf("<-"));
  const primRe = new RegExp(grammar.repository.types.patterns[0].match);
  for (const ty of [
    "int", "rat", "bool", "char32", "t1_58",
    "f16", "bf16", "f32", "f64", "f80", "f128", "tf32",
    "f8e4m3", "f8e4m3fn", "f8e4m3fnuz", "f8e5m2", "bf8", "f8e5m2fnuz",
    "f6e2m3", "f6e3m2", "f4e2m1", "f8e8m0", "e8m0",
    "i1", "u1", "i4", "u4", "i7", "u7", "i8", "u8", "i12", "u24", "i64", "u64", "i128", "u128",
  ]) {
    assert.ok(primRe.test(ty), `primitive type must match: ${ty}`);
  }
  for (const bad of ["i0", "u0", "i129", "u129", "f256"]) {
    assert.strictEqual(primRe.test(bad), false, `invalid primitive type must not match: ${bad}`);
  }
  const floatLitPattern = grammar.repository.numbers.patterns.find((p) => p.name === "constant.numeric.float.zed");
  assert.ok(floatLitPattern, "float literal pattern must exist");
  const floatRe = new RegExp(`^${floatLitPattern.match}$`);
  for (const lit of ["1.5f16", "1.5bf16", "1.5f32", "1.5f64", "1.5f80", "1.5f128", "1.5tf32", "1.5f8e4m3fn", "1.5f8e5m2", "1.5bf8", "1.5f4e2m1", "1.5f8e8m0", "1.5e8m0"]) {
    assert.ok(floatRe.test(lit), `float literal must match: ${lit}`);
  }
  const primedRe = new RegExp(grammar.repository.identifiers.patterns[0].match);
  assert.ok(primedRe.test("acc'"));
  // 11. Verify activationEvents, already-open doc sync, rootUri forwarding, ENOENT warning, hover/def text.
  assert.ok(pkg.activationEvents.includes("onLanguage:zed"), "activationEvents must include onLanguage:zed");
  assert.ok(pkg.activationEvents.includes("onNotebook:zed-sketchbook-notebook"));
  const sentFrames = [];
  const fakeChild = new (require("events").EventEmitter)();
  fakeChild.stdin = { write(buf) { sentFrames.push(buf); }, end() {}, on() {} };
  fakeChild.stdout = new (require("events").EventEmitter)();
  fakeChild.kill = () => {};
  const warnings = [];
  const missingVs = createMockVscode(sampleZed);
  missingVs.workspace.workspaceFolders = [{ uri: { toString: () => "file:///ws/proj" } }];
  missingVs.workspace.textDocuments = [missingVs.mockEditor.document];
  missingVs.workspace.getConfiguration = () => ({
    get(k, defVal) { return k === "lsp.path" ? "/nonexistent/zedc-missing-bin" : defVal; },
  });
  missingVs.window.showWarningMessage = (msg) => { warnings.push(msg); };
  const actMissing = ext.activate({ subscriptions: [] }, missingVs);
  const clientMissing = actMissing.getClient();
  assert.strictEqual(clientMissing.rootUri, "file:///ws/proj");
  assert.ok(clientMissing.openDocs.has("file:///demo.zed"), "already-open .zed doc must be synced on activate");
  await new Promise((r) => setTimeout(r, 120));
  assert.strictEqual(warnings.length, 1, "ENOENT must surface one-time warning");
  assert.ok(warnings[0].includes("zedc-missing-bin"));
  await ext.deactivate();

  const wireClient = new ext.ZedLspClient("zedc", { rootUri: "file:///ws/root" });
  wireClient.proc = fakeChild;
  const initP = wireClient.initialize();
  const initMsg = ext.parseFrames(Buffer.concat(sentFrames)).messages[0];
  assert.strictEqual(initMsg.method, "initialize");
  assert.strictEqual(initMsg.params.rootUri, "file:///ws/root");
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: initMsg.id, result: { capabilities: {} } }));
  await initP;
  sentFrames.length = 0;
  const hovP = wireClient.hover("file:///ws/root/a.zed", 0, 1, "f() -> int = 1;");
  await Promise.resolve();
  const msgsAfterHov = ext.parseFrames(Buffer.concat(sentFrames)).messages;
  assert.strictEqual(msgsAfterHov[0].method, "textDocument/didOpen");
  assert.strictEqual(msgsAfterHov[1].method, "textDocument/hover");
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: msgsAfterHov[1].id, result: { contents: { value: "f: () -> int" } } }));
  assert.strictEqual((await hovP).contents.value, "f: () -> int");
  sentFrames.length = 0;
  const defP = wireClient.definition("file:///ws/root/a.zed", 0, 1, "f() -> int = 1;");
  await Promise.resolve();
  const msgsAfterDef = ext.parseFrames(Buffer.concat(sentFrames)).messages;
  assert.strictEqual(msgsAfterDef.length, 1, "already-open doc must not re-send didOpen");
  assert.strictEqual(msgsAfterDef[0].method, "textDocument/definition");
  wireClient._onData(ext.frameMessage({ jsonrpc: "2.0", id: msgsAfterDef[0].id, result: { uri: "file:///ws/root/b.zed", range: { start: { line: 0, character: 0 }, end: { line: 0, character: 1 } } } }));
  assert.strictEqual((await defP).uri, "file:///ws/root/b.zed");

  console.log("VSCODE_EXT_SMOKE_OK");
})().catch((err) => {
  console.error(err);
  process.exit(1);
});
