"use strict";

const {
  DEFAULT_MAX_WIDTH,
  KNOWN_ZED_NOTIFICATIONS,
  ZedLspClient,
  ZedMcpClient,
  formatFileWithZedc,
  frameMessage,
  parseFrames,
  parseJsonLines,
} = require("./lspClient");
const {
  DagMarginManager,
  buildDagMarginNotification,
  canDragLine,
  computeDagMarginLayout,
  extractLineDependencyGraph,
  extractWatchProbeExpr,
  formatWatchProbeInlay,
  parseWatchProbes,
  promoteWatchProbeToTest,
  selectDependencyCone,
} = require("./dagMargin");
const {
  NOTEBOOK_TYPE,
  RENDERER_MIME_DAG_MARGIN,
  RENDERER_MIME_SKETCHBOOK,
  SketchbookNotebookController,
  ZedKernelClient,
  ZnbSerializer,
  syncLiveDocument,
  topoSortCells,
} = require("./notebookController");

const {
  applyPublishedDiagnostics,
  registerLspLanguageProviders,
} = require("./lspProviders");

let vscode = null;
try {
  vscode = require("vscode");
} catch (_) {
  vscode = null;
}

const DEBOUNCE_MS = 60;
const CHANGE_REASON_UNDO = 1;
const CHANGE_REASON_REDO = 2;
const ENTER_INSERT_RE = /^\r?\n[ \t]*(?:\/\/[\/!]?[ \t]*)?$/;

const COMMAND_IDS = Object.freeze([
  "zed.sketchbook.open",
  "zed.dagMargin.toggle",
  "zed.dagMargin.foldCone",
  "zed.liveDoc.sync",
  "zed.watchProbe.promoteToTest",
  "zed.commentReflow.reflowParagraph",
]);

/**
 * Returns true if `lineText` is a standalone reflowable Zed line comment
 * (`//`, `///`, or `//!`), excluding `////` section banners, `//>` watch probes,
 * and code lines.
 * @param {string} lineText
 * @returns {boolean}
 */
function isCommentLineText(lineText) {
  if (typeof lineText !== "string") {
    return false;
  }
  const trimmed = lineText.trimStart();
  if (!trimmed.startsWith("//")) {
    return false;
  }
  return !trimmed.startsWith("////") && !trimmed.startsWith("//>");
}

/**
 * Determines whether a document change event should trigger live comment reflow
 * (supporting both typing and Backspace/Delete while suppressing undo/redo,
 * multi-cursor edits, self-applied edits, and non-comment lines).
 * @param {object} ctx
 * @returns {boolean}
 */
function shouldTriggerReflow(ctx) {
  if (!ctx || ctx.enabled === false || ctx.applyingReflow) {
    return false;
  }
  if (ctx.languageId !== "zed") {
    return false;
  }
  if (ctx.reason === CHANGE_REASON_UNDO || ctx.reason === CHANGE_REASON_REDO) {
    return false;
  }
  if (ctx.selectionCount !== 1 || !ctx.isEmptySelection) {
    return false;
  }
  const changes = ctx.contentChanges;
  if (!Array.isArray(changes) || changes.length !== 1) {
    return false;
  }
  const change = changes[0];
  const hasInsert = typeof change.text === "string" && change.text.length > 0;
  const hasDelete = typeof change.rangeLength === "number" && change.rangeLength > 0;
  if (!hasInsert && !hasDelete) {
    return false;
  }
  if (hasInsert && ENTER_INSERT_RE.test(change.text)) {
    return false;
  }
  return isCommentLineText(ctx.cursorLineText);
}

/**
 * Converts an LSP UTF-16 `(line, character)` position to a JS string index.
 * @param {string} text
 * @param {number} line
 * @param {number} character
 * @returns {number}
 */
function lspPosToIndex(text, line, character) {
  let curLine = 0;
  let lineStart = 0;
  while (curLine < line) {
    const nl = text.indexOf("\n", lineStart);
    if (nl === -1) {
      return text.length;
    }
    lineStart = nl + 1;
    curLine += 1;
  }
  const nextNl = text.indexOf("\n", lineStart);
  let lineEnd = nextNl === -1 ? text.length : nextNl;
  if (lineEnd > lineStart && text.charCodeAt(lineEnd - 1) === 13) {
    lineEnd -= 1;
  }
  return Math.min(lineStart + character, lineEnd);
}

/**
 * Applies a single LSP TextEdit `{ range: { start, end }, newText }` to `text`.
 * @param {string} text
 * @param {object} edit
 * @returns {string}
 */
function applyLspEdit(text, edit) {
  const startIdx = lspPosToIndex(text, edit.range.start.line, edit.range.start.character);
  const endIdx = lspPosToIndex(text, edit.range.end.line, edit.range.end.character);
  return text.slice(0, startIdx) + edit.newText + text.slice(endIdx);
}

let activeClient = null;
let activeMcp = null;
let activeDagMargin = null;
let activeNotebook = null;
let activeDiagnostics = null;
const timersByUri = new Map();

function readConfig(vs) {
  if (!vs || !vs.workspace || !vs.workspace.getConfiguration) {
    return { enable: true, maxWidth: DEFAULT_MAX_WIDTH, lspPath: "zedc" };
  }
  const cfg = vs.workspace.getConfiguration("zed");
  return {
    enable: cfg.get("commentReflow.enable", true),
    maxWidth: cfg.get("commentReflow.maxWidth", DEFAULT_MAX_WIDTH),
    lspPath: cfg.get("lsp.path", "zedc"),
  };
}

function resolveWorkspaceFolders(vs) {
  const folders = vs && vs.workspace && vs.workspace.workspaceFolders;
  if (!Array.isArray(folders) || folders.length === 0) { return []; }
  return folders.filter((f) => f && f.uri).map((f, i) => ({
    uri: f.uri.toString(),
    name: f.name || `folder-${i}`,
  }));
}

function getClient(vs) {
  const cfg = readConfig(vs);
  if (!activeClient) {
    const workspaceFolders = resolveWorkspaceFolders(vs);
    const rootUri = workspaceFolders.length > 0 ? workspaceFolders[0].uri : null;
    activeClient = new ZedLspClient(cfg.lspPath, {
      maxWidth: cfg.maxWidth,
      rootUri,
      workspaceFolders,
      onSpawnError: (_err, bin) => {
        if (vs && vs.window && typeof vs.window.showWarningMessage === "function") {
          vs.window.showWarningMessage(
            `Zed LSP server "${bin}" could not be started (not found on PATH). Set "zed.lsp.path" in settings.`
          );
        }
      },
    });
    if (activeDagMargin) {
      activeClient.onNotification("zed/dagMargin", (params) => {
        activeDagMargin.applyServerNotification(params);
      });
      activeClient.onNotification("zed/watchProbe", (params) => {
        activeDagMargin.applyWatchProbeNotification(params);
      });
    }
    activeClient.onNotification("textDocument/publishDiagnostics", (params) => {
      applyPublishedDiagnostics(vs, activeDiagnostics, params);
    });
  }
  return activeClient;
}

function getMcpClient(vs) {
  const cfg = readConfig(vs);
  if (!activeMcp) {
    activeMcp = new ZedMcpClient(cfg.lspPath);
  }
  return activeMcp;
}

async function runReflowForEditor(vs, editor, state) {
  if (!vs || !editor || editor.document.languageId !== "zed") {
    return;
  }
  const doc = editor.document;
  const pos = editor.selection.active;
  const cfg = readConfig(vs);
  const reqVersion = doc.version;
  const client = getClient(vs);
  const result = await client.reflowComment(
    doc.uri.toString(),
    pos.line,
    pos.character,
    cfg.maxWidth,
    doc.getText()
  );
  if (!result || !Array.isArray(result.edits) || result.edits.length === 0) {
    return;
  }
  if (editor.document.version !== reqVersion) {
    return;
  }
  state.applyingReflow = true;
  try {
    const applied = await editor.edit(
      (eb) => {
        for (const edit of result.edits) {
          const range = new vs.Range(
            new vs.Position(edit.range.start.line, edit.range.start.character),
            new vs.Position(edit.range.end.line, edit.range.end.character)
          );
          eb.replace(range, edit.newText);
        }
      },
      { undoStopBefore: false, undoStopAfter: false }
    );
    if (applied && result.cursor) {
      const nextPos = new vs.Position(result.cursor.line, result.cursor.character);
      editor.selection = new vs.Selection(nextPos, nextPos);
    }
  } finally {
    state.applyingReflow = false;
  }
}

async function openSketchbookCommand(vs) {
  if (vs.workspace && typeof vs.workspace.openNotebookDocument === "function") {
    const doc = await vs.workspace.openNotebookDocument(NOTEBOOK_TYPE, {
      cells: [
        {
          kind: 2,
          languageId: "zed",
          value: "main() -> int = 42;\n",
          metadata: { cellId: 0, deps: [], stratum: "WaveReactive" },
        },
      ],
    });
    if (vs.window && typeof vs.window.showNotebookDocument === "function") {
      await vs.window.showNotebookDocument(doc);
    }
    return doc;
  }
  return null;
}

async function promoteWatchProbeCommand(vs, editor, dagMargin) {
  if (!editor || !editor.document) {
    return null;
  }
  const doc = editor.document;
  const lineIdx = editor.selection && editor.selection.active ? editor.selection.active.line : 0;
  const uri = doc.uri.toString();
  const cachedMap = dagMargin.probesByUri.get(uri);
  const cached = cachedMap ? cachedMap.get(lineIdx) : null;
  const observed = cached ? cached.result : "0";
  const promoted = promoteWatchProbeToTest(doc.getText(), lineIdx, observed);
  if (promoted.ok && typeof editor.edit === "function" && vs.Range && vs.Position) {
    const fullEnd = new vs.Position(Math.max(0, doc.lineCount), 0);
    await editor.edit((eb) => {
      eb.replace(new vs.Range(new vs.Position(0, 0), fullEnd), promoted.updatedSource);
    });
  }
  return promoted;
}

function activate(context, vscodeOverride) {
  const vs = vscodeOverride || vscode;
  if (!vs || !context || !Array.isArray(context.subscriptions)) {
    return null;
  }
  const cfg = readConfig(vs);
  const state = { applyingReflow: false };
  activeDagMargin = new DagMarginManager(vs);
  activeNotebook = new SketchbookNotebookController(vs, { binaryPath: cfg.lspPath });
  const serializer = new ZnbSerializer();

  if (vs.workspace && typeof vs.workspace.registerNotebookSerializer === "function") {
    context.subscriptions.push(
      vs.workspace.registerNotebookSerializer(NOTEBOOK_TYPE, serializer)
    );
  }
  context.subscriptions.push(activeDagMargin, activeNotebook);
  activeDiagnostics = registerLspLanguageProviders(vs, context, getClient);

  if (vs.languages && typeof vs.languages.registerDocumentFormattingEditProvider === "function") {
    context.subscriptions.push(
      vs.languages.registerDocumentFormattingEditProvider("zed", {
        async provideDocumentFormattingEdits(doc) {
          const client = getClient(vs);
          const edits = await client.formatDocument(doc.uri.toString(), doc.getText());
          if (!Array.isArray(edits)) {
            return [];
          }
          return edits.map(
            (e) =>
              new vs.TextEdit(
                new vs.Range(
                  new vs.Position(e.range.start.line, e.range.start.character),
                  new vs.Position(e.range.end.line, e.range.end.character)
                ),
                e.newText
              )
          );
        },
      })
    );
  }

  context.subscriptions.push(
    vs.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "zed") {
        const client = getClient(vs);
        client.initialize().catch(() => {});
        client.didOpen(doc.uri.toString(), doc.getText());
        const editor = vs.window.activeTextEditor;
        if (editor && editor.document === doc) {
          activeDagMargin.refreshEditor(editor);
        }
      }
    }),
    vs.workspace.onDidCloseTextDocument((doc) => {
      const uri = doc.uri.toString();
      if (timersByUri.has(uri)) {
        clearTimeout(timersByUri.get(uri));
        timersByUri.delete(uri);
      }
      if (activeDiagnostics && doc.uri && typeof activeDiagnostics.delete === "function") { activeDiagnostics.delete(doc.uri); }
      if (doc.languageId === "zed" && activeClient) { activeClient.didClose(uri); }
    }),
    vs.workspace.onDidChangeTextDocument((event) => {
      const doc = event.document;
      if (doc.languageId !== "zed") {
        return;
      }
      if (activeClient) {
        activeClient.didChange(doc.uri.toString(), doc.version, doc.getText());
      }
      const editor = vs.window.activeTextEditor;
      if (!editor || editor.document !== doc) {
        return;
      }
      activeDagMargin.refreshEditor(editor);
      const liveCfg = readConfig(vs);
      const sel = editor.selection;
      const lineIdx = Math.min(sel.active.line, Math.max(0, doc.lineCount - 1));
      const ctx = {
        enabled: liveCfg.enable,
        applyingReflow: state.applyingReflow,
        languageId: doc.languageId,
        reason: event.reason,
        selectionCount: editor.selections.length,
        isEmptySelection: sel.isEmpty,
        contentChanges: event.contentChanges,
        cursorLineText: doc.lineAt(lineIdx).text,
      };
      if (!shouldTriggerReflow(ctx)) {
        return;
      }
      const uri = doc.uri.toString();
      if (timersByUri.has(uri)) {
        clearTimeout(timersByUri.get(uri));
      }
      timersByUri.set(
        uri,
        setTimeout(() => {
          timersByUri.delete(uri);
          runReflowForEditor(vs, editor, state).catch(() => {});
        }, DEBOUNCE_MS)
      );
    }),
    vs.commands.registerCommand("zed.sketchbook.open", () => openSketchbookCommand(vs)),
    vs.commands.registerCommand("zed.dagMargin.toggle", () =>
      activeDagMargin.toggle(vs.window.activeTextEditor)
    ),
    vs.commands.registerCommand("zed.dagMargin.foldCone", () =>
      activeDagMargin.foldConeForEditor(vs.window.activeTextEditor)
    ),
    vs.commands.registerCommand("zed.liveDoc.sync", () => {
      const editor = vs.window.activeTextEditor;
      if (!editor || !editor.document) {
        return null;
      }
      return syncLiveDocument(editor.document.getText());
    }),
    vs.commands.registerCommand("zed.watchProbe.promoteToTest", () =>
      promoteWatchProbeCommand(vs, vs.window.activeTextEditor, activeDagMargin)
    ),
    vs.commands.registerCommand("zed.commentReflow.reflowParagraph", () => {
      const editor = vs.window.activeTextEditor;
      if (editor) {
        return runReflowForEditor(vs, editor, state);
      }
      return undefined;
    })
  );

  if (vs.workspace && Array.isArray(vs.workspace.textDocuments)) {
    for (const doc of vs.workspace.textDocuments) {
      if (doc && doc.languageId === "zed" && doc.uri && typeof doc.getText === "function") {
        const client = getClient(vs);
        client.initialize().catch(() => {});
        client.didOpen(doc.uri.toString(), doc.getText());
        const editor = vs.window && vs.window.activeTextEditor;
        if (editor && editor.document === doc) {
          activeDagMargin.refreshEditor(editor);
        }
      }
    }
  }

  return {
    dagMargin: activeDagMargin,
    notebook: activeNotebook,
    getClient: () => getClient(vs),
    getMcpClient: () => getMcpClient(vs),
  };
}

function deactivate() {
  for (const timer of timersByUri.values()) {
    clearTimeout(timer);
  }
  timersByUri.clear();
  if (activeDagMargin) {
    activeDagMargin.dispose();
    activeDagMargin = null;
  }
  if (activeNotebook) {
    activeNotebook.dispose();
    activeNotebook = null;
  }
  if (activeMcp) {
    activeMcp.close();
    activeMcp = null;
  }
  if (activeDiagnostics && typeof activeDiagnostics.clear === "function") { activeDiagnostics.clear(); }
  activeDiagnostics = null;
  if (activeClient) {
    const client = activeClient;
    activeClient = null;
    return client.shutdownAndExit();
  }
  return undefined;
}

module.exports = {
  COMMAND_IDS, DEFAULT_MAX_WIDTH, DEBOUNCE_MS, DagMarginManager, KNOWN_ZED_NOTIFICATIONS,
  NOTEBOOK_TYPE, RENDERER_MIME_DAG_MARGIN, RENDERER_MIME_SKETCHBOOK, SketchbookNotebookController,
  ZedKernelClient, ZedLspClient, ZedMcpClient, ZnbSerializer, activate, applyLspEdit,
  buildDagMarginNotification, canDragLine, computeDagMarginLayout, deactivate,
  extractLineDependencyGraph, extractWatchProbeExpr, formatFileWithZedc, formatWatchProbeInlay,
  frameMessage, isCommentLineText, lspPosToIndex, parseFrames, parseJsonLines, parseWatchProbes,
  promoteWatchProbeToTest, selectDependencyCone, shouldTriggerReflow, syncLiveDocument, topoSortCells,
};
