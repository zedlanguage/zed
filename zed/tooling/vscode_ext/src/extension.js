"use strict";

const { spawn } = require("child_process");

let vscode = null;
try {
  vscode = require("vscode");
} catch (_) {
  vscode = null;
}

const DEFAULT_MAX_WIDTH = 110;
const DEBOUNCE_MS = 60;
const CHANGE_REASON_UNDO = 1;
const CHANGE_REASON_REDO = 2;
const ENTER_INSERT_RE = /^\r?\n[ \t]*(?:\/\/[\/!]?[ \t]*)?$/;

/**
 * Encodes a JSON-RPC object into a UTF-8 byte-counted LSP Content-Length frame.
 * @param {object} obj
 * @returns {Buffer}
 */
function frameMessage(obj) {
  const body = JSON.stringify(obj);
  const byteLen = Buffer.byteLength(body, "utf8");
  return Buffer.from(`Content-Length: ${byteLen}\r\n\r\n${body}`, "utf8");
}

/**
 * Parses zero or more complete LSP Content-Length frames from a raw Buffer.
 * Returns parsed JSON objects and any incomplete trailing bytes.
 * @param {Buffer} buffer
 * @returns {{ messages: object[], remainder: Buffer }}
 */
function parseFrames(buffer) {
  const messages = [];
  let offset = 0;

  while (offset < buffer.length) {
    let sepIdx = buffer.indexOf("\r\n\r\n", offset);
    let sepLen = 4;
    if (sepIdx === -1) {
      sepIdx = buffer.indexOf("\n\n", offset);
      sepLen = 2;
    }
    if (sepIdx === -1) {
      break;
    }

    const headerStr = buffer.subarray(offset, sepIdx).toString("ascii");
    let contentLen = -1;
    for (const rawLine of headerStr.split(/\r?\n/)) {
      const colon = rawLine.indexOf(":");
      if (colon === -1) {
        continue;
      }
      const name = rawLine.slice(0, colon).trim().toLowerCase();
      if (name === "content-length") {
        const parsed = Number.parseInt(rawLine.slice(colon + 1).trim(), 10);
        if (Number.isInteger(parsed) && parsed >= 0) {
          contentLen = parsed;
        }
      }
    }
    if (contentLen < 0) {
      throw new Error("Invalid or missing Content-Length header");
    }

    const bodyStart = sepIdx + sepLen;
    const bodyEnd = bodyStart + contentLen;
    if (bodyEnd > buffer.length) {
      break;
    }
    const bodyText = buffer.subarray(bodyStart, bodyEnd).toString("utf8");
    messages.push(JSON.parse(bodyText));
    offset = bodyEnd;
  }

  return {
    messages,
    remainder: offset === 0 ? buffer : Buffer.from(buffer.subarray(offset)),
  };
}

/**
 * Returns true if `lineText` is a standalone reflowable Zed line comment
 * (`//`, `///`, or `//!`), excluding `////` section banners and code lines.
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
  return !trimmed.startsWith("////");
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

/**
 * Minimal zero-dependency stdio JSON-RPC 2.0 LSP client for `zedc lsp`.
 */
class ZedLspClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.maxWidth = opts.maxWidth || DEFAULT_MAX_WIDTH;
    this.dotAssign = Boolean(opts.dotAssign);
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.rxBuffer = Buffer.alloc(0);
    this.initialized = false;
    this.initPromise = null;
  }

  start() {
    if (this.proc) {
      return;
    }
    const args = ["lsp", "--max-width", String(this.maxWidth)];
    if (this.dotAssign) {
      args.push("--dot-assign");
    }
    const child = spawn(this.binaryPath, args, {
      stdio: ["pipe", "pipe", "ignore"],
    });
    this.proc = child;
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc lsp exited")));
    child.on("error", (err) => this._rejectAll(err));
  }

  _onData(chunk) {
    this.rxBuffer = Buffer.concat([this.rxBuffer, chunk]);
    let parsed;
    try {
      parsed = parseFrames(this.rxBuffer);
    } catch (err) {
      this._rejectAll(err);
      return;
    }
    this.rxBuffer = parsed.remainder;
    for (const msg of parsed.messages) {
      if (Object.prototype.hasOwnProperty.call(msg, "id") && this.pending.has(msg.id)) {
        const entry = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) {
          entry.reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`));
        } else {
          entry.resolve(msg.result);
        }
      }
    }
  }

  _rejectAll(err) {
    for (const entry of this.pending.values()) {
      entry.reject(err);
    }
    this.pending.clear();
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
  }

  request(method, params) {
    this.start();
    const id = this.nextId++;
    const payload = { jsonrpc: "2.0", id, method, params };
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc.stdin.write(frameMessage(payload));
    });
  }

  notify(method, params) {
    this.start();
    const payload = { jsonrpc: "2.0", method, params };
    this.proc.stdin.write(frameMessage(payload));
  }

  initialize() {
    if (this.initialized) {
      return Promise.resolve(null);
    }
    if (!this.initPromise) {
      this.initPromise = this.request("initialize", {
        processId: process.pid,
        rootUri: null,
        capabilities: {},
      }).then(
        (res) => {
          this.notify("initialized", {});
          this.initialized = true;
          return res;
        },
        (err) => {
          this.initPromise = null;
          throw err;
        }
      );
    }
    return this.initPromise;
  }

  didOpen(uri, text) {
    this.notify("textDocument/didOpen", {
      textDocument: { uri, languageId: "zed", version: 1, text },
    });
  }

  didChange(uri, version, text) {
    this.notify("textDocument/didChange", {
      textDocument: { uri, version },
      contentChanges: [{ text }],
    });
  }

  didClose(uri) {
    this.notify("textDocument/didClose", { textDocument: { uri } });
  }

  async reflowComment(uri, line, character, maxWidth, text) {
    await this.initialize();
    const params = {
      textDocument: { uri },
      position: { line, character },
      maxWidth: maxWidth || this.maxWidth,
    };
    if (typeof text === "string") {
      params.text = text;
    }
    return this.request("zed/reflowComment", params);
  }

  async shutdownAndExit() {
    if (!this.proc) {
      return;
    }
    const child = this.proc;
    const exited = new Promise((resolve) => child.once("exit", resolve));
    try {
      await this.request("shutdown", null);
      this.notify("exit", null);
      child.stdin.end();
      await exited;
    } catch (_) {
      child.kill();
    }
    this.proc = null;
    this.initialized = false;
    this.initPromise = null;
  }
}

let activeClient = null;
const timersByUri = new Map();

function readConfig() {
  if (!vscode) {
    return { enable: true, maxWidth: DEFAULT_MAX_WIDTH, lspPath: "zedc" };
  }
  const cfg = vscode.workspace.getConfiguration("zed");
  return {
    enable: cfg.get("commentReflow.enable", true),
    maxWidth: cfg.get("commentReflow.maxWidth", DEFAULT_MAX_WIDTH),
    lspPath: cfg.get("lsp.path", "zedc"),
  };
}

function getClient() {
  const cfg = readConfig();
  if (!activeClient) {
    activeClient = new ZedLspClient(cfg.lspPath, { maxWidth: cfg.maxWidth });
  }
  return activeClient;
}

async function runReflowForEditor(editor, state) {
  if (!vscode || !editor || editor.document.languageId !== "zed") {
    return;
  }
  const doc = editor.document;
  const pos = editor.selection.active;
  const cfg = readConfig();
  const reqVersion = doc.version;
  const client = getClient();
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
          const range = new vscode.Range(
            new vscode.Position(edit.range.start.line, edit.range.start.character),
            new vscode.Position(edit.range.end.line, edit.range.end.character)
          );
          eb.replace(range, edit.newText);
        }
      },
      { undoStopBefore: false, undoStopAfter: false }
    );
    if (applied && result.cursor) {
      const nextPos = new vscode.Position(result.cursor.line, result.cursor.character);
      editor.selection = new vscode.Selection(nextPos, nextPos);
    }
  } finally {
    state.applyingReflow = false;
  }
}

function activate(context) {
  if (!vscode) {
    return;
  }
  const state = { applyingReflow: false };

  context.subscriptions.push(
    vscode.workspace.onDidOpenTextDocument((doc) => {
      if (doc.languageId === "zed") {
        getClient().didOpen(doc.uri.toString(), doc.getText());
      }
    }),
    vscode.workspace.onDidCloseTextDocument((doc) => {
      const uri = doc.uri.toString();
      if (timersByUri.has(uri)) {
        clearTimeout(timersByUri.get(uri));
        timersByUri.delete(uri);
      }
      if (doc.languageId === "zed" && activeClient) {
        activeClient.didClose(uri);
      }
    }),
    vscode.workspace.onDidChangeTextDocument((event) => {
      const doc = event.document;
      if (doc.languageId !== "zed") {
        return;
      }
      if (activeClient) {
        activeClient.didChange(doc.uri.toString(), doc.version, doc.getText());
      }
      const editor = vscode.window.activeTextEditor;
      if (!editor || editor.document !== doc) {
        return;
      }
      const cfg = readConfig();
      const sel = editor.selection;
      const lineIdx = Math.min(sel.active.line, Math.max(0, doc.lineCount - 1));
      const ctx = {
        enabled: cfg.enable,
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
          runReflowForEditor(editor, state).catch(() => {});
        }, DEBOUNCE_MS)
      );
    }),
    vscode.commands.registerCommand("zed.commentReflow.reflowParagraph", () => {
      const editor = vscode.window.activeTextEditor;
      if (editor) {
        return runReflowForEditor(editor, state);
      }
      return undefined;
    })
  );
}

function deactivate() {
  for (const timer of timersByUri.values()) {
    clearTimeout(timer);
  }
  timersByUri.clear();
  if (activeClient) {
    return activeClient.shutdownAndExit();
  }
  return undefined;
}

module.exports = {
  DEFAULT_MAX_WIDTH,
  DEBOUNCE_MS,
  ZedLspClient,
  activate,
  applyLspEdit,
  deactivate,
  frameMessage,
  isCommentLineText,
  lspPosToIndex,
  parseFrames,
  shouldTriggerReflow,
};
