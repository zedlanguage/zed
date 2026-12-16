"use strict";

const { spawn, execFile } = require("child_process");

const DEFAULT_MAX_WIDTH = 110;

const KNOWN_ZED_NOTIFICATIONS = Object.freeze([
  "zed/dagMargin",
  "zed/watchProbe",
  "zed/liveDocSync",
  "zed/notebookCellResult",
]);

/**
 * Encodes a JSON-RPC 2.0 object into a UTF-8 byte-counted LSP Content-Length frame.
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
        const rawVal = rawLine.slice(colon + 1).trim();
        if (/^\d+$/.test(rawVal)) {
          contentLen = Number.parseInt(rawVal, 10);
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
 * Parses newline-delimited JSON-RPC 2.0 messages (`zedc mcp` and `zedc kernel`).
 * @param {string} text
 * @returns {{ messages: object[], remainder: string }}
 */
function parseJsonLines(text) {
  const messages = [];
  let start = 0;
  while (start < text.length) {
    const nl = text.indexOf("\n", start);
    if (nl === -1) {
      break;
    }
    const line = text.slice(start, nl).trim();
    start = nl + 1;
    if (line.length > 0) {
      messages.push(JSON.parse(line));
    }
  }
  return {
    messages,
    remainder: text.slice(start),
  };
}

/**
 * Zero-dependency stdio JSON-RPC 2.0 LSP client wired to `zedc lsp`.
 */
class ZedLspClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.maxWidth = opts.maxWidth || DEFAULT_MAX_WIDTH;
    this.dotAssign = Boolean(opts.dotAssign);
    this.rootUri = opts.rootUri || null;
    this.workspaceFolders = Array.isArray(opts.workspaceFolders) ? opts.workspaceFolders : null;
    this.onSpawnError = typeof opts.onSpawnError === "function" ? opts.onSpawnError : null;
    this.spawnWarned = false;
    this.openDocs = new Set();
    this.docTexts = new Map();
    this.docVersions = new Map();
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.notificationHandlers = new Map();
    this.rxBuffer = Buffer.alloc(0);
    this.initialized = false;
    this.initPromise = null;
  }

  /**
   * Registers a listener for server-to-client notifications (e.g. `zed/dagMargin`).
   * Returns a disposable `{ dispose() }`.
   * @param {string} method
   * @param {(params: object) => void} handler
   */
  onNotification(method, handler) {
    if (!this.notificationHandlers.has(method)) {
      this.notificationHandlers.set(method, new Set());
    }
    const set = this.notificationHandlers.get(method);
    set.add(handler);
    return {
      dispose: () => {
        set.delete(handler);
      },
    };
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
    if (child.stdin) { child.stdin.on("error", () => {}); }
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc lsp exited")));
    child.on("error", (err) => {
      if (err && err.code === "ENOENT" && !this.spawnWarned && this.onSpawnError) {
        this.spawnWarned = true;
        this.onSpawnError(err, this.binaryPath);
      }
      this._rejectAll(err);
    });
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
      this._dispatchMessage(msg);
    }
  }

  _dispatchMessage(msg) {
    if (Object.prototype.hasOwnProperty.call(msg, "id") && this.pending.has(msg.id)) {
      const entry = this.pending.get(msg.id);
      this.pending.delete(msg.id);
      if (msg.error) {
        entry.reject(new Error(`LSP error ${msg.error.code}: ${msg.error.message}`));
      } else {
        entry.resolve(msg.result);
      }
      return;
    }
    if (typeof msg.method === "string") {
      const handlers = this.notificationHandlers.get(msg.method);
      if (handlers) {
        for (const fn of handlers) {
          fn(msg.params);
        }
      }
    }
  }

  _rejectAll(err) {
    for (const entry of this.pending.values()) { entry.reject(err); }
    this.pending.clear();
    this.proc = null; this.initialized = false; this.initPromise = null;
    this.rxBuffer = Buffer.alloc(0);
    this.openDocs.clear(); this.docTexts.clear(); this.docVersions.clear();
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
      const initParams = { processId: process.pid, rootUri: this.rootUri, capabilities: {} };
      if (this.workspaceFolders && this.workspaceFolders.length > 0) {
        initParams.workspaceFolders = this.workspaceFolders;
      }
      this.initPromise = this.request("initialize", initParams).then(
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
    this.openDocs.add(uri);
    this.docTexts.set(uri, text);
    this.docVersions.set(uri, 1);
    this.notify("textDocument/didOpen", { textDocument: { uri, languageId: "zed", version: 1, text } });
  }

  ensureOpen(uri, text) {
    if (typeof text !== "string") { return; }
    if (!this.openDocs.has(uri)) { this.didOpen(uri, text); }
    else if (this.docTexts.get(uri) !== text) { this.didChange(uri, (this.docVersions.get(uri) || 1) + 1, text); }
  }

  didChange(uri, version, text) {
    this.openDocs.add(uri);
    this.docTexts.set(uri, text);
    this.docVersions.set(uri, version);
    this.notify("textDocument/didChange", { textDocument: { uri, version }, contentChanges: [{ text }] });
  }

  didClose(uri) {
    this.openDocs.delete(uri);
    this.docTexts.delete(uri);
    this.docVersions.delete(uri);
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

  async formatDocument(uri, text) {
    await this.initialize();
    const params = { textDocument: { uri } };
    if (typeof text === "string") {
      params.text = text;
    }
    return this.request("textDocument/formatting", params);
  }

  async hover(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/hover", {
      textDocument: { uri },
      position: { line, character },
    });
  }

  async definition(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/definition", {
      textDocument: { uri },
      position: { line, character },
    });
  }

  async completion(uri, line, character, text) {
    await this.initialize();
    this.ensureOpen(uri, text);
    return this.request("textDocument/completion", {
      textDocument: { uri },
      position: { line, character },
    });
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

/**
 * Zero-dependency newline-delimited JSON-RPC 2.0 client for `zedc mcp`.
 */
class ZedMcpClient {
  constructor(binaryPath, options) {
    const opts = options || {};
    this.binaryPath = binaryPath || "zedc";
    this.root = opts.root || null;
    this.proc = null;
    this.nextId = 1;
    this.pending = new Map();
    this.rxText = "";
    this.initialized = false;
  }

  start() {
    if (this.proc) {
      return;
    }
    const args = ["mcp"];
    if (this.root) {
      args.push("--root", String(this.root));
    }
    const child = spawn(this.binaryPath, args, {
      stdio: ["pipe", "pipe", "ignore"],
    });
    this.proc = child;
    child.stdout.setEncoding("utf8");
    child.stdout.on("data", (chunk) => this._onData(chunk));
    child.on("exit", () => this._rejectAll(new Error("zedc mcp exited")));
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
      if (Object.prototype.hasOwnProperty.call(msg, "id") && this.pending.has(msg.id)) {
        const entry = this.pending.get(msg.id);
        this.pending.delete(msg.id);
        if (msg.error) {
          entry.reject(new Error(`MCP error ${msg.error.code}: ${msg.error.message}`));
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
  }

  request(method, params) {
    this.start();
    const id = this.nextId++;
    const line = JSON.stringify({ jsonrpc: "2.0", id, method, params }) + "\n";
    return new Promise((resolve, reject) => {
      this.pending.set(id, { resolve, reject });
      this.proc.stdin.write(line, "utf8");
    });
  }

  async initialize() {
    if (this.initialized) {
      return null;
    }
    const res = await this.request("initialize", {});
    this.initialized = true;
    return res;
  }

  async listTools() {
    await this.initialize();
    return this.request("tools/list", {});
  }

  async callTool(name, args) {
    await this.initialize();
    return this.request("tools/call", Object.assign({ name }, args || {}));
  }

  close() {
    if (!this.proc) {
      return;
    }
    const child = this.proc;
    this.proc = null;
    this.initialized = false;
    try {
      child.stdin.end();
    } catch (_) {
      child.kill();
    }
  }
}

/**
 * Invokes `zedc --format <filePath>` (optionally with `--check`) as an offline CLI command.
 * @param {string} binaryPath
 * @param {string} filePath
 * @param {{ check?: boolean }} [options]
 * @returns {Promise<{ ok: boolean, stdout: string, stderr: string }>}
 */
function formatFileWithZedc(binaryPath, filePath, options) {
  const opts = options || {};
  const args = ["--format", filePath];
  if (opts.check) {
    args.push("--check");
  }
  return new Promise((resolve) => {
    execFile(binaryPath || "zedc", args, { encoding: "utf8" }, (err, stdout, stderr) => {
      resolve({
        ok: !err,
        stdout: stdout || "",
        stderr: stderr || (err ? err.message : ""),
      });
    });
  });
}

module.exports = {
  DEFAULT_MAX_WIDTH,
  KNOWN_ZED_NOTIFICATIONS,
  ZedLspClient,
  ZedMcpClient,
  formatFileWithZedc,
  frameMessage,
  parseFrames,
  parseJsonLines,
};
