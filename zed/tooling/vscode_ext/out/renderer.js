"use strict";

/**
 * Zero-dependency VS Code Notebook Renderer (`zed-sketchbook-renderer`) matching
 * `package.json` `contributes.notebookRenderer[0].entrypoint = "./out/renderer.js"`.
 *
 * Renders `application/vnd.zed.sketchbook+json`, `application/vnd.zed.dag-margin+json`,
 * and `text/plain` outputs using safe text nodes / structured DOM creation with
 * zero external dependencies and zero external URLs.
 */

const STRATUM_PALETTE = Object.freeze({
  Static: "#64748b",
  InitOnce: "#0ea5e9",
  WaveReactive: "#f59e0b",
});

function escapeXml(text) {
  return String(text)
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

/**
 * Renders an `application/vnd.zed.sketchbook+json` payload to a structured summary
 * object (`{ title, badge, body }`) and optional DOM element.
 * @param {object} payload
 * @returns {{ title: string, badge: string, body: string, color: string }}
 */
function formatSketchbookPayload(payload) {
  const data = payload && typeof payload === "object" ? payload : {};
  const stratum = typeof data.stratum === "string" ? data.stratum : "WaveReactive";
  const color = STRATUM_PALETTE[stratum] || "#94a3b8";
  const cutoffTag = data.earlyCutoff ? " [early-cutoff]" : "";
  const cellLabel = Number.isInteger(data.cellId) ? `Cell #${data.cellId}` : "Sketchbook";
  const title = `${cellLabel} (${stratum})${cutoffTag}`;
  const badge = data.digest ? `digest:${data.digest}` : "live";
  const body =
    typeof data.value !== "undefined" ? String(data.value) : JSON.stringify(data, null, 2);
  return { title, badge, body, color };
}

/**
 * Renders an `application/vnd.zed.dag-margin+json` payload into a self-contained
 * inline SVG string (zero external fonts or URLs).
 * @param {object} payload
 * @returns {string}
 */
function renderDagMarginSvg(payload) {
  const data = payload && typeof payload === "object" ? payload : {};
  const numLines = Number.isInteger(data.num_lines)
    ? data.num_lines
    : Number.isInteger(data.numLines)
      ? data.numLines
      : 0;
  const maxLanes = Math.max(
    1,
    Number.isInteger(data.max_lanes)
      ? data.max_lanes
      : Number.isInteger(data.maxLanes)
        ? data.maxLanes
        : 1
  );
  const rowH = 18;
  const laneW = 14;
  const width = Math.max(64, maxLanes * laneW + 48);
  const height = Math.max(24, numLines * rowH + 12);
  const strata = Array.isArray(data.line_strata)
    ? data.line_strata
    : Array.isArray(data.lineStrata)
      ? data.lineStrata
      : [];
  const dirty = Array.isArray(data.line_dirty)
    ? data.line_dirty
    : Array.isArray(data.lineDirty)
      ? data.lineDirty
      : [];

  const parts = [
    `<svg width="${width}" height="${height}" viewBox="0 0 ${width} ${height}" role="img" aria-label="Zed DAG Margin">`,
  ];
  for (let i = 0; i < numLines; i += 1) {
    const cy = 10 + i * rowH;
    const s = strata[i] || 0;
    const fill = s === 2 ? "#f59e0b" : s === 1 ? "#0ea5e9" : "#64748b";
    const stroke = dirty[i] ? "#ef4444" : "#1e293b";
    parts.push(`<circle cx="14" cy="${cy}" r="4" fill="${fill}" stroke="${stroke}" stroke-width="1.5"/>`);
    parts.push(`<text x="26" y="${cy + 4}" font-size="11" font-family="monospace">${escapeXml(`L${i + 1}`)}</text>`);
  }
  parts.push("</svg>");
  return parts.join("");
}

/**
 * VS Code Notebook Renderer activation entrypoint.
 * @returns {{ renderOutputItem(data: object, element: object): void }}
 */
function activate() {
  return {
    renderOutputItem(data, element) {
      if (!element) {
        return;
      }
      const mime = data && data.mime ? data.mime : "text/plain";
      if (mime === "application/vnd.zed.sketchbook+json") {
        const json = typeof data.json === "function" ? data.json() : data;
        const formatted = formatSketchbookPayload(json);
        if (element.ownerDocument && typeof element.ownerDocument.createElement === "function") {
          const doc = element.ownerDocument;
          element.textContent = "";
          const wrap = doc.createElement("div");
          wrap.className = "zed-sketchbook-output";
          const header = doc.createElement("div");
          header.textContent = `${formatted.title}  [${formatted.badge}]`;
          header.style.color = formatted.color;
          const pre = doc.createElement("pre");
          pre.textContent = formatted.body;
          wrap.appendChild(header);
          wrap.appendChild(pre);
          element.appendChild(wrap);
        } else {
          element.textContent = `${formatted.title}: ${formatted.body}`;
        }
        return;
      }
      if (mime === "application/vnd.zed.dag-margin+json") {
        const json = typeof data.json === "function" ? data.json() : data;
        element.textContent = renderDagMarginSvg(json);
        return;
      }
      const text = typeof data.text === "function" ? data.text() : String(data || "");
      element.textContent = text;
    },
  };
}

module.exports = {
  STRATUM_PALETTE,
  activate,
  formatSketchbookPayload,
  renderDagMarginSvg,
};
