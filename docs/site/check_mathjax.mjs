#!/usr/bin/env node
// Validates all inline ($...$, \(...\)), display ($$...$$, \[...\]), and ```math
// expressions across every Markdown document in the repository using the real
// MathJax TeX parser (`base`, `ams`, `newcommand` — matching GitHub's package set,
// with `noerrors` and `noundefined` disabled so every syntax error and unknown
// macro fails hard) plus GitHub/GFM Markdown-prepass safety checks.
//
// Usage:
//   MATHJAX_FULL_DIR=/path/to/mathjax-full node docs/site/check_mathjax.mjs [rootDir]
//   (also resolves `mathjax-full` automatically via Node module search / NODE_PATH)

import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);

// CommonMark §2.4: backslash before any ASCII punctuation character is stripped
// by Markdown parsers (including GitHub cmark-gfm) in inline contexts.
const CMARK_UNESCAPE_RE = /\\([!"#$%&'()*+,\-./:;<=>?@[\\\]^_`{|}~])/g;

function cmarkUnescape(tex) {
  return tex.replace(CMARK_UNESCAPE_RE, "$1");
}

function loadMathJax() {
  const candidates = [];
  if (process.env.MATHJAX_FULL_DIR) {
    candidates.push(process.env.MATHJAX_FULL_DIR);
  }
  candidates.push("mathjax-full");

  let base = null;
  let lastErr = null;
  for (const cand of candidates) {
    try {
      const resolved = require.resolve(path.join(cand, "js/mathjax.js"));
      base = path.dirname(path.dirname(resolved));
      break;
    } catch (err) {
      lastErr = err;
    }
  }
  if (!base) {
    console.error(
      "ERROR: Could not locate `mathjax-full`. Install it or set MATHJAX_FULL_DIR / NODE_PATH.\n" +
        String(lastErr)
    );
    process.exit(2);
  }

  const { mathjax } = require(path.join(base, "js/mathjax.js"));
  const { TeX } = require(path.join(base, "js/input/tex.js"));
  const { SVG } = require(path.join(base, "js/output/svg.js"));
  const { liteAdaptor } = require(path.join(base, "js/adaptors/liteAdaptor.js"));
  const { RegisterHTMLHandler } = require(path.join(base, "js/handlers/html.js"));
  require(path.join(base, "js/input/tex/base/BaseConfiguration.js"));
  require(path.join(base, "js/input/tex/ams/AmsConfiguration.js"));
  require(path.join(base, "js/input/tex/newcommand/NewcommandConfiguration.js"));

  const adaptor = liteAdaptor();
  RegisterHTMLHandler(adaptor);

  let lastTexError = null;
  // Strictly use GitHub-supported packages (`base`, `ams`, `newcommand`) with
  // `noerrors` and `noundefined` omitted so every error and unknown macro throws.
  const tex = new TeX({
    packages: ["base", "ams", "newcommand"],
    formatError(_jax, err) {
      lastTexError = err;
      throw err;
    },
  });
  const svg = new SVG({ fontCache: "none" });
  const html = mathjax.document("", { InputJax: tex, OutputJax: svg });

  function render(expr, display) {
    lastTexError = null;
    try {
      const node = html.convert(expr, { display });
      const out = adaptor.outerHTML(node);
      if (out.includes("data-mjx-error") || out.includes("mjx-merror")) {
        const m = out.match(/title="([^"]+)"/);
        return { error: m ? `MathJax merror: ${m[1]}` : "MathJax emitted merror node", svg: null };
      }
      if (lastTexError) {
        return { error: String(lastTexError.message || lastTexError), svg: null };
      }
      return { error: null, svg: out };
    } catch (err) {
      return { error: String(err && err.message ? err.message : err), svg: null };
    }
  }

  return { render };
}

const SKIP_DIRS = new Set([".git", "build", "target", "node_modules", ".cargo"]);

function collectMarkdownFiles(rootDir) {
  const out = [];
  const stack = [rootDir];
  while (stack.length > 0) {
    const dir = stack.pop();
    const entries = fs.readdirSync(dir, { withFileTypes: true });
    entries.sort((a, b) => a.name.localeCompare(b.name));
    for (const ent of entries) {
      if (ent.isDirectory()) {
        if (!SKIP_DIRS.has(ent.name)) {
          stack.push(path.join(dir, ent.name));
        }
      } else if (ent.isFile() && ent.name.endsWith(".md")) {
        out.push(path.join(dir, ent.name));
      }
    }
  }
  out.sort();
  return out;
}

// Masks fenced code blocks and inline code spans with spaces while preserving
// exact line numbers/offsets, and also extracts any ```math fenced blocks.
function maskCodeRegions(src) {
  const lines = src.split("\n");
  const masked = [];
  const mathFences = [];
  let inFence = false;
  let fenceChar = "";
  let fenceLen = 0;
  let fenceLang = "";
  let fenceStartLine = 0;
  let fenceBuf = [];

  for (let li = 0; li < lines.length; li++) {
    const line = lines[li];
    const fenceMatch = line.match(/^\s{0,3}(`{3,}|~{3,})(.*)$/);
    if (!inFence) {
      if (fenceMatch) {
        const marker = fenceMatch[1];
        const rest = fenceMatch[2];
        if (marker[0] !== "`" || !rest.includes("`")) {
          inFence = true;
          fenceChar = marker[0];
          fenceLen = marker.length;
          fenceLang = rest.trim().toLowerCase();
          fenceStartLine = li + 1;
          fenceBuf = [];
          masked.push(" ".repeat(line.length));
          continue;
        }
      }
      masked.push(maskInlineCodeOnLine(line));
    } else {
      const closeRe = new RegExp(`^\\s{0,3}${fenceChar}{${fenceLen},}\\s*$`);
      if (closeRe.test(line)) {
        if (fenceLang === "math") {
          mathFences.push({
            line: fenceStartLine,
            col: 1,
            display: true,
            delim: "```math",
            singleLine: false,
            tex: fenceBuf.join("\n"),
            inTable: false,
          });
        }
        inFence = false;
      } else if (fenceLang === "math") {
        fenceBuf.push(line);
      }
      masked.push(" ".repeat(line.length));
    }
  }
  return { masked: masked.join("\n"), mathFences };
}

function maskInlineCodeOnLine(line) {
  let out = "";
  let i = 0;
  while (i < line.length) {
    if (line[i] === "\\") {
      out += line.slice(i, i + 2);
      i += 2;
      continue;
    }
    if (line[i] === "`") {
      let ticks = 0;
      while (i + ticks < line.length && line[i + ticks] === "`") ticks++;
      let j = i + ticks;
      let found = -1;
      while (j < line.length) {
        if (line[j] === "`") {
          let closeTicks = 0;
          while (j + closeTicks < line.length && line[j + closeTicks] === "`") closeTicks++;
          if (closeTicks === ticks) {
            found = j + closeTicks;
            break;
          }
          j += closeTicks;
        } else {
          j++;
        }
      }
      if (found !== -1) {
        out += " ".repeat(found - i);
        i = found;
      } else {
        out += line.slice(i, i + ticks);
        i += ticks;
      }
    } else {
      out += line[i];
      i++;
    }
  }
  return out;
}

function buildLineIndex(src) {
  const starts = [0];
  for (let i = 0; i < src.length; i++) {
    if (src[i] === "\n") starts.push(i + 1);
  }
  return starts;
}

function offsetToLineCol(starts, offset) {
  let lo = 0;
  let hi = starts.length - 1;
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (starts[mid] <= offset) lo = mid;
    else hi = mid - 1;
  }
  return { line: lo + 1, col: offset - starts[lo] + 1 };
}

function isEscaped(src, idx) {
  let bs = 0;
  for (let k = idx - 1; k >= 0 && src[k] === "\\"; k--) bs++;
  return (bs & 1) === 1;
}

function isTableLine(rawLine) {
  const trimmed = rawLine.trim();
  return trimmed.startsWith("|") && trimmed.endsWith("|");
}

const STRAY_TEX_RE =
  /\\(frac|sum|prod|int|sqrt|alpha|beta|gamma|delta|epsilon|theta|lambda|mu|sigma|tau|omega|Omega|Theta|Delta|Sigma|Pi|cdot|times|le|leq|ge|geq|neq|ne|approx|equiv|in|notin|subset|subseteq|cup|cap|setminus|emptyset|varnothing|forall|exists|to|rightarrow|mapsto|implies|iff|land|lor|neg|lnot|mid|vert|Vert|left|right|text|mathrm|mathcal|mathbb|operatorname|begin|end|vdash|models|ldots|dots|cdots|langle|rangle|lbrace|rbrace)\b/;

function extractMathSpans(rawSrc, maskedSrc, mathFences) {
  const rawLines = rawSrc.split("\n");
  const lineStarts = buildLineIndex(maskedSrc);
  const items = [...mathFences];
  const syntaxErrors = [];
  const mathRanges = [];

  let i = 0;
  const n = maskedSrc.length;
  while (i < n) {
    if (maskedSrc[i] === "$" && !isEscaped(maskedSrc, i)) {
      // Display math: $$ ... $$
      if (maskedSrc[i + 1] === "$") {
        const start = i;
        let j = i + 2;
        let close = -1;
        while (j < n - 1) {
          if (maskedSrc[j] === "$" && maskedSrc[j + 1] === "$" && !isEscaped(maskedSrc, j)) {
            close = j;
            break;
          }
          j++;
        }
        const pos = offsetToLineCol(lineStarts, start);
        if (close === -1) {
          syntaxErrors.push({
            ...pos,
            kind: "unclosed-display",
            msg: "Unclosed `$$` display math delimiter",
            snippet: rawSrc.slice(start, Math.min(n, start + 60)).replace(/\n/g, "\\n"),
          });
          break;
        }
        const endPos = offsetToLineCol(lineStarts, close);
        const displayTex = maskedSrc.slice(start + 2, close);
        const singleLine = pos.line === endPos.line;
        const nonAsciiDisp = displayTex.match(/[^\x20-\x7E\n\r\t]/);
        if (nonAsciiDisp) {
          syntaxErrors.push({
            ...pos,
            kind: "unicode-in-display-math",
            msg: `Non-ASCII character U+${nonAsciiDisp[0].codePointAt(0).toString(16).toUpperCase().padStart(4, "0")} (${nonAsciiDisp[0]}) inside display math — replace with a TeX macro`,
            snippet: displayTex.trim().slice(0, 70).replace(/\n/g, " "),
          });
        }
        items.push({
          ...pos,
          display: true,
          delim: "$$",
          singleLine,
          tex: displayTex,
          inTable: isTableLine(rawLines[pos.line - 1] || ""),
        });
        mathRanges.push([start, close + 2]);
        i = close + 2;
        continue;
      }

      // Inline math: $ ... $
      const start = i;
      const pos = offsetToLineCol(lineStarts, start);
      const nextCh = maskedSrc[start + 1] || "";
      const lineEndIdx = maskedSrc.indexOf("\n", start);
      const eol = lineEndIdx === -1 ? n : lineEndIdx;

      let paraEnd = n;
      for (let p = start + 1; p < n - 1; p++) {
        if (maskedSrc[p] === "\n" && maskedSrc[p + 1] === "\n") {
          paraEnd = p;
          break;
        }
      }

      let close = -1;
      for (let j = start + 1; j < paraEnd; j++) {
        if (maskedSrc[j] === "$" && !isEscaped(maskedSrc, j)) {
          if (maskedSrc[j + 1] === "$") break;
          close = j;
          break;
        }
      }

      if (close === -1) {
        const after = maskedSrc.slice(start + 1, Math.min(eol, start + 20));
        if (
          /^\d[\d,.]*\b/.test(after) ||
          /^[A-Z_][A-Z0-9_]*\b/.test(after) ||
          nextCh === " " ||
          nextCh === "\n" ||
          nextCh === ""
        ) {
          i = start + 1;
          continue;
        }
        syntaxErrors.push({
          ...pos,
          kind: "unclosed-inline",
          msg: "Unclosed `$` inline math delimiter",
          snippet: rawSrc.slice(start, Math.min(eol, start + 60)),
        });
        i = start + 1;
        continue;
      }

      const content = maskedSrc.slice(start + 1, close);
      const endPos = offsetToLineCol(lineStarts, close);
      const inTable = isTableLine(rawLines[pos.line - 1] || "");

      const looksLikeCurrencyPair =
        /^\d[\d,.]*\s+.*[a-zA-Z]{3,}\s+$/.test(content) && !content.includes("\\");
      if (looksLikeCurrencyPair) {
        syntaxErrors.push({
          ...pos,
          kind: "currency-collision",
          msg: "Two unescaped `$` currency signs on the same paragraph will be misparsed by GitHub MathJax as inline math (escape as `\\$`)",
          snippet: `$${content.slice(0, 60)}$`,
        });
        mathRanges.push([start, close + 1]);
        i = close + 1;
        continue;
      }

      if (content.length > 0 && (/^\s/.test(content) || /\s$/.test(content))) {
        syntaxErrors.push({
          ...pos,
          kind: "gfm-space-delim",
          msg: "Space adjacent to `$` delimiter breaks GitHub inline MathJax",
          snippet: `$${content.slice(0, 60)}$`,
        });
      }
      if (inTable && /(^|[^\\])\|/.test(content)) {
        syntaxErrors.push({
          ...pos,
          kind: "table-unescaped-pipe",
          msg: "Unescaped `|` inside inline math in a Markdown table splits the table cell (use `\\mid` or `\\vert`)",
          snippet: `$${content.slice(0, 60)}$`,
        });
      }
      if (inTable && /(^|[^\\])\\\|/.test(content)) {
        syntaxErrors.push({
          ...pos,
          kind: "table-escaped-pipe-norm",
          msg: "Inside a Markdown table, `\\|` is consumed by GFM as `|` before MathJax sees it (use `\\Vert`)",
          snippet: `$${content.slice(0, 60)}$`,
        });
      }
      if (inTable && pos.line !== endPos.line) {
        syntaxErrors.push({
          ...pos,
          kind: "table-multiline-math",
          msg: "Inline `$...$` spans across a table row newline",
          snippet: `$${content.slice(0, 60).replace(/\n/g, "\\n")}$`,
        });
      }
      if (/<[A-Za-z!]/.test(content)) {
        syntaxErrors.push({
          ...pos,
          kind: "html-tag-collision",
          msg: "`<letter` without space after `<` inside inline math can be parsed as an HTML tag (write `< x` or `\\lt`)",
          snippet: `$${content.slice(0, 60)}$`,
        });
      }
      if (close + 1 < n && /\d/.test(maskedSrc[close + 1])) {
        syntaxErrors.push({
          ...endPos,
          kind: "gfm-closing-digit",
          msg: "Closing `$` immediately followed by a digit breaks GFM inline MathJax",
          snippet: `$${content.slice(0, 60)}$${maskedSrc[close + 1]}`,
        });
      }
      if (content.includes("\n") && /\n\s*>/.test(content)) {
        syntaxErrors.push({
          ...pos,
          kind: "blockquote-multiline-math",
          msg: "Inline `$...$` spans across a blockquote `>` prefix",
          snippet: `$${content.slice(0, 60).replace(/\n/g, "\\n")}$`,
        });
      }
      const nonAscii = content.match(/[^\x20-\x7E\n\r\t]/);
      if (nonAscii) {
        syntaxErrors.push({
          ...pos,
          kind: "unicode-in-math",
          msg: `Non-ASCII character U+${nonAscii[0].codePointAt(0).toString(16).toUpperCase().padStart(4, "0")} (${nonAscii[0]}) inside math — replace with a TeX macro`,
          snippet: `$${content.slice(0, 70).replace(/\n/g, " ")}$`,
        });
      }

      items.push({
        ...pos,
        display: false,
        delim: "$",
        singleLine: pos.line === endPos.line,
        tex: content,
        inTable,
      });
      mathRanges.push([start, close + 1]);
      i = close + 1;
      continue;
    }

    if (
      maskedSrc[i] === "\\" &&
      (maskedSrc[i + 1] === "(" || maskedSrc[i + 1] === "[") &&
      !isEscaped(maskedSrc, i)
    ) {
      const display = maskedSrc[i + 1] === "[";
      const closeTok = display ? "\\]" : "\\)";
      const start = i;
      const close = maskedSrc.indexOf(closeTok, start + 2);
      const pos = offsetToLineCol(lineStarts, start);
      if (close !== -1) {
        items.push({
          ...pos,
          display,
          delim: display ? "\\[" : "\\(",
          singleLine: pos.line === offsetToLineCol(lineStarts, close).line,
          tex: maskedSrc.slice(start + 2, close),
          inTable: isTableLine(rawLines[pos.line - 1] || ""),
        });
        mathRanges.push([start, close + 2]);
        i = close + 2;
        continue;
      }
    }

    i++;
  }

  // Check for stray TeX macros left in plain Markdown prose outside all math & code spans.
  let prose = "";
  let cursor = 0;
  for (const [s, e] of mathRanges) {
    prose += maskedSrc.slice(cursor, s) + " ".repeat(e - s);
    cursor = e;
  }
  prose += maskedSrc.slice(cursor);
  const proseLines = prose.split("\n");
  for (let li = 0; li < proseLines.length; li++) {
    const m = proseLines[li].match(STRAY_TEX_RE);
    if (m) {
      syntaxErrors.push({
        line: li + 1,
        col: m.index + 1,
        kind: "stray-tex-outside-math",
        msg: `TeX macro \`${m[0]}\` appears in plain prose outside \`$...$\` / \`$$...$$\``,
        snippet: rawLines[li].trim().slice(0, 90),
      });
    }
  }

  return { items, syntaxErrors };
}

function main() {
  const rootDir = path.resolve(process.argv[2] || ".");
  const mj = loadMathJax();
  const files = collectMarkdownFiles(rootDir);

  let totalExpressions = 0;
  let totalErrors = 0;
  const failures = [];

  for (const file of files) {
    const rel = path.relative(rootDir, file);
    const raw = fs.readFileSync(file, "utf8");
    const { masked, mathFences } = maskCodeRegions(raw);
    const { items, syntaxErrors } = extractMathSpans(raw, masked, mathFences);

    for (const se of syntaxErrors) {
      totalErrors++;
      failures.push({
        file: rel,
        line: se.line,
        col: se.col,
        kind: se.kind,
        msg: se.msg,
        snippet: se.snippet,
      });
    }

    for (const item of items) {
      totalExpressions++;
      const rawRes = mj.render(item.tex, item.display);
      if (rawRes.error) {
        totalErrors++;
        failures.push({
          file: rel,
          line: item.line,
          col: item.col,
          kind: item.display ? "mathjax-display" : "mathjax-inline",
          msg: rawRes.error,
          snippet: item.tex.trim().replace(/\n/g, " ").slice(0, 90),
        });
        continue;
      }

      // For inline `$...$` AND single-line `$$...$$`, CommonMark/GitHub cmark-gfm
      // strips backslashes before ASCII punctuation (`\{`, `\}`, `\_`, `\&`, `\|`, `\#`, `\\`).
      // Check that the expression is invariant under GFM unescaping (no parse crash and no
      // silently swallowed braces/row-breaks/pipes/underscores).
      if (!item.display || item.singleLine) {
        const riskyEsc = item.tex.match(/(^|[^\\])(\\\\|\\[{}_&|#%$])/);
        if (riskyEsc) {
          const unesc = cmarkUnescape(item.tex);
          const gfmRes = mj.render(unesc, item.display);
          totalErrors++;
          const detail = gfmRes.error
            ? `fails MathJax after GFM backslash-unescaping (${gfmRes.error})`
            : `GFM strips \`${riskyEsc[2]}\` in ${item.display ? "single-line `$$...$$` (use multi-line `$$\\n...\\n$$`)" : "inline `$...$` (use `\\lbrace`/`\\rbrace`, `\\Vert`, `\\textunderscore`, or multi-line `$$`)"}`;
          failures.push({
            file: rel,
            line: item.line,
            col: item.col,
            kind: item.display ? "gfm-single-line-display" : "gfm-inline-escape",
            msg: detail,
            snippet: item.tex.trim().replace(/\n/g, " ").slice(0, 90),
          });
        }
      }
    }
  }

  console.log(
    `Checked ${files.length} markdown files, ${totalExpressions} math expressions -> ${totalErrors} error(s).`
  );
  for (const f of failures) {
    console.log(`${f.file}:${f.line}:${f.col} [${f.kind}] ${f.msg}`);
    console.log(`    ${f.snippet}`);
  }
  process.exit(totalErrors > 0 ? 1 : 0);
}

main();
