#!/usr/bin/env node
// Validates all inline ($...$, $`...`$, \(...\)), display ($$...$$, \[...\]), and ```math
// expressions plus GFM Markdown table column/pipe invariants across every Markdown document
// in the repository using the real MathJax TeX parser (`base`, `ams`, `newcommand`).
//
// Usage: MATHJAX_FULL_DIR=/path/to/mathjax-full node docs/site/check_mathjax.mjs [rootDir]

import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";

const require = createRequire(import.meta.url);
const CMARK_UNESCAPE_RE = /\\([!"#$%&'()*+,\-./:;<=>?@[\\\]^_`{|}~])/g;
const cmarkUnescape = (tex) => tex.replace(CMARK_UNESCAPE_RE, "$1");
const SKIP_DIRS = new Set([".git", "build", "target", "node_modules", ".cargo"]);
const STRAY_TEX_RE =
  /\\(frac|sum|prod|int|sqrt|alpha|beta|gamma|delta|epsilon|theta|lambda|mu|sigma|tau|omega|Omega|Theta|Delta|Sigma|Pi|cdot|times|le|leq|ge|geq|neq|ne|approx|equiv|in|notin|subset|subseteq|cup|cap|setminus|emptyset|varnothing|forall|exists|to|rightarrow|mapsto|implies|iff|land|lor|neg|lnot|mid|vert|Vert|left|right|text|mathrm|mathcal|mathbb|operatorname|begin|end|vdash|models|ldots|dots|cdots|langle|rangle|lbrace|rbrace)\b/;

function loadMathJax() {
  const cands = process.env.MATHJAX_FULL_DIR ? [process.env.MATHJAX_FULL_DIR, "mathjax-full"] : ["mathjax-full"];
  let base = null;
  let lastErr = null;
  for (const cand of cands) {
    try {
      base = path.dirname(path.dirname(require.resolve(path.join(cand, "js/mathjax.js"))));
      break;
    } catch (err) {
      lastErr = err;
    }
  }
  if (!base) {
    console.error(`ERROR: Could not locate mathjax-full. Set MATHJAX_FULL_DIR / NODE_PATH.\n${lastErr}`);
    process.exit(2);
  }
  const { mathjax } = require(path.join(base, "js/mathjax.js"));
  const { TeX } = require(path.join(base, "js/input/tex.js"));
  const { SVG } = require(path.join(base, "js/output/svg.js"));
  const { liteAdaptor } = require(path.join(base, "js/adaptors/liteAdaptor.js"));
  const { RegisterHTMLHandler } = require(path.join(base, "js/handlers/html.js"));
  for (const cfg of ["base/BaseConfiguration.js", "ams/AmsConfiguration.js", "newcommand/NewcommandConfiguration.js"]) {
    require(path.join(base, "js/input/tex", cfg));
  }
  const adaptor = liteAdaptor();
  RegisterHTMLHandler(adaptor);
  let lastTexError = null;
  const tex = new TeX({
    packages: ["base", "ams", "newcommand"],
    formatError(_jax, err) {
      lastTexError = err;
      throw err;
    },
  });
  const html = mathjax.document("", { InputJax: tex, OutputJax: new SVG({ fontCache: "none" }) });
  return {
    render(expr, display) {
      lastTexError = null;
      try {
        const out = adaptor.outerHTML(html.convert(expr, { display }));
        if (out.includes("data-mjx-error") || out.includes("mjx-merror")) {
          const m = out.match(/title="([^"]+)"/);
          return { error: m ? `MathJax merror: ${m[1]}` : "MathJax emitted merror node" };
        }
        return { error: lastTexError ? String(lastTexError.message || lastTexError) : null };
      } catch (err) {
        return { error: String(err && err.message ? err.message : err) };
      }
    },
  };
}

function collectMarkdownFiles(rootDir) {
  const out = [];
  const stack = [rootDir];
  while (stack.length > 0) {
    const dir = stack.pop();
    for (const ent of fs.readdirSync(dir, { withFileTypes: true }).sort((a, b) => a.name.localeCompare(b.name))) {
      if (ent.isDirectory() && !SKIP_DIRS.has(ent.name)) stack.push(path.join(dir, ent.name));
      else if (ent.isFile() && ent.name.endsWith(".md")) out.push(path.join(dir, ent.name));
    }
  }
  return out.sort();
}

function isEscaped(src, idx) {
  let bs = 0;
  for (let k = idx - 1; k >= 0 && src[k] === "\\"; k--) bs++;
  return (bs & 1) === 1;
}

const isTableLine = (rawLine) => {
  const t = rawLine.trim();
  return t.startsWith("|") && t.endsWith("|");
};

function stripBlockquotePrefix(line) {
  let rest = line.trimStart();
  let depth = 0;
  while (rest.startsWith(">")) {
    depth++;
    rest = rest.slice(1).trimStart();
  }
  return { depth, rest };
}

function countUnescapedPipes(s) {
  let count = 0;
  let bs = 0;
  for (let i = 0; i < s.length; i++) {
    if (s[i] === "\\") bs++;
    else {
      if (s[i] === "|" && bs % 2 === 0) count++;
      bs = 0;
    }
  }
  return count;
}

function stripOuterPipes(trimmed) {
  const s = trimmed.startsWith("|") ? trimmed.slice(1) : trimmed;
  if (s.endsWith("|")) {
    let tbs = 0;
    for (let k = s.length - 2; k >= 0 && s[k] === "\\"; k--) tbs++;
    if (tbs % 2 === 0) return s.slice(0, -1);
  }
  return s;
}

function isDelimiterRow(trimmed) {
  if (!trimmed.includes("|")) return false;
  const parts = stripOuterPipes(trimmed).split("|");
  return (
    parts.length > 0 &&
    parts.every((raw) => {
      let c = raw.trim();
      if (c.startsWith(":")) c = c.slice(1);
      if (c.endsWith(":")) c = c.slice(0, -1);
      return c.length > 0 && /^-+$/.test(c);
    })
  );
}

function hasUnescapedPipeInBackticks(trimmed) {
  const s = stripOuterPipes(trimmed);
  for (let i = 0, inTicks = 0, bs = 0; i < s.length; ) {
    if (s[i] === "\\") {
      bs++;
      i++;
      continue;
    }
    if (s[i] === "`" && (inTicks > 0 || bs % 2 === 0)) {
      let run = 0;
      while (i + run < s.length && s[i + run] === "`") run++;
      inTicks = inTicks === 0 ? run : run === inTicks ? 0 : inTicks;
      bs = 0;
      i += run;
      continue;
    }
    if (s[i] === "|" && bs % 2 === 0 && inTicks > 0) return true;
    bs = 0;
    i++;
  }
  return false;
}

function validateMarkdownTables(src) {
  const lines = src.split("\n");
  const errors = [];
  let fence = null;
  const pushErr = (line, kind, msg, snippet) => errors.push({ line, col: 1, kind, msg, snippet: snippet.slice(0, 90) });
  for (let i = 0; i < lines.length; i++) {
    const { depth: bq, rest: trimmed } = stripBlockquotePrefix(lines[i]);
    const fm = trimmed.match(/^(`{3,}|~{3,})(.*)$/);
    if (fm) {
      const [ch, flen] = [fm[1][0], fm[1].length];
      if (!fence && (ch !== "`" || !fm[2].includes("`"))) fence = { ch, flen };
      else if (fence && fence.ch === ch && flen >= fence.flen && fm[2].trim() === "") fence = null;
      continue;
    }
    if (fence || i + 1 >= lines.length || countUnescapedPipes(trimmed) === 0) continue;
    const next = stripBlockquotePrefix(lines[i + 1]);
    if (next.depth !== bq || !isDelimiterRow(next.rest)) continue;
    const hdrCols = 1 + countUnescapedPipes(stripOuterPipes(trimmed));
    const delimCols = 1 + countUnescapedPipes(stripOuterPipes(next.rest));
    if (hdrCols !== delimCols) pushErr(i + 1, "table-col-mismatch", `Header cols ${hdrCols} != delimiter ${delimCols}`, trimmed);
    if (hasUnescapedPipeInBackticks(trimmed)) pushErr(i + 1, "table-unescaped-pipe", "Unescaped `|` in table code span", trimmed);
    let r = i + 2;
    for (; r < lines.length; r++) {
      const row = stripBlockquotePrefix(lines[r]);
      if (row.depth !== bq || !row.rest || /^(`{3,}|~{3,})/.test(row.rest) || /^#{1,6}(\s|$)/.test(row.rest) || countUnescapedPipes(row.rest) === 0) break;
      const cols = 1 + countUnescapedPipes(stripOuterPipes(row.rest));
      if (cols !== delimCols) pushErr(r + 1, "table-col-mismatch", `Row cols ${cols} != expected ${delimCols}`, row.rest);
      if (hasUnescapedPipeInBackticks(row.rest)) pushErr(r + 1, "table-unescaped-pipe", "Unescaped `|` in table code span", row.rest);
    }
    i = r - 1;
  }
  return errors;
}

function maskInlineCodeAndBacktickMath(line, lineNo, btMath, btErrors) {
  let out = "";
  const inTable = isTableLine(line);
  for (let i = 0; i < line.length; ) {
    if (line[i] === "\\") {
      out += line.slice(i, i + 2);
      i += 2;
      continue;
    }
    if (line[i] === "$" && line[i + 1] === "`") {
      const close = line.indexOf("`$", i + 2);
      if (close === -1) {
        btErrors.push({ line: lineNo, col: i + 1, kind: "unclosed-backtick-math", msg: "Unclosed `$`` math delimiter", snippet: line.slice(i, i + 60) });
        out += "  ";
        i += 2;
        continue;
      }
      const tex = line.slice(i + 2, close);
      if (/[<>&]/.test(tex)) btErrors.push({ line: lineNo, col: i + 1, kind: "gfm-backtick-escape", msg: "Raw `<`/`>`/`&` inside `$`...`$` double-escapes on GitHub", snippet: tex.slice(0, 60) });
      if (inTable && tex.includes("|")) btErrors.push({ line: lineNo, col: i + 1, kind: "table-unescaped-pipe", msg: "Raw `|` inside table-row `$`...`$` splits GFM cell", snippet: tex.slice(0, 60) });
      const nonAscii = tex.match(/[^\x20-\x7E\t]/);
      if (nonAscii) btErrors.push({ line: lineNo, col: i + 1, kind: "unicode-in-math", msg: `Non-ASCII (${nonAscii[0]}) inside math`, snippet: tex.slice(0, 60) });
      btMath.push({ line: lineNo, col: i + 1, display: false, delim: "$`", singleLine: true, tex, inTable });
      out += " ".repeat(close + 2 - i);
      i = close + 2;
      continue;
    }
    if (line[i] === "`") {
      let ticks = 0;
      while (i + ticks < line.length && line[i + ticks] === "`") ticks++;
      let j = i + ticks;
      let found = -1;
      while (j < line.length) {
        if (line[j] === "`") {
          let ct = 0;
          while (j + ct < line.length && line[j + ct] === "`") ct++;
          if (ct === ticks) {
            found = j + ct;
            break;
          }
          j += ct;
        } else j++;
      }
      out += found !== -1 ? " ".repeat(found - i) : line.slice(i, i + ticks);
      i = found !== -1 ? found : i + ticks;
    } else {
      out += line[i++];
    }
  }
  return out;
}

function maskCodeRegions(src) {
  const lines = src.split("\n");
  const masked = [];
  const mathFences = [];
  const btErrors = [];
  let fence = null;
  for (let li = 0; li < lines.length; li++) {
    const line = lines[li];
    const fm = line.match(/^\s{0,3}(`{3,}|~{3,})(.*)$/);
    if (!fence) {
      if (fm && (fm[1][0] !== "`" || !fm[2].includes("`"))) {
        fence = { ch: fm[1][0], len: fm[1].length, lang: fm[2].trim().toLowerCase(), start: li + 1, buf: [] };
        masked.push(" ".repeat(line.length));
        continue;
      }
      masked.push(maskInlineCodeAndBacktickMath(line, li + 1, mathFences, btErrors));
    } else {
      if (new RegExp(`^\\s{0,3}${fence.ch}{${fence.len},}\\s*$`).test(line)) {
        if (fence.lang === "math") {
          mathFences.push({ line: fence.start, col: 1, display: true, delim: "```math", singleLine: false, tex: fence.buf.join("\n"), inTable: false });
        }
        fence = null;
      } else if (fence.lang === "math") fence.buf.push(line);
      masked.push(" ".repeat(line.length));
    }
  }
  return { masked: masked.join("\n"), mathFences, btErrors };
}

function offsetToLineCol(starts, offset) {
  let [lo, hi] = [0, starts.length - 1];
  while (lo < hi) {
    const mid = (lo + hi + 1) >> 1;
    if (starts[mid] <= offset) lo = mid;
    else hi = mid - 1;
  }
  return { line: lo + 1, col: offset - starts[lo] + 1 };
}

function extractMathSpans(rawSrc, maskedSrc, preItems, preErrors) {
  const rawLines = rawSrc.split("\n");
  const starts = [0];
  for (let k = 0; k < maskedSrc.length; k++) if (maskedSrc[k] === "\n") starts.push(k + 1);
  const items = [...preItems];
  const syntaxErrors = [...preErrors, ...validateMarkdownTables(rawSrc)];
  const mathRanges = [];
  const n = maskedSrc.length;

  for (let i = 0; i < n; ) {
    if (maskedSrc[i] === "$" && !isEscaped(maskedSrc, i)) {
      const pos = offsetToLineCol(starts, i);
      if (maskedSrc[i + 1] === "$") {
        let close = -1;
        for (let j = i + 2; j < n - 1; j++) {
          if (maskedSrc[j] === "$" && maskedSrc[j + 1] === "$" && !isEscaped(maskedSrc, j)) {
            close = j;
            break;
          }
        }
        if (close === -1) {
          syntaxErrors.push({ ...pos, kind: "unclosed-display", msg: "Unclosed `$$` display math", snippet: "" });
          break;
        }
        const displayTex = maskedSrc.slice(i + 2, close);
        const nonAscii = displayTex.match(/[^\x20-\x7E\n\r\t]/);
        if (nonAscii) syntaxErrors.push({ ...pos, kind: "unicode-in-display-math", msg: `Non-ASCII (${nonAscii[0]}) inside display math`, snippet: displayTex.trim().slice(0, 70) });
        items.push({ ...pos, display: true, delim: "$$", singleLine: pos.line === offsetToLineCol(starts, close).line, tex: displayTex, inTable: isTableLine(rawLines[pos.line - 1] || "") });
        mathRanges.push([i, close + 2]);
        i = close + 2;
        continue;
      }

      const nextCh = maskedSrc[i + 1] || "";
      const eol = maskedSrc.indexOf("\n", i) === -1 ? n : maskedSrc.indexOf("\n", i);
      let paraEnd = n;
      for (let p = i + 1; p < n - 1; p++) if (maskedSrc[p] === "\n" && maskedSrc[p + 1] === "\n") { paraEnd = p; break; }
      let close = -1;
      for (let j = i + 1; j < paraEnd; j++) {
        if (maskedSrc[j] === "$" && !isEscaped(maskedSrc, j)) {
          if (maskedSrc[j + 1] !== "$") close = j;
          break;
        }
      }
      if (close === -1) {
        const after = maskedSrc.slice(i + 1, Math.min(eol, i + 20));
        if (!(/^\d[\d,.]*\b/.test(after) || /^[A-Z_][A-Z0-9_]*\b/.test(after) || nextCh === " " || nextCh === "\n" || nextCh === "")) {
          syntaxErrors.push({ ...pos, kind: "unclosed-inline", msg: "Unclosed `$` inline math", snippet: rawSrc.slice(i, Math.min(eol, i + 60)) });
        }
        i++;
        continue;
      }

      const content = maskedSrc.slice(i + 1, close);
      const endPos = offsetToLineCol(starts, close);
      const inTable = isTableLine(rawLines[pos.line - 1] || "");
      if (content.length > 0 && (/^\s/.test(content) || /\s$/.test(content))) syntaxErrors.push({ ...pos, kind: "gfm-space-delim", msg: "Space adjacent to `$` breaks GitHub MathJax", snippet: `$${content.slice(0, 60)}$` });
      if (inTable && /(^|[^\\])\|/.test(content)) syntaxErrors.push({ ...pos, kind: "table-unescaped-pipe", msg: "Unescaped `|` in table inline math", snippet: `$${content.slice(0, 60)}$` });
      if (inTable && /(^|[^\\])\\\|/.test(content)) syntaxErrors.push({ ...pos, kind: "table-escaped-pipe-norm", msg: "Table `\\|` consumed by GFM (use `\\Vert`)", snippet: `$${content.slice(0, 60)}$` });
      if (/<[A-Za-z!]/.test(content)) syntaxErrors.push({ ...pos, kind: "html-tag-collision", msg: "`<letter` without space after `<` in inline math", snippet: `$${content.slice(0, 60)}$` });
      if (close + 1 < n && /\d/.test(maskedSrc[close + 1])) syntaxErrors.push({ ...endPos, kind: "gfm-closing-digit", msg: "Closing `$` followed by digit breaks GFM", snippet: `$${content.slice(0, 60)}$` });
      const nonAscii = content.match(/[^\x20-\x7E\n\r\t]/);
      if (nonAscii) syntaxErrors.push({ ...pos, kind: "unicode-in-math", msg: `Non-ASCII (${nonAscii[0]}) inside math`, snippet: `$${content.slice(0, 70)}$` });
      items.push({ ...pos, display: false, delim: "$", singleLine: pos.line === endPos.line, tex: content, inTable });
      mathRanges.push([i, close + 1]);
      i = close + 1;
      continue;
    }
    if (maskedSrc[i] === "\\" && (maskedSrc[i + 1] === "(" || maskedSrc[i + 1] === "[") && !isEscaped(maskedSrc, i)) {
      const display = maskedSrc[i + 1] === "[";
      const close = maskedSrc.indexOf(display ? "\\]" : "\\)", i + 2);
      if (close !== -1) {
        const pos = offsetToLineCol(starts, i);
        items.push({ ...pos, display, delim: display ? "\\[" : "\\(", singleLine: pos.line === offsetToLineCol(starts, close).line, tex: maskedSrc.slice(i + 2, close), inTable: isTableLine(rawLines[pos.line - 1] || "") });
        mathRanges.push([i, close + 2]);
        i = close + 2;
        continue;
      }
    }
    i++;
  }

  let prose = "";
  let cursor = 0;
  for (const [s, e] of mathRanges) {
    prose += maskedSrc.slice(cursor, s) + " ".repeat(e - s);
    cursor = e;
  }
  prose += maskedSrc.slice(cursor);
  prose.split("\n").forEach((pl, li) => {
    const m = pl.match(STRAY_TEX_RE);
    if (m) syntaxErrors.push({ line: li + 1, col: m.index + 1, kind: "stray-tex-outside-math", msg: `Stray TeX macro \`${m[0]}\` outside math`, snippet: rawLines[li].trim().slice(0, 90) });
  });
  return { items, syntaxErrors };
}

function main() {
  const rootDir = path.resolve(process.argv[2] || ".");
  const mj = loadMathJax();
  const files = collectMarkdownFiles(rootDir);
  let [totalExpressions, totalErrors] = [0, 0];
  const failures = [];

  for (const file of files) {
    const rel = path.relative(rootDir, file);
    const raw = fs.readFileSync(file, "utf8");
    const { masked, mathFences, btErrors } = maskCodeRegions(raw);
    const { items, syntaxErrors } = extractMathSpans(raw, masked, mathFences, btErrors);
    for (const se of syntaxErrors) {
      totalErrors++;
      failures.push({ file: rel, ...se });
    }
    for (const item of items) {
      totalExpressions++;
      const rawRes = mj.render(item.tex, item.display);
      if (rawRes.error) {
        totalErrors++;
        failures.push({ file: rel, line: item.line, col: item.col, kind: item.display ? "mathjax-display" : "mathjax-inline", msg: rawRes.error, snippet: item.tex.trim().replace(/\n/g, " ").slice(0, 90) });
        continue;
      }
      if (item.delim !== "$`" && (!item.display || item.singleLine)) {
        const riskyEsc = item.tex.match(/(^|[^\\])(\\\\|\\[{}_&|#%$])/);
        if (riskyEsc) {
          const gfmRes = mj.render(cmarkUnescape(item.tex), item.display);
          totalErrors++;
          failures.push({
            file: rel,
            line: item.line,
            col: item.col,
            kind: item.display ? "gfm-single-line-display" : "gfm-inline-escape",
            msg: gfmRes.error ? `fails MathJax after GFM backslash-unescaping (${gfmRes.error})` : `GFM strips \`${riskyEsc[2]}\` in ${item.display ? "single-line `$$...$$`" : "inline `$...$` (use `$`...`$` or multi-line `$$`)"}`,
            snippet: item.tex.trim().replace(/\n/g, " ").slice(0, 90),
          });
        }
      }
    }
  }
  console.log(`Checked ${files.length} markdown files, ${totalExpressions} math expressions -> ${totalErrors} error(s).`);
  for (const f of failures) console.log(`${f.file}:${f.line}:${f.col} [${f.kind}] ${f.msg}\n    ${f.snippet}`);
  process.exit(totalErrors > 0 ? 1 : 0);
}

main();
