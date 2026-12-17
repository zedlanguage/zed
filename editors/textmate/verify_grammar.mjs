#!/usr/bin/env node
// Zero-dependency O(L) TextMate state-stack tokenizer & verification runner
// for editors/textmate/zed.tmLanguage.json.

import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "..", "..");
const grammar = JSON.parse(fs.readFileSync(path.join(here, "zed.tmLanguage.json"), "utf8"));

const compiledCache = new Map();
function compileRegex(pattern) {
  let re = compiledCache.get(pattern);
  if (!re) {
    re = new RegExp(pattern, "dg");
    compiledCache.set(pattern, re);
  }
  return re;
}

const resolvedCache = new WeakMap();
function resolvePatterns(ruleList, out = [], seen = new Set()) {
  if (!Array.isArray(ruleList)) return out;
  for (const r of ruleList) {
    if (r.include) {
      if (seen.has(r.include)) continue;
      seen.add(r.include);
      if (r.include === "$self") {
        resolvePatterns(grammar.patterns, out, seen);
      } else if (r.include.startsWith("#")) {
        const target = grammar.repository[r.include.slice(1)];
        if (!target) throw new Error(`unresolved include: ${r.include}`);
        if (target.patterns && !target.begin && !target.match) {
          resolvePatterns(target.patterns, out, seen);
        } else {
          out.push(target);
        }
      }
    } else {
      out.push(r);
    }
  }
  return out;
}

function getActiveRules(patterns) {
  let rules = resolvedCache.get(patterns);
  if (!rules) {
    rules = resolvePatterns(patterns);
    resolvedCache.set(patterns, rules);
  }
  return rules;
}

function pushScope(parent, scope) {
  if (!scope) return parent;
  if (parent && parent.scope === scope) return parent;
  return { scope, parent };
}

function scopeListToArray(node) {
  const out = [];
  for (let cur = node; cur !== null; cur = cur.parent) out.push(cur.scope);
  out.reverse();
  return out;
}

function hasScope(node, prefix) {
  for (let cur = node; cur !== null; cur = cur.parent) {
    if (cur.scope === prefix || cur.scope.startsWith(prefix + ".")) return true;
  }
  return false;
}

function makeFrame(parentScope, name, contentName, end, endCaptures, patterns) {
  const outerScope = pushScope(parentScope, name);
  const innerScope = pushScope(outerScope, contentName);
  return {
    name,
    outerScope,
    innerScope,
    end,
    endCaptures,
    rules: getActiveRules(patterns),
  };
}

let regexExecCounter = 0;

function execLineCached(pattern, line, pos, lineCache) {
  const cached = lineCache.get(pattern);
  if (cached === null) return null;
  if (cached !== undefined && cached.index >= pos) return cached;
  regexExecCounter += 1;
  const re = compileRegex(pattern);
  re.lastIndex = pos;
  const m = re.exec(line);
  lineCache.set(pattern, m);
  return m;
}

function findBestMatch(frame, line, pos, lineCache) {
  let best = null;
  if (frame.end !== null) {
    const em = execLineCached(frame.end, line, pos, lineCache);
    if (em) best = { kind: "end", rule: frame, match: em };
  }
  for (const rule of frame.rules) {
    const pat = rule.match ?? rule.begin;
    if (!pat) continue;
    const m = execLineCached(pat, line, pos, lineCache);
    if (!m) continue;
    if (!best || m.index < best.match.index) {
      best = { kind: rule.begin ? "begin" : "match", rule, match: m };
      if (m.index === pos) break;
    }
  }
  return best;
}

function emitCaptureEvent(line, lineNo, ev, cap0Scope, tokens) {
  if (ev.spec.patterns) {
    const subFrame = makeFrame(cap0Scope, null, null, null, null, ev.spec.patterns);
    const subToks = [];
    tokenizeLine(line.slice(ev.start, ev.end), [subFrame], lineNo, subToks);
    for (const st of subToks) {
      tokens.push({ text: st.text, start: ev.start + st.start, end: ev.start + st.end, scopeNode: st.scopeNode, line: lineNo });
    }
  } else {
    const sc = pushScope(cap0Scope, ev.spec.name);
    tokens.push({ text: line.slice(ev.start, ev.end), start: ev.start, end: ev.end, scopeNode: sc, line: lineNo });
  }
}

function emitCaptures(line, lineNo, match, captures, baseScope, tokens) {
  const fullStart = match.index;
  const fullEnd = fullStart + match[0].length;
  const cap0 = pushScope(baseScope, captures?.["0"]?.name);
  if (!captures || !match.indices) {
    if (fullEnd > fullStart) {
      tokens.push({ text: line.slice(fullStart, fullEnd), start: fullStart, end: fullEnd, scopeNode: cap0, line: lineNo });
    }
    return;
  }
  const events = [];
  for (const [grpKey, capSpec] of Object.entries(captures)) {
    const g = Number(grpKey);
    if (!Number.isInteger(g) || g === 0 || !match.indices[g]) continue;
    const [gs, ge] = match.indices[g];
    if (gs >= fullStart && ge <= fullEnd && gs < ge) events.push({ start: gs, end: ge, spec: capSpec });
  }
  if (events.length === 0) {
    if (fullEnd > fullStart) {
      tokens.push({ text: line.slice(fullStart, fullEnd), start: fullStart, end: fullEnd, scopeNode: cap0, line: lineNo });
    }
    return;
  }
  events.sort((a, b) => a.start - b.start || b.end - a.end);
  let cursor = fullStart;
  for (const ev of events) {
    if (ev.start < cursor) continue;
    if (ev.start > cursor) {
      tokens.push({ text: line.slice(cursor, ev.start), start: cursor, end: ev.start, scopeNode: cap0, line: lineNo });
    }
    emitCaptureEvent(line, lineNo, ev, cap0, tokens);
    cursor = ev.end;
  }
  if (cursor < fullEnd) {
    tokens.push({ text: line.slice(cursor, fullEnd), start: cursor, end: fullEnd, scopeNode: cap0, line: lineNo });
  }
}

function tokenizeLine(line, stack, lineNo, tokens) {
  const lineCache = new Map();
  let pos = 0;
  let guard = 0;
  const maxSteps = Math.max(64, line.length * 4 + 32);
  while (pos <= line.length) {
    if (++guard > maxSteps) throw new Error(`tokenizer guard tripped at pos ${pos}`);
    const top = stack[stack.length - 1];
    const best = findBestMatch(top, line, pos, lineCache);
    if (!best) {
      if (pos < line.length) {
        tokens.push({ text: line.slice(pos), start: pos, end: line.length, scopeNode: top.innerScope, line: lineNo });
      }
      break;
    }
    if (best.match.index > pos) {
      tokens.push({
        text: line.slice(pos, best.match.index),
        start: pos,
        end: best.match.index,
        scopeNode: top.innerScope,
        line: lineNo,
      });
    }
    const nextPos = best.match.index + best.match[0].length;
    if (best.kind === "end") {
      const popped = stack.pop();
      emitCaptures(line, lineNo, best.match, popped.endCaptures, popped.outerScope, tokens);
      if (nextPos === pos && pos === line.length) break;
      pos = nextPos;
    } else if (best.kind === "begin") {
      const child = makeFrame(
        top.innerScope,
        best.rule.name ?? null,
        best.rule.contentName ?? null,
        best.rule.end,
        best.rule.endCaptures ?? null,
        best.rule.patterns ?? []
      );
      emitCaptures(line, lineNo, best.match, best.rule.beginCaptures, child.outerScope, tokens);
      stack.push(child);
      pos = nextPos;
    } else {
      const base = pushScope(top.innerScope, best.rule.name);
      emitCaptures(line, lineNo, best.match, best.rule.captures, base, tokens);
      pos = Math.max(pos + 1, nextPos);
    }
    if (pos === line.length && stack[stack.length - 1].end === null) break;
  }
}

function tokenize(source) {
  const rootFrame = makeFrame(null, grammar.scopeName, null, null, null, grammar.patterns);
  const stack = [rootFrame];
  const allTokens = [];
  const lines = source.split("\n");
  for (let i = 0; i < lines.length; i++) {
    tokenizeLine(lines[i], stack, i + 1, allTokens);
  }
  return { tokens: allTokens, finalStackDepth: stack.length };
}

function assertScope(tokens, text, expected, label) {
  if (!tokens.some((t) => t.text === text && hasScope(t.scopeNode, expected))) {
    const seen = tokens.filter((t) => t.text.includes(text)).map((t) => ({ text: t.text, scopes: scopeListToArray(t.scopeNode) }));
    throw new Error(`[${label}] expected ${JSON.stringify(text)} -> ${expected}; saw ${JSON.stringify(seen)}`);
  }
}

function assertNotScope(tokens, text, forbidden, label) {
  const bad = tokens.find((t) => t.text === text && hasScope(t.scopeNode, forbidden));
  if (bad) {
    throw new Error(`[${label}] ${JSON.stringify(text)} must NOT have ${forbidden}; got ${JSON.stringify(scopeListToArray(bad.scopeNode))}`);
  }
}

function assertAllNonWsScoped(tokens, label) {
  const bad = tokens.find((t) => t.scopeNode.parent === null && t.text.trim().length > 0);
  if (bad) {
    throw new Error(`[${label}] unscoped token ${JSON.stringify(bad.text)} at line ${bad.line}`);
  }
}

function verifyCoreConstructs() {
  const src = [
    "/// Doc comment",
    "//> x + 1",
    "// Line comment",
    "//// Four-slash comment",
    "/* outer /* inner /* deep */ mid */ still_outer */ after_comment",
    's = "hi\\n\\r\\t\\\\\\"\\0\\$\\u{202E}\\q${x + { a: 1 }}";',
    'm = """\n  multi ${val}\n  """;',
    "nums = (0xFF_00, 0o755, 0b1010_0101, 1_000_000, 3r, 0.1r, 1.5e-2r, 1.0f64, 0.5f32, 2.0f16, 3.0bf16, 1.0tf32, 1.0f128, 1.0f8e4m3, 1.0f8e4m3fn, 1.0f8e4m3fnuz, 1.0f8e5m2, 1.0f8e5m2fnuz, 1.0f8e8m0, 1.0e8m0, 1.0f6e2m3, 1.0f6e3m2, 1.0f4e2m1, 1.0bf8, 1e-5);",
    "sym = (#ok, #semantic, #_, @checked, @test, @cryptosafe, @approx);",
    "dist: f64 with units(\"m\") = 1.0;",
    "positional = 42;",
    "res = if cond then (e1) else e2;",
    "filt = for x in xs where x > 0 { .y = x; };",
    "loop { initial .acc: int = 0 with carryForward; .acc' = acc + 1; .val = pos'.x; .(a, b) = p; .{ k, v } = r; }",
    "red = (xs >< (+) tree, ys >< (+) compensated, zs >< (+) unordered);",
    "struct Packet grammar { tag: u8 with { type T = u8 } sep \",\" with bits(8) }",
    "type Id = int; interface Eq(T) { law refl(x: T) = x == x; }",
    "Point.origin() -> Point = Point(x: 0, y: 0);",
    "local ops = (a ~plus~ b, xs::len, main::files, s::chars, s::nfc, s::nfd, s::nfkc, s::nfkd, p <- v, a &&& b ||| c, 0..<n, 0..=n, 0.., f(label: 1, pl:));",
    "wm = for x in xs where match x { #ok(v) -> v > 0, _ -> false } { x };",
    "ty: (int, rat, bool, char32, t1_58, f4e2m1, f6e2m3, f6e3m2, f8e4m3, f8e5m2, e8m0, f16, bf16, tf32, f32, f64, f128, i1, i8, i128, u1, u8, u128, Never, Utf8String, Bytes, Set(T), Seq(T1), Stream(Point), Fixed, Quant, Ptr, Proof, MainArgs) ->? int = ?;",
    "d = (A \\ B); _ = 0;",
  ].join("\n");
  const { tokens, finalStackDepth } = tokenize(src);
  if (finalStackDepth !== 1) throw new Error(`unbalanced core stack: ${finalStackDepth}`);
  assertAllNonWsScoped(tokens, "core-constructs");
  for (const [txt, sc, lbl] of [
    ["///", "punctuation.definition.comment.zed", "doc-punct"],
    [" Doc comment", "comment.line.documentation.zed", "doc"],
    ["//>", "punctuation.definition.comment.zed", "watch-probe-punct"],
    [" x + 1", "comment.line.watch-probe.zed", "watch-probe"],
    [" Line comment", "comment.line.double-slash.zed", "line"],
    ["// Four-slash comment", "comment.line.double-slash.zed", "four-slash"],
    [" still_outer ", "comment.block.zed", "nested-block"],
    ["\\n", "constant.character.escape.zed", "esc-n"],
    ["\\u{202E}", "constant.character.escape.unicode.zed", "esc-u"],
    ["\\q", "invalid.illegal.escape.zed", "esc-bad"],
    ["${", "punctuation.section.interpolation.begin.zed", "interp"],
    ["0xFF_00", "constant.numeric.integer.hexadecimal.zed", "hex"],
    ["0o755", "constant.numeric.integer.octal.zed", "oct"],
    ["0b1010_0101", "constant.numeric.integer.binary.zed", "bin"],
    ["1_000_000", "constant.numeric.integer.decimal.zed", "dec"],
    ["0.1r", "constant.numeric.rational.zed", "rat"],
    ["1.0f64", "constant.numeric.float.zed", "f64"],
    ["3.0bf16", "constant.numeric.float.zed", "bf16"],
    ["1.0tf32", "constant.numeric.float.zed", "tf32"],
    ["1.0f128", "constant.numeric.float.zed", "f128"],
    ["1.0f8e4m3fnuz", "constant.numeric.float.zed", "f8e4m3fnuz"],
    ["1.0f8e5m2fnuz", "constant.numeric.float.zed", "f8e5m2fnuz"],
    ["1.0f8e8m0", "constant.numeric.float.zed", "f8e8m0"],
    ["1.0e8m0", "constant.numeric.float.zed", "e8m0"],
    ["1.0f6e2m3", "constant.numeric.float.zed", "f6e2m3"],
    ["1.0f6e3m2", "constant.numeric.float.zed", "f6e3m2"],
    ["1.0f4e2m1", "constant.numeric.float.zed", "f4e2m1"],
    ["1.0bf8", "constant.numeric.float.zed", "bf8"],
    ["t1_58", "support.type.primitive.zed", "t1_58"],
    ["i1", "support.type.primitive.zed", "i1"],
    ["u1", "support.type.primitive.zed", "u1"],
    ["cryptosafe", "entity.name.tag.annotation.zed", "annot-cryptosafe"],
    ["approx", "entity.name.tag.annotation.zed", "annot-approx"],
    ["ok", "constant.other.symbol.atom.zed", "atom"],
    ["#semantic", "meta.attribute.semantic.zed", "semantic-atom"],
    ["units", "support.type.units.zed", "units-clause"],
    ["positional", "variable.other.zed", "retired-positional-ident"],
    ["checked", "entity.name.tag.annotation.zed", "annot"],
    ["then", "keyword.control.conditional.zed", "then"],
    ["where", "keyword.control.where.zed", "where"],
    ["carryForward", "keyword.control.carry-forward.zed", "carryForward"],
    ["tree", "keyword.other.reduce-policy.zed", "tree"],
    ["compensated", "keyword.other.reduce-policy.zed", "compensated"],
    ["sep", "keyword.operator.grammar.sep.zed", "grammar-sep-after-braces"],
    ["acc", "variable.other.exposed.zed", "dot-exposed-prime"],
    ["plus", "entity.name.function.infix.zed", "infix"],
    ["local", "storage.modifier.zed", "local-kw"],
    ["len", "support.variable.property.meta.zed", "meta-len"],
    ["chars", "support.variable.property.meta.zed", "meta-chars"],
    ["nfc", "support.variable.property.meta.zed", "meta-nfc"],
    ["nfd", "support.variable.property.meta.zed", "meta-nfd"],
    ["nfkc", "support.variable.property.meta.zed", "meta-nfkc"],
    ["nfkd", "support.variable.property.meta.zed", "meta-nfkd"],
    ["<-", "keyword.operator.port-push.zed", "push"],
    ["><", "keyword.operator.reduction.zed", "reduce"],
    ["&&&", "keyword.operator.logical.parallel.zed", "par-and"],
    ["|||", "keyword.operator.logical.parallel.zed", "par-or"],
    ["->?", "keyword.operator.arrow.zed", "partial-arrow"],
    ["Packet", "entity.name.type.struct.zed", "struct"],
    ["origin", "entity.name.function.method.zed", "method"],
    ["pl", "variable.parameter.label.zed", "punned"],
    ["T1", "entity.name.type.parameter.zed", "type-var"],
    ["Utf8String", "support.type.builtin.zed", "builtin-type"],
  ]) {
    assertScope(tokens, txt, sc, lbl);
  }
  assertNotScope(tokens, "after_comment", "comment.block.zed", "after-block");
  assertNotScope(tokens, "// Four-slash comment", "comment.line.documentation.zed", "four-slash-not-doc");
  assertNotScope(tokens, "positional", "keyword", "retired-positional-not-kw");
  assertNotScope(tokens, "positional", "storage.modifier", "retired-positional-not-storage");
  const badNums = tokenize("bad = (0755, 1f64);").tokens;
  assertNotScope(badNums, "0755", "constant.numeric", "bad-octal");
  assertNotScope(badNums, "1f64", "constant.numeric", "bad-int-f64");
}

function verifyMemberAndRangeAccess() {
  const cases = [
    ["x?.y", "y", "variable.other.member.zed"],
    ["x?.y'", "y", "variable.other.primed.zed"],
    ["x?.get(0)", "get", "entity.name.function.method.zed"],
    ["x?.a?.b", "b", "variable.other.member.zed"],
    ["x?.T", "T", "variable.other.member.zed"],
    ["x?.Foo", "Foo", "variable.other.member.zed"],
    ["xs*.y", "y", "variable.other.member.zed"],
    ["xs*.y'", "y", "variable.other.primed.zed"],
    ["xs*.f(1)", "f", "entity.name.function.method.zed"],
    ["xs*.a*.b", "b", "variable.other.member.zed"],
    ["xs*.T", "T", "variable.other.member.zed"],
    ["xs*.Foo", "Foo", "variable.other.member.zed"],
    ["x?.if", "if", "variable.other.member.zed"],
    ["x?.int", "int", "variable.other.member.zed"],
    ["x?.Set", "Set", "variable.other.member.zed"],
    ["xs*.if", "if", "variable.other.member.zed"],
    ["xs*.int", "int", "variable.other.member.zed"],
    ["xs*.Set", "Set", "variable.other.member.zed"],
    ["x.if", "if", "variable.other.member.zed"],
    ["x.int", "int", "variable.other.member.zed"],
    ["x.Set", "Set", "variable.other.member.zed"],
    ["outer.then(inner)", "then", "entity.name.function.method.zed"],
    ["xs.where(p)", "where", "entity.name.function.method.zed"],
    ["[head, ..tail]", "tail", "variable.other.zed"],
    ["[..xs]", "xs", "variable.other.zed"],
    ["type G = int..nat -> int;", "nat", "variable.other.zed"],
    ["T..U -> R", "U", "entity.name.type.parameter.zed"],
    ["0..10 -> int", "10", "constant.numeric.integer.decimal.zed"],
    ["f(a, ...rest)", "rest", "variable.other.zed"],
    ["if Foo.bar == 1 { 0 }", "bar", "variable.other.member.zed"],
    ["this.count' = this.count + 1;", "count", "variable.other.primed.zed"],
    [".x' = x + 1;", ".", "punctuation.accessor.expose.zed"],
    ["xs\n  .map(x -> x + 1);", "map", "entity.name.function.method.zed"],
  ];
  for (const [code, tok, scope] of cases) {
    const { tokens, finalStackDepth } = tokenize(code);
    if (finalStackDepth !== 1) throw new Error(`unbalanced stack for ${code}`);
    assertAllNonWsScoped(tokens, code);
    assertScope(tokens, tok, scope, code);
  }
  assertNotScope(tokenize("if Foo.bar == 1 { 0 }").tokens, "bar", "entity.name.function", "foo-bar-eq");
  assertNotScope(tokenize("outer.then(inner)").tokens, "then", "keyword", "outer-then-not-kw");
  assertNotScope(tokenize("xs.where(p)").tokens, "where", "keyword", "xs-where-not-kw");
  for (const w of ["tree", "compensated", "carryForward", "sep"]) {
    assertNotScope(tokenize(`v = ${w};`).tokens, w, "keyword", `bare-${w}`);
  }
  const dotGroup = tokenize(".(a, b) = p;\n.{ k, v } = r;").tokens;
  const exposeDots = dotGroup.filter((t) => t.text === "." && hasScope(t.scopeNode, "punctuation.accessor.expose.zed"));
  if (exposeDots.length !== 2) throw new Error(`expected 2 group expose dots, got ${exposeDots.length}`);
}

function verifyKeywordsAndCorpus() {
  const reserved36 = [
    "as", "asc", "break", "desc", "div", "else", "emit", "false", "for",
    "grammar", "if", "import", "in", "initial", "interface", "into", "is",
    "law", "local", "loop", "match", "matching", "mod", "not",
    "proof", "return", "struct", "test", "this", "true", "type", "unordered",
    "until", "while", "with", "without",
  ];
  for (const kw of reserved36) {
    const tok = tokenize(` ${kw} `).tokens.find((t) => t.text === kw);
    const ok =
      tok &&
      (hasScope(tok.scopeNode, "keyword") ||
        hasScope(tok.scopeNode, "storage.modifier") ||
        hasScope(tok.scopeNode, "constant.language.boolean.zed") ||
        hasScope(tok.scopeNode, "variable.language.this.zed"));
    if (!ok) throw new Error(`reserved keyword ${kw} missing keyword scope`);
    const primed = tokenize(` ${kw}' `).tokens.find((t) => t.text === kw);
    if (!primed || !hasScope(primed.scopeNode, "variable.other.primed.zed")) {
      throw new Error(`primed keyword ${kw}' must be primed var`);
    }
  }
  const walk = (dir, out = []) => {
    for (const ent of fs.readdirSync(dir, { withFileTypes: true })) {
      const full = path.join(dir, ent.name);
      if (ent.isDirectory()) walk(full, out);
      else if (ent.name.endsWith(".zed")) out.push(full);
    }
    return out;
  };
  const corpusFiles = walk(path.join(repoRoot, "zed", "corpus")).sort();
  if (corpusFiles.length < 30) throw new Error(`expected >= 30 corpus files, found ${corpusFiles.length}`);
  let totalTokens = 0;
  for (const file of corpusFiles) {
    const rel = path.relative(repoRoot, file);
    const { tokens, finalStackDepth } = tokenize(fs.readFileSync(file, "utf8"));
    if (finalStackDepth !== 1) throw new Error(`unbalanced EOF stack (${finalStackDepth}) in ${rel}`);
    assertAllNonWsScoped(tokens, rel);
    totalTokens += tokens.length;
  }
  return { corpusCount: corpusFiles.length, totalTokens };
}

function measureBestMs(fn, reps = 9) {
  fn();
  fn();
  fn();
  let best = Infinity;
  for (let i = 0; i < reps; i++) {
    const t0 = performance.now();
    fn();
    best = Math.min(best, performance.now() - t0);
  }
  return best;
}

function verifyRealGrammarScaling() {
  const workloads = [
    ["single_line_member_chain", (n) => ".foo ".repeat(n), 500],
    ["single_line_nested_comments", (n) => "/* ".repeat(n) + "mid " + "*/ ".repeat(n), 500],
    [
      "multi_line_post_r9_module",
      (n) =>
        Array.from(
          { length: n },
          (_, i) => `/// fn ${i}\nf_${i}(xs: Seq(f64)) -> int { .a = xs?.get(0); a' = a + 0.1r; if a > 0 { a } else { 0 } }\n`
        ).join(""),
      64,
    ],
    ["adversarial_type_prime", (n) => "A" + "a".repeat(n) + "'", 1000],
  ];
  const ratios = [];
  for (const [name, gen, smallN] of workloads) {
    const s1 = gen(smallN);
    const s8 = gen(smallN * 8);
    regexExecCounter = 0;
    tokenize(s1);
    const exec1 = Math.max(1, regexExecCounter);
    regexExecCounter = 0;
    tokenize(s8);
    const exec8 = regexExecCounter;
    const execRatio = exec8 / exec1;
    if (execRatio > 9.0) {
      throw new Error(`real-grammar regex exec scaling failure [${name}]: ${exec1} -> ${exec8} (${execRatio.toFixed(2)}x)`);
    }
    const t8 = measureBestMs(() => tokenize(s8));
    const t1 = Math.max(0.05, measureBestMs(() => tokenize(s1)));
    const ratio = t8 / t1;
    if (ratio >= 32.0 && t8 > 25.0) {
      throw new Error(`real-grammar wall scaling failure [${name}]: ${t1.toFixed(2)}ms -> ${t8.toFixed(2)}ms (${ratio.toFixed(2)}x)`);
    }
    ratios.push(`${name}=exec:${execRatio.toFixed(2)}x,wall:${ratio.toFixed(2)}x`);
  }
  return ratios.join(" ");
}

function verifyManifestAndBranding() {
  const pkg = JSON.parse(fs.readFileSync(path.join(here, "package.json"), "utf8"));
  if (pkg.publisher !== "zedpl") {
    throw new Error(`expected publisher "zedpl", got ${JSON.stringify(pkg.publisher)}`);
  }
  const exts = pkg.contributes?.languages?.[0]?.extensions ?? [];
  for (const ext of [".zed", ".znb", ".zmd"]) {
    if (!exts.includes(ext)) throw new Error(`package.json missing extension ${ext}`);
  }
  for (const name of ["zed.tmLanguage.json", "language-configuration.json", "package.json", "README.md"]) {
    const raw = fs.readFileSync(path.join(here, name), "utf8");
    if (new RegExp("zed" + "lang", "i").test(raw)) throw new Error(`deprecated branding in editors/textmate/${name}`);
  }
}

verifyManifestAndBranding();
verifyCoreConstructs();
verifyMemberAndRangeAccess();
const { corpusCount, totalTokens } = verifyKeywordsAndCorpus();
const scaleSummary = verifyRealGrammarScaling();
console.log(
  `TEXTMATE_NODE_VERIFY_OK corpus_files=${corpusCount} total_tokens=${totalTokens} unscoped=0 scaling=[${scaleSummary}]`
);
