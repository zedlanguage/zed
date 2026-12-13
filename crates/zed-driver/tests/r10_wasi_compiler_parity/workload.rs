//! Multi-module pure-Zed selfhost compiler workload (lexer + parser/checker +
//! emitter) and real `zed/selfhost/` source loader for `r10_wasi_compiler_parity`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_driver::{
    DiagFormat, PackageConfig, SyntaxMode, link_workspace_to_source, load_workspace_from_file,
    render_diagnostics,
};

pub type TestRes<T = ()> = Result<T, Box<dyn Error>>;

const PKG_MANIFEST: &str =
    "version = \"0.1.0\";\ncompiler = \"0.1.0\";\ngrants = \"driver: stdio;\";\n";

const MOD_LEXER: &str = r#"
mix_fnv(h: int, v: int) -> int = bitAnd(bitXor(h, bitAnd(v, 4294967295)) * 16777619, 4294967295);
is_alpha(b: int) -> bool = (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95;
is_digit(b: int) -> bool = b >= 48 && b <= 57;
is_ws(b: int) -> bool = b == 32 || b == 10 || b == 13 || b == 9;
lex_scan(src: Utf8String, seed: int) -> (int, int, int) {
  n = src.byte_len;
  st = loop {
    initial .i = 0; initial .toks = 0; initial .lines = 1; initial .h = seed;
    while i < n;
    b = src.byte_at(i) else #outOfBounds -> 0;
    b1 = if i + 1 < n then (src.byte_at(i + 1) else #outOfBounds -> 0) else 0;
    if is_ws(b) { lines' = if b == 10 then lines + 1 else lines; i' = i + 1; }
    else if b == 47 && b1 == 47 {
      i' = loop { initial .p = i + 2; while p < n && (src.byte_at(p) else #outOfBounds -> 0) != 10; p' = p + 1; }.p;
    } else if b == 34 {
      s = loop {
        initial .p = i + 1; initial .esc = 0; initial .sh = 2166136261;
        while p < n && (esc == 1 || (src.byte_at(p) else #outOfBounds -> 0) != 34);
        cb = src.byte_at(p) else #outOfBounds -> 0;
        esc' = if esc == 0 && cb == 92 then 1 else 0; sh' = mix_fnv(sh, cb); p' = p + 1;
      };
      i' = if s.p < n then s.p + 1 else n; toks' = toks + 1; h' = mix_fnv(mix_fnv(h, 3), s.sh);
    } else if is_alpha(b) {
      id = loop {
        initial .p = i; initial .wh = 2166136261;
        while p < n && (is_alpha(src.byte_at(p) else #outOfBounds -> 0) || is_digit(src.byte_at(p) else #outOfBounds -> 0));
        wh' = mix_fnv(wh, src.byte_at(p) else #outOfBounds -> 0); p' = p + 1;
      };
      i' = id.p; toks' = toks + 1; h' = mix_fnv(mix_fnv(h, 2), id.wh);
    } else if is_digit(b) {
      num = loop {
        initial .p = i; initial .acc = 0;
        while p < n && (is_digit(src.byte_at(p) else #outOfBounds -> 0) || (src.byte_at(p) else #outOfBounds -> 0) == 95);
        cb = src.byte_at(p) else #outOfBounds -> 0;
        acc' = if is_digit(cb) then bitAnd(acc * 10 + (cb - 48), 4294967295) else acc; p' = p + 1;
      };
      i' = num.p; toks' = toks + 1; h' = mix_fnv(mix_fnv(h, 1), num.acc);
    } else {
      two = (b == 45 && b1 == 62) || (b == 61 && b1 == 61) || (b == 33 && b1 == 61) || (b == 43 && b1 == 43);
      i' = i + (if two then 2 else 1); toks' = toks + 1; h' = mix_fnv(h, b * 257 + (if two then b1 else 0));
    };
  };
  (st.toks, st.lines, st.h)
}
"#;

const MOD_PARSER_CHECKER: &str = r#"
import lexer.{mix_fnv};
parse_and_check(src: Utf8String, seed: int) -> (int, int, int, int) {
  n = src.byte_len;
  st = loop i {
    initial .brace = 0; initial .paren = 0; initial .bracket = 0;
    initial .decls = 0; initial .arrows = 0; initial .in_str = 0; initial .esc = 0; initial .chk = seed;
    while i < n;
    b = src.byte_at(i) else #outOfBounds -> 0;
    b1 = if i + 1 < n then (src.byte_at(i + 1) else #outOfBounds -> 0) else 0;
    if in_str == 1 {
      in_str' = if esc == 0 && b == 34 then 0 else 1; esc' = if esc == 0 && b == 92 then 1 else 0;
    } else if b == 34 { in_str' = 1; esc' = 0; } else {
      nb = if b == 123 then brace + 1 else if b == 125 then brace - 1 else brace;
      np = if b == 40 then paren + 1 else if b == 41 then paren - 1 else paren;
      nk = if b == 91 then bracket + 1 else if b == 93 then bracket - 1 else bracket;
      is_arrow = b == 45 && b1 == 62;
      brace' = nb; paren' = np; bracket' = nk;
      arrows' = if is_arrow then arrows + 1 else arrows;
      decls' = if (b == 59 && nb == 0 && np == 0) || (b == 125 && nb == 0) then decls + 1 else decls;
      chk' = if is_arrow || b == 123 || b == 125 then mix_fnv(chk, nb * 31 + np * 7 + nk * 3 + b) else chk;
    };
  };
  (st.decls, st.arrows, if st.brace == 0 && st.paren == 0 && st.bracket == 0 then 1 else 0, st.chk)
}
"#;

const MOD_EMITTER: &str = r#"
import lexer.{lex_scan, mix_fnv};
import parser_checker.{parse_and_check};
parse_pos_int(s: Utf8String) -> int {
  n = s.byte_len;
  res = loop i { initial .acc = 0; while i < n; b = s.byte_at(i) else #outOfBounds -> 48; acc' = acc * 10 + (if b >= 48 && b <= 57 then b - 48 else 0); }.acc;
  if res > 0 then res else 1
}
digit_s(d: int) -> Utf8String = if d == 0 { "0" } else if d == 1 { "1" } else if d == 2 { "2" } else if d == 3 { "3" } else if d == 4 { "4" } else if d == 5 { "5" } else if d == 6 { "6" } else if d == 7 { "7" } else if d == 8 { "8" } else { "9" };
fmt_u64(v: int) -> Utf8String = if v == 0 { "0" } else { loop { initial .cur = v; initial .out = ""; while cur > 0; cur' = cur div 10; out' = digit_s(cur mod 10) ++ out; }.out };
compile_module_subset(src: Utf8String, seed: int) -> (int, int, int, int) {
  (toks, lines, lh) = lex_scan(src, seed);
  (decls, arrows, bal, ch) = parse_and_check(src, lh);
  (toks, decls, arrows + bal, mix_fnv(mix_fnv(ch, toks * 17 + decls * 13 + arrows * 7), lines + bal))
}
"#;

pub const DRIVER_PURE_MAIN: &str = r#"
import emitter.{compile_module_subset};
main() -> int {
  sample = "type Span = { lo: int, hi: int };\nspan_len(s: Span) -> int = s.hi - s.lo;\nmain() -> int = span_len(Span { lo: 2, hi: 44 });\n";
  (toks, decls, meta, ir_hash) = compile_module_subset(sample, 2166136261);
  bitAnd(ir_hash + toks * 31 + decls * 7 + meta, 4294967295)
}
"#;

pub const DRIVER_CLI_MAIN: &str = r#"
import emitter.{compile_module_subset, fmt_u64, parse_pos_int};
main(m: MainArgs) -> int {
  rounds = parse_pos_int(m.args[1] else #outOfBounds -> "1");
  argc = m.args.len;
  st = loop r {
    initial .toks = 0; initial .decls = 0; initial .meta = 0; initial .ir = 2166136261;
    while r < rounds;
    inner = loop idx {
      initial .t = toks; initial .d = decls; initial .k = meta; initial .h = ir;
      while idx + 2 < argc;
      (mt, md, mk, mh) = compile_module_subset(m.args[idx + 2] else #outOfBounds -> "", h);
      t' = t + mt; d' = d + md; k' = k + mk; h' = mh;
    };
    toks' = inner.t; decls' = inner.d; meta' = inner.k; ir' = inner.h;
  };
  m.stdout <- "toks=" ++ fmt_u64(st.toks) ++ " decls=" ++ fmt_u64(st.decls)
    ++ " meta=" ++ fmt_u64(st.meta) ++ " ir=" ++ fmt_u64(st.ir) ++ "\n";
  0
}
"#;

pub fn load_selfhost_inputs() -> TestRes<(Vec<String>, usize)> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..");
    let rels = [
        "zed/selfhost/span/types.zed",
        "zed/selfhost/span/utf8.zed",
        "zed/selfhost/hash/digest.zed",
        "zed/selfhost/hash/domain.zed",
        "zed/selfhost/intern/error.zed",
        "zed/selfhost/intern/rolling.zed",
        "zed/selfhost/ds/bitset.zed",
        "zed/selfhost/stage1_driver/fmt.zed",
        "zed/selfhost/stage1_driver/classify.zed",
        "zed/backend/abi/spec.zed",
    ];
    let mut sources = Vec::with_capacity(rels.len());
    let mut total_bytes = 0usize;
    for rel in rels {
        let text = fs::read_to_string(root.join(rel))?;
        total_bytes += text.len();
        sources.push(text);
    }
    Ok((sources, total_bytes))
}

pub fn link_multi_module_workload(tmp: &Path, driver_src: &str) -> TestRes<String> {
    for (name, body) in [
        ("zed.manifest", PKG_MANIFEST),
        ("lexer.zed", MOD_LEXER),
        ("parser_checker.zed", MOD_PARSER_CHECKER),
        ("emitter.zed", MOD_EMITTER),
        ("driver.zed", driver_src),
    ] {
        fs::write(tmp.join(name), body)?;
    }
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&tmp.join("driver.zed"), &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}
