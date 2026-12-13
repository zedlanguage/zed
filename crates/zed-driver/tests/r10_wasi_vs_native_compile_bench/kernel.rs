//! Pure-Zed streaming compiler kernel sources and real `zed/selfhost/` + optional
//! `zed/tests/` multi-module workload discovery.

#![forbid(unsafe_code)]

use std::fs;
use std::path::{Path, PathBuf};

use super::artifacts::BenchRes;

/// Pure-Zed streaming compiler frontend & IR digest kernel shared verbatim across
/// the 4-way differential parity harness and the native-vs-WASI CLI benchmark.
///
/// Performs single-pass lexical scanning (comments, string literals with escapes,
/// numeric literals, identifier/keyword hashing, two-char operators, and balanced
/// `{ } ( ) [ ]` checking) plus 32-bit FNV-1a token-stream IR digest folding in
/// strict `O(n)` time and `O(1)` working memory on both native AOT and Wasm32 WASI.
pub const KERNEL_CORE_SRC: &str = r#"
mix32(h: int, v: int) -> int = bitAnd(bitXor(h, bitAnd(v, 4294967295)) * 16777619, 4294967295);

is_ident_start(b: int) -> bool = (b >= 65 && b <= 90) || (b >= 97 && b <= 122) || b == 95;

is_ident_cont(b: int) -> bool = is_ident_start(b) || (b >= 48 && b <= 57);

is_digit(b: int) -> bool = b >= 48 && b <= 57;

is_space(b: int) -> bool = b == 32 || b == 10 || b == 13 || b == 9;

classify_kw(word_hash: int, len: int) -> int {
  if len == 2 && word_hash == 1030648528 { 1 }
  else if len == 4 && word_hash == 4007570545 { 2 }
  else if len == 4 && word_hash == 2069766135 { 3 }
  else if len == 5 && word_hash == 1806144835 { 4 }
  else if len == 6 && word_hash == 3241936647 { 5 }
  else { 0 }
}

compile_source_pass(src: Utf8String, init_hash: int) -> (int, int, int, int) {
  n = src.byte_len;
  st = loop {
    initial .i = 0;
    initial .tokens = 0;
    initial .blocks = 0;
    initial .decls = 0;
    initial .brace = 0;
    initial .paren = 0;
    initial .bracket = 0;
    initial .digest = init_hash;
    while i < n;
    b = src.byte_at(i) else #outOfBounds -> 0;
    b1 = if i + 1 < n then (src.byte_at(i + 1) else #outOfBounds -> 0) else 0;
    if is_space(b) {
      i' = i + 1;
    } else if b == 47 && b1 == 47 {
      end_c = loop {
        initial .p = i + 2;
        while p < n && (src.byte_at(p) else #outOfBounds -> 0) != 10;
        p' = p + 1;
      }.p;
      i' = end_c;
    } else if b == 34 {
      end_s = loop {
        initial .p = i + 1;
        initial .esc = 0;
        initial .sh = 2166136261;
        while p < n && (esc == 1 || (src.byte_at(p) else #outOfBounds -> 0) != 34);
        cb = src.byte_at(p) else #outOfBounds -> 0;
        esc' = if esc == 0 && cb == 92 then 1 else 0;
        sh' = mix32(sh, cb);
        p' = p + 1;
      };
      i' = if end_s.p < n then end_s.p + 1 else n;
      tokens' = tokens + 1;
      digest' = mix32(mix32(digest, 3), end_s.sh);
    } else if is_digit(b) {
      num = loop {
        initial .p = i;
        initial .acc = 0;
        while p < n && (is_digit(src.byte_at(p) else #outOfBounds -> 0)
          || (src.byte_at(p) else #outOfBounds -> 0) == 95
          || (src.byte_at(p) else #outOfBounds -> 0) == 120);
        cb = src.byte_at(p) else #outOfBounds -> 0;
        acc' = if is_digit(cb) then bitAnd(acc * 10 + (cb - 48), 4294967295) else acc;
        p' = p + 1;
      };
      i' = num.p;
      tokens' = tokens + 1;
      digest' = mix32(mix32(digest, 1), num.acc);
    } else if is_ident_start(b) {
      id = loop {
        initial .p = i;
        initial .wh = 2166136261;
        while p < n && is_ident_cont(src.byte_at(p) else #outOfBounds -> 0);
        cb = src.byte_at(p) else #outOfBounds -> 0;
        wh' = mix32(wh, cb);
        p' = p + 1;
      };
      kw = classify_kw(id.wh, id.p - i);
      i' = id.p;
      tokens' = tokens + 1;
      decls' = if brace == 0 && paren == 0 && kw == 0 then decls + 1 else decls;
      digest' = mix32(mix32(digest, 2 + kw), id.wh);
    } else {
      is_two = (b == 45 && b1 == 62) || (b == 61 && b1 == 61) || (b == 33 && b1 == 61)
        || (b == 60 && b1 == 61) || (b == 62 && b1 == 61) || (b == 38 && b1 == 38)
        || (b == 124 && b1 == 124) || (b == 43 && b1 == 43) || (b == 60 && b1 == 45);
      step = if is_two then 2 else 1;
      brace' = if b == 123 then brace + 1 else if b == 125 then brace - 1 else brace;
      paren' = if b == 40 then paren + 1 else if b == 41 then paren - 1 else paren;
      bracket' = if b == 91 then bracket + 1 else if b == 93 then bracket - 1 else bracket;
      blocks' = if b == 123 then blocks + 1 else blocks;
      i' = i + step;
      tokens' = tokens + 1;
      digest' = mix32(digest, b * 257 + (if is_two then b1 else 0) + brace * 17);
    };
  };
  balanced = if st.brace == 0 && st.paren == 0 && st.bracket == 0 then 1 else 0;
  (st.tokens, st.blocks, st.decls + balanced, st.digest)
}

parse_pos_int(s: Utf8String) -> int {
  n = s.byte_len;
  res = loop i {
    initial .acc = 0;
    while i < n;
    b = s.byte_at(i) else #outOfBounds -> 48;
    d = if b >= 48 && b <= 57 then b - 48 else 0;
    acc' = acc * 10 + d;
  }.acc;
  if res > 0 then res else 1
}

digit_str(d: int) -> Utf8String {
  if d == 0 { "0" } else if d == 1 { "1" } else if d == 2 { "2" } else if d == 3 { "3" }
  else if d == 4 { "4" } else if d == 5 { "5" } else if d == 6 { "6" } else if d == 7 { "7" }
  else if d == 8 { "8" } else { "9" }
}

int_to_dec(v: int) -> Utf8String {
  if v == 0 { "0" } else {
    loop {
      initial .cur = v;
      initial .out = "";
      while cur > 0;
      d = cur mod 10;
      cur' = cur div 10;
      out' = digit_str(d) ++ out;
    }.out
  }
}
"#;

/// Parity driver wrapping `KERNEL_CORE_SRC` with a pure `main() -> int` entry.
pub fn parity_kernel_source() -> String {
    format!(
        "{KERNEL_CORE_SRC}\n\
main() -> int {{\n\
  sample = \"// compiler kernel fixture\\ntype Nibble = int[0..=15];\\n\
    add_mix(a: int, b: int) -> int {{ x = a + b; if x > 10 {{ x * 2 }} else {{ x + 1 }} }}\\n\
    main() -> int = add_mix(7, 8);\";\n\
  (toks, blks, decls, dig) = compile_source_pass(sample, 2166136261);\n\
  mix32(mix32(dig, toks * 31 + blks * 7 + decls), 42)\n\
}}\n"
    )
}

/// CLI driver wrapping `KERNEL_CORE_SRC` with `main(m: MainArgs) -> int`.
///
/// Invocation: `<bin> <rounds> <src_mod_0> <src_mod_1> ...`
pub fn cli_kernel_source() -> String {
    format!(
        "{KERNEL_CORE_SRC}\n\
main(m: MainArgs) -> int {{\n\
  rounds = parse_pos_int(m.args[1] else #outOfBounds -> \"1\");\n\
  argc = m.args.len;\n\
  st = loop r {{\n\
    initial .toks = 0;\n\
    initial .blks = 0;\n\
    initial .decls = 0;\n\
    initial .dig = 2166136261;\n\
    while r < rounds;\n\
    inner = loop idx {{\n\
      initial .it = toks;\n\
      initial .ib = blks;\n\
      initial .id = decls;\n\
      initial .ih = dig;\n\
      while idx + 2 < argc;\n\
      src = m.args[idx + 2] else #outOfBounds -> \"\";\n\
      (t, b, d, h) = compile_source_pass(src, ih);\n\
      it' = it + t;\n\
      ib' = ib + b;\n\
      id' = id + d;\n\
      ih' = h;\n\
    }};\n\
    toks' = inner.it;\n\
    blks' = inner.ib;\n\
    decls' = inner.id;\n\
    dig' = inner.ih;\n\
  }};\n\
  line = \"tokens=\" ++ int_to_dec(st.toks)\n\
    ++ \" blocks=\" ++ int_to_dec(st.blks)\n\
    ++ \" decls=\" ++ int_to_dec(st.decls)\n\
    ++ \" digest=\" ++ int_to_dec(st.dig) ++ \"\\n\";\n\
  m.stdout <- line;\n\
  0\n\
}}\n"
    )
}

/// Real repository workload discovered from `zed/selfhost/` (and `zed/tests/` when present).
pub struct RealWorkload {
    pub label: String,
    pub sources: Vec<String>,
    pub total_bytes: usize,
    pub selfhost_count: usize,
    pub zed_tests_count: usize,
}

pub fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn collect_zed_files(dir: &Path, limit: usize) -> BenchRes<Vec<PathBuf>> {
    if !dir.is_dir() {
        return Ok(Vec::new());
    }
    let mut stack = vec![dir.to_path_buf()];
    let mut files = Vec::new();
    while let Some(cur) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&cur)?
            .filter_map(|e| e.ok().map(|x| x.path()))
            .collect();
        entries.sort();
        for p in entries {
            if p.is_dir() {
                stack.push(p);
            } else if p.extension().is_some_and(|e| e == "zed") {
                files.push(p);
            }
        }
    }
    files.sort();
    files.truncate(limit);
    Ok(files)
}

/// Loads real compiler sources from `zed/selfhost/` plus optional `zed/tests/` suites.
pub fn discover_real_workloads() -> BenchRes<RealWorkload> {
    let root = repo_root();
    let mut paths = Vec::new();
    for rel in [
        "zed/selfhost/span/types.zed",
        "zed/selfhost/span/utf8.zed",
        "zed/selfhost/hash/digest.zed",
        "zed/selfhost/hash/domain.zed",
        "zed/selfhost/intern/error.zed",
        "zed/selfhost/intern/rolling.zed",
        "zed/selfhost/ds/bitset.zed",
        "zed/backend/abi/spec.zed",
    ] {
        let p = root.join(rel);
        if p.is_file() {
            paths.push(p);
        }
    }
    let selfhost_count = paths.len();
    let zed_tests = collect_zed_files(&root.join("zed/tests"), 4)?;
    let zed_tests_count = zed_tests.len();
    paths.extend(zed_tests);
    if paths.len() < 4 {
        return Err("expected at least 4 real zed/selfhost compiler modules on disk".into());
    }
    let mut sources = Vec::with_capacity(paths.len());
    let mut total_bytes = 0usize;
    for p in &paths {
        let text = fs::read_to_string(p)?;
        total_bytes += text.len();
        sources.push(text);
    }
    Ok(RealWorkload {
        label: format!(
            "{} selfhost + {} zed/tests modules ({} B)",
            selfhost_count, zed_tests_count, total_bytes
        ),
        sources,
        total_bytes,
        selfhost_count,
        zed_tests_count,
    })
}
