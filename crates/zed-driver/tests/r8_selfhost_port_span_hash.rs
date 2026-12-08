//! Comprehensive differential parity, `CanonFmt` (`SyntaxMode::DotAssign`), typecheck,
//! and 4-way `< 1 MB` stripped AOT ELF verification suite for the pure-Zed Layer-0
//! self-hosted ports of `crates/zed-span` (`zed/selfhost/span/**`) and `crates/zed-hash`
//! (`zed/selfhost/hash/**`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hash::{BuildHasher, Hasher as StdHasher};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, SyntaxMode, build_aot, compile_source_with_mode,
    compile_workspace_file, inspect_elf64, kernel_to_word, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, run_jit, verify_differential_with_mode,
    word_to_kernel,
};
use zed_hash::{
    DetBuildHasher, DetHasher, Digest, DigestParseError, Domain, FastHashMap, FastHashSet, Hasher,
    SplitMix64, fnv1a_64,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::{
    BytePos, FileId, LineCol, LineIndex, SourceMap, Span, SpanError, ceil_char_boundary,
    floor_char_boundary, normalize_newlines,
};
use zed_syntax::{
    check_modules_structurally_equal_with_mode, format_source_canonical_with_mode,
    parse_module_with_mode,
};

type TestRes = Result<(), Box<dyn Error>>;

const SPAN_FILES: [&str; 7] = [
    "zed/selfhost/span/types.zed",
    "zed/selfhost/span/utf8.zed",
    "zed/selfhost/span/line_index.zed",
    "zed/selfhost/span/source_file.zed",
    "zed/selfhost/span/source.zed",
    "zed/selfhost/span/lib.zed",
    "zed/selfhost/span/tests.zed",
];

const HASH_FILES: [&str; 12] = [
    "zed/selfhost/hash/error.zed",
    "zed/selfhost/hash/digest.zed",
    "zed/selfhost/hash/domain.zed",
    "zed/selfhost/hash/blake3_compress.zed",
    "zed/selfhost/hash/blake3.zed",
    "zed/selfhost/hash/hasher.zed",
    "zed/selfhost/hash/det.zed",
    "zed/selfhost/hash/fx.zed",
    "zed/selfhost/hash/fast_map.zed",
    "zed/selfhost/hash/util.zed",
    "zed/selfhost/hash/lib.zed",
    "zed/selfhost/hash/tests.zed",
];

const TEMP_MANIFEST: &str = "\
version = \"0.1.0\";\n\
compiler = \"0.1.0\";\n\
cprefix = \"selfhost\";\n\
options = \"bootstrap, deterministic\";\n";

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_port_span_hash_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn stage_selfhost_workspace(
    label: &str,
    entry_src: &str,
) -> Result<(TempDirGuard, PathBuf), Box<dyn Error>> {
    let tmp = TempDirGuard::new(label)?;
    fs::write(tmp.path().join("zed.manifest"), TEMP_MANIFEST)?;
    fs::create_dir_all(tmp.path().join("span"))?;
    fs::create_dir_all(tmp.path().join("hash"))?;
    for rel in SPAN_FILES.iter().chain(HASH_FILES.iter()) {
        let dst_rel = rel.strip_prefix("zed/selfhost/").ok_or("bad rel path")?;
        fs::copy(repo_root().join(rel), tmp.path().join(dst_rel))?;
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    Ok((tmp, entry))
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn link_staged_entry(label: &str, entry_src: &str) -> Result<String, Box<dyn Error>> {
    let (_tmp, entry) = stage_selfhost_workspace(label, entry_src)?;
    let ws = load_workspace_from_file(&entry, &dot_pkg_config())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

struct JitHarness {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHarness {
    fn compile(tag: &str, entry_src: &str) -> Result<Self, Box<dyn Error>> {
        let linked = link_staged_entry(tag, entry_src)?;
        let unit = compile_source_with_mode(
            tag,
            &linked,
            CompileConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.warning_count() == 0,
            "[{tag}] compile errors/warnings:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call(&self, fn_name: &str, args: &[Value]) -> Result<Value, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing JIT symbol `{fn_name}`"))?;
        let mut ctx = RtContext::default();
        let mut owned: Vec<OwnedWord> = Vec::with_capacity(args.len());
        for arg in args {
            owned.push(kernel_to_word(&mut ctx, arg)?);
        }
        let refs: Vec<&OwnedWord> = owned.iter().collect();
        let out = self.jit.call_by_name_owned(sym, &mut ctx, &refs)?;
        let val = word_to_kernel(&ctx, out.as_ref(&ctx.heap)?)?;
        ctx.heap.release(out).map_err(|e| format!("{e:?}"))?;
        for w in owned {
            ctx.heap.release(w).map_err(|e| format!("{e:?}"))?;
        }
        assert_eq!(ctx.heap.live_objects(), 0, "[{fn_name}] leaked RtHeap");
        Ok(val)
    }
}

fn expect_str(val: &Value) -> Result<&str, Box<dyn Error>> {
    match val {
        Value::Str(s) => Ok(s.as_str()),
        other => Err(format!("expected Str, got {other:?}").into()),
    }
}

fn expect_i64(val: &Value) -> Result<i64, Box<dyn Error>> {
    match val {
        Value::Int(n) => Ok(n.to_i64().ok_or("int out of i64 range")?),
        other => Err(format!("expected Int, got {other:?}").into()),
    }
}

fn expect_u64(val: &Value) -> Result<u64, Box<dyn Error>> {
    match val {
        Value::Int(n) => Ok(n.to_u64().ok_or("int out of u64 range")?),
        other => Err(format!("expected Int, got {other:?}").into()),
    }
}

fn expect_ints(val: &Value) -> Result<Vec<i64>, Box<dyn Error>> {
    match val {
        Value::Tuple(items) => items.iter().map(expect_i64).collect(),
        other => Err(format!("expected Tuple/Array, got {other:?}").into()),
    }
}

fn expect_u64s(val: &Value) -> Result<Vec<u64>, Box<dyn Error>> {
    match val {
        Value::Tuple(items) => items.iter().map(expect_u64).collect(),
        other => Err(format!("expected Tuple/Array, got {other:?}").into()),
    }
}

fn audit_stripped_elf(tag: &str, elf_bytes: &[u8]) -> TestRes {
    let audit = check_standalone_elf(
        elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(
        audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= 1 MB",
        audit.total_bytes
    );
    assert_eq!(audit.debug_bytes, 0, "[{tag}] retained debug bytes");
    assert!(
        extract_elf_rpaths(elf_bytes)?.is_empty(),
        "[{tag}] unexpected RPATH/RUNPATH"
    );
    let info = inspect_elf64(elf_bytes)?;
    for sym in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.to_ascii_lowercase().contains(&bad.to_ascii_lowercase()),
                "[{tag}] disallowed compiler symbol `{sym}` matched `{bad}`"
            );
        }
    }
    Ok(())
}

#[test]
fn selfhost_span_hash_parse_canon_fmt_typecheck_and_hygiene() -> TestRes {
    let all_files: Vec<&str> = SPAN_FILES
        .iter()
        .chain(HASH_FILES.iter())
        .copied()
        .collect();
    assert_eq!(all_files.len(), 19);

    for (idx, rel) in all_files.iter().enumerate() {
        let src = fs::read_to_string(repo_root().join(rel))?;
        let loc = src.lines().count();
        assert!(loc <= 500, "{rel} exceeds 500 LOC ({loc})");
        for (lno, line) in src.lines().enumerate() {
            let cols = line.chars().count();
            assert!(cols <= 110, "{rel}:{} exceeds 110 cols ({cols})", lno + 1);
            assert!(
                !line.contains("positional"),
                "{rel}:{} contains banned `positional` keyword",
                lno + 1
            );
        }
        assert!(!src.contains("TODO"), "{rel} contains TODO");
        assert!(!src.contains("FIXME"), "{rel} contains FIXME");

        // Parse cleanly in `SyntaxMode::DotAssign`.
        let mut i1 = Interner::new();
        let p1 = parse_module_with_mode(FileId(idx as u32), &src, &mut i1, SyntaxMode::DotAssign);
        assert!(p1.errors.is_empty(), "{rel} parse errors: {:?}", p1.errors);

        // Canonical format check: 0 drift, idempotent, AST-preserving.
        let fmt1 =
            format_source_canonical_with_mode(FileId(idx as u32), &src, SyntaxMode::DotAssign)
                .map_err(|e| format!("{rel} CanonFmt failed: {e:?}"))?;
        let fmt2 = format_source_canonical_with_mode(
            FileId(idx as u32),
            &fmt1.formatted,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("{rel} CanonFmt re-run failed: {e:?}"))?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "{rel} CanonFmt not idempotent"
        );
        assert!(
            !fmt1.changed && fmt1.formatted == src,
            "{rel} has CanonFmt drift in SyntaxMode::DotAssign"
        );
        let mut i2 = Interner::new();
        let p2 = parse_module_with_mode(
            FileId(idx as u32),
            &fmt1.formatted,
            &mut i2,
            SyntaxMode::DotAssign,
        );
        assert!(p2.errors.is_empty(), "{rel} reparse errors");
        check_modules_structurally_equal_with_mode(
            &p1.arena,
            &i1,
            &p1.top_decls,
            &p2.arena,
            &i2,
            &p2.top_decls,
            SyntaxMode::DotAssign,
        )
        .map_err(|e| format!("{rel} CanonFmt altered AST: {e}"))?;
    }

    // Typecheck the full combined workspace with 0 errors and 0 warnings.
    let entry_src = "\
//! Workspace typecheck entry for `span` and `hash`.
import hash.lib.{hash_facade_smoke};
import hash.tests.{hash_run_all_tests};
import span.lib.{span_facade_smoke};
import span.tests.{span_run_all_tests};

/// Entry checking both crates.
main() -> int = span_facade_smoke() + span_run_all_tests() + hash_facade_smoke() + hash_run_all_tests();
";
    let (_tmp, entry) = stage_selfhost_workspace("ws_check", entry_src)?;
    let cw = compile_workspace_file(&entry, dot_pkg_config())?;
    assert!(
        !cw.has_errors() && cw.diagnostics.warning_count() == 0,
        "workspace errors/warnings:\n{}",
        cw.render_diagnostics(DiagFormat::Plain)
    );
    let unit = cw.require_compiled()?;
    assert!(unit.metrics().max_check_executions <= 1);
    Ok(())
}

#[test]
fn differential_parity_rust_zed_span_vs_pure_zed() -> TestRes {
    let driver = r#"
//! Differential probe driver for `zed/selfhost/span/`.
import span.line_index.{line_index_new};
import span.source.{source_map_new};
import span.types.{byte_pos_new, file_id_new, file_id_synthetic, span_error_display, span_len, span_new, span_raw, span_synthetic};
import span.utf8.{ceil_char_boundary, floor_char_boundary, normalize_newlines};

/// Queries line_count, line_col, line_col_byte, and line_col_utf16 across `0..=src.byte_len + 2`.
probe_line_index(src: Utf8String) -> [int] {
  idx = line_index_new(src);
  n = src.byte_len;
  base: [int] = [idx.line_count, idx.text_len];
  loop off {
    initial .out = base;
    while off <= n + 2;
    lc = idx.line_col(byte_pos_new(off));
    lb = idx.line_col_byte(byte_pos_new(off));
    lu = idx.line_col_utf16(src, byte_pos_new(off));
    out' = out.push(lc.line).push(lc.col).push(lb.line).push(lb.col).push(lu.line).push(lu.col);
  }.out
}

/// Queries `line_text(1..=line_count)` joined with `|`, plus normalized newlines and char boundaries.
probe_text_ops(src: Utf8String, q_idx: int) -> (Utf8String, Utf8String, int, int) {
  idx = line_index_new(src);
  lines_out = loop i {
    initial .acc = "";
    while i < idx.line_count;
    rng = idx.line_byte_range(src, i + 1);
    part = match rng {
      #none -> "<none>",
      (s, e) -> str_from_bytes(src.bytes().slice(s, e)) else #badEncoding -> "<bad>",
    };
    acc' = if i == 0 then part else acc ++ "|" ++ part;
  }.acc;
  (lines_out, normalize_newlines(src), floor_char_boundary(src, q_idx), ceil_char_boundary(src, q_idx))
}

/// Queries multi-file `SourceMap` slicing, clamped slicing, span merge, and error formatting.
probe_source_map(a_src: Utf8String, b_src: Utf8String, s: int, e: int) -> (Utf8String, Utf8String, Utf8String, int, Utf8String, Utf8String) {
  m0 = source_map_new();
  (m1, f0) = match m0.add_file("a.zed", a_src) {
    #fileTooLarge(_, _) -> (m0, file_id_synthetic()),
    #tooManyFiles -> (m0, file_id_synthetic()),
    p -> p,
  };
  (m2, f1) = match m1.add_file_raw("b.zed", b_src) {
    #fileTooLarge(_, _) -> (m1, file_id_synthetic()),
    #tooManyFiles -> (m1, file_id_synthetic()),
    p -> p,
  };
  sp = span_raw(f0, byte_pos_new(s), byte_pos_new(e));
  exact = m2.slice_span(sp) else #none -> "<NONE>";
  clamped = m2.slice_clamped(sp);
  m_sp = span_new(f0, byte_pos_new(2), byte_pos_new(5)).merge(span_new(f0, byte_pos_new(4), byte_pos_new(9)));
  lc_str = (m2.line_col(f1, byte_pos_new(s)) else #none -> idx_zero()).to_string;
  err1 = span_error_display(#fileTooLarge(name: "huge.zed", len: 5000000000));
  err2 = span_error_display(#tooManyFiles);
  _ = span_synthetic();
  _ = file_id_new(0);
  (exact, clamped, lc_str, span_len(m_sp), err1, err2)
}

/// Checks `line_byte_range` returns `#none` when endpoints split a UTF-8 scalar in mismatched `source`.
probe_mismatched_line_byte_range(idx_src: Utf8String, query_src: Utf8String, line: int) -> int {
  match line_index_new(idx_src).line_byte_range(query_src, line) {
    #none -> -1,
    (s, e) -> s * 1000 + e,
  }
}

/// Checks `SourceFile` cached-`raw_bytes` UTF-16 & `line_text` parity against standalone `LineIndex`.
probe_source_file_cached(src: Utf8String, off: int, line: int) -> (int, int, Utf8String) {
  m0 = source_map_new();
  (m1, fid) = match m0.add_file("cached.zed", src) {
    #fileTooLarge(_, _) -> (m0, file_id_synthetic()),
    #tooManyFiles -> (m0, file_id_synthetic()),
    p -> p,
  };
  lu = m1.line_col_utf16(fid, byte_pos_new(off)) else #none -> idx_zero();
  lt = m1.line_text(fid, line) else #none -> "<NONE>";
  (lu.line, lu.col, lt)
}

local idx_zero() = line_index_new("").line_col(byte_pos_new(0));

main() -> int = 0;
"#;
    let j = JitHarness::compile("diff_span", driver)?;

    let corpus = [
        String::new(),
        "alpha\nbeta\r\ngamma".to_owned(),
        "αβ漢😀\naλ".to_owned(),
        "a\r\nb\rc\r\n".to_owned(),
        "a".repeat(127) + "\r\nb",
        "a".repeat(128) + "\r\nb",
        "x".repeat(126) + "😀αβ\r\n" + &"λ漢".repeat(70) + "\r" + &"z".repeat(128) + "\r\n",
    ];

    for src in &corpus {
        let rust_idx = LineIndex::new(src);
        let zed_res = expect_ints(&j.call("probe_line_index", &[Value::Str(src.clone())])?)?;
        assert_eq!(zed_res[0], rust_idx.line_count() as i64);
        assert_eq!(zed_res[1], i64::from(rust_idx.text_len()));
        for off in 0..=(src.len() + 2) {
            let base = 2 + off * 6;
            let bp = BytePos(off as u32);
            let r_lc = rust_idx.line_col(bp);
            let r_lb = rust_idx.line_col_byte(bp);
            // Independent Rust UTF-16 column reference.
            let snapped = floor_char_boundary(src, off.min(src.len()));
            let r_ls = rust_idx.line_start(r_lc.line).map_or(0, BytePos::as_usize);
            let r_u16_col = src[r_ls..snapped].encode_utf16().count() as u32 + 1;
            assert_eq!(
                (zed_res[base], zed_res[base + 1]),
                (i64::from(r_lc.line), i64::from(r_lc.col)),
                "line_col mismatch at off={off} for len={}",
                src.len()
            );
            assert_eq!(
                (zed_res[base + 2], zed_res[base + 3]),
                (i64::from(r_lb.line), i64::from(r_lb.col)),
                "line_col_byte mismatch at off={off}"
            );
            assert_eq!(
                (zed_res[base + 4], zed_res[base + 5]),
                (i64::from(r_lc.line), i64::from(r_u16_col)),
                "line_col_utf16 mismatch at off={off}"
            );
        }

        for q in [0usize, 1, 2, 5, 10, 128, src.len() + 5] {
            let v = j.call(
                "probe_text_ops",
                &[Value::Str(src.clone()), Value::Int(Int::from(q as i64))],
            )?;
            let Value::Tuple(parts) = &v else {
                return Err("expected 4-tuple".into());
            };
            let mut rust_lines = Vec::new();
            for ln in 1..=(rust_idx.line_count() as u32) {
                let (s, e) = rust_idx
                    .line_byte_range(src, ln)
                    .ok_or("missing line_byte_range")?;
                rust_lines.push(&src[s..e]);
            }
            assert_eq!(expect_str(&parts[0])?, rust_lines.join("|"));
            assert_eq!(expect_str(&parts[1])?, normalize_newlines(src).as_ref());
            assert_eq!(expect_i64(&parts[2])?, floor_char_boundary(src, q) as i64);
            assert_eq!(expect_i64(&parts[3])?, ceil_char_boundary(src, q) as i64);
        }
    }

    // Multi-file SourceMap slicing, mid-UTF-8 clamping, past-EOF, inverted spans, and errors.
    let a_src = "let α = 😀;\nnext";
    let b_src = "p\r\nq\rr";
    let mut rust_map = SourceMap::new();
    let f0 = rust_map.add_file("a.zed", a_src)?;
    let f1 = rust_map.add_file_raw("b.zed", b_src)?;
    for (s, e) in [(4u32, 6u32), (10, 12), (15, 999), (8, 2), (0, 0)] {
        let v = j.call(
            "probe_source_map",
            &[
                Value::Str(a_src.to_owned()),
                Value::Str(b_src.to_owned()),
                Value::Int(Int::from(i64::from(s))),
                Value::Int(Int::from(i64::from(e))),
            ],
        )?;
        let Value::Tuple(parts) = &v else {
            return Err("expected 6-tuple".into());
        };
        let sp = Span {
            file: f0,
            start: BytePos(s),
            end: BytePos(e),
        };
        let want_exact = rust_map.slice(sp).unwrap_or("<NONE>");
        let want_clamped = rust_map.slice_clamped(sp);
        let want_lc = rust_map
            .line_col(f1, BytePos(s))
            .unwrap_or(LineCol { line: 1, col: 1 })
            .to_string();
        let want_err1 = SpanError::FileTooLarge {
            name: "huge.zed".to_owned(),
            len: 5_000_000_000,
        }
        .to_string();
        let want_err2 = SpanError::TooManyFiles.to_string();
        assert_eq!(expect_str(&parts[0])?, want_exact);
        assert_eq!(expect_str(&parts[1])?, want_clamped);
        assert_eq!(expect_str(&parts[2])?, want_lc);
        assert_eq!(expect_i64(&parts[3])?, 7);
        assert_eq!(expect_str(&parts[4])?, want_err1);
        assert_eq!(expect_str(&parts[5])?, want_err2);
    }
    // Regression checks for P1-1 (mid-scalar line_byte_range -> #none), P0-1 (multi-line CRLF Rope
    // normalize_newlines), and P0-2 (SourceFile cached raw_bytes line_col_utf16 + line_text).
    assert!(LineIndex::new("\na").line_byte_range("α", 1).is_none());
    let mis = expect_i64(&j.call(
        "probe_mismatched_line_byte_range",
        &[
            Value::Str("\na".to_owned()),
            Value::Str("α".to_owned()),
            Value::Int(Int::from(1i64)),
        ],
    )?)?;
    assert_eq!(
        mis, -1,
        "P1-1: mid-scalar line_byte_range must return #none"
    );

    let big_crlf = "row_α😀\r\nrow_β\r\r\n".repeat(120) + "tail_end";
    let v_crlf = j.call(
        "probe_text_ops",
        &[Value::Str(big_crlf.clone()), Value::Int(Int::from(5i64))],
    )?;
    let Value::Tuple(crlf_parts) = &v_crlf else {
        return Err("expected 4-tuple for CRLF probe".into());
    };
    assert_eq!(
        expect_str(&crlf_parts[1])?,
        normalize_newlines(&big_crlf).as_ref(),
        "P0-1: multi-line CRLF normalize_newlines parity mismatch"
    );

    let v_sf = j.call(
        "probe_source_file_cached",
        &[
            Value::Str(a_src.to_owned()),
            Value::Int(Int::from(14i64)),
            Value::Int(Int::from(1i64)),
        ],
    )?;
    let Value::Tuple(sf_parts) = &v_sf else {
        return Err("expected 3-tuple for cached SourceFile probe".into());
    };
    let want_u16 = a_src[..14].encode_utf16().count() as i64 + 1;
    assert_eq!(expect_i64(&sf_parts[0])?, 1);
    assert_eq!(expect_i64(&sf_parts[1])?, want_u16);
    assert_eq!(
        expect_str(&sf_parts[2])?,
        rust_map.line_text(f0, 1).unwrap_or("")
    );
    Ok(())
}

#[test]
fn differential_parity_rust_zed_hash_vs_pure_zed() -> TestRes {
    let driver = r#"
//! Differential probe driver for `zed/selfhost/hash/`.
import hash.blake3.{blake3_hash};
import hash.det.{det_build_hasher_with_seed, det_hasher_hash_one_seeded_str, det_hasher_hash_one_str, det_hasher_new, det_hasher_with_seed};
import hash.digest.{digest_from_bytes, digest_from_hex};
import hash.domain.{Domain};
import hash.error.{digest_parse_error_display, hash_int_to_dec};
import hash.fast_map.{fast_map_get, fast_map_insert, fast_map_new, fast_map_remove, fast_set_contains, fast_set_insert, fast_set_new, fast_set_remove};
import hash.hasher.{hasher_hash_bytes, hasher_hash_str, hasher_new, hasher_with_domain};
import hash.util.{fnv1a_64, splitmix64_new};

local dom_from_idx(idx: int) -> Domain = match idx {
  0 -> #source,
  1 -> #ast,
  2 -> #type,
  3 -> #value,
  4 -> #kernelTerm,
  5 -> #zir,
  6 -> #module,
  _ -> #cert,
};

local pattern_bytes(len: int) -> [int] = for i in 0..<len { i mod 251 };

probe_domain_pattern(dom_idx: int, len: int) -> (Utf8String, Utf8String, Utf8String) {
  dom = dom_from_idx(dom_idx);
  pat = pattern_bytes(len);
  d_typed = hasher_hash_bytes(dom, pat);
  d_custom = hasher_with_domain("custom.dom").write_bytes(pat).finish;
  d_raw = digest_from_bytes(blake3_hash(pat));
  (d_typed.to_hex, d_custom.to_hex, d_raw.to_hex)
}

probe_structured_all_prims() -> (Utf8String, Utf8String, Utf8String, Utf8String, Utf8String) {
  u128_max = bitOr(shl(0xFFFF_FFFF_FFFF_FFFF, 64), 0xFFFF_FFFF_FFFF_FFFF);
  i128_min = 0 - shl(1, 127);
  i64_min = -9223372036854775807 - 1;
  nested = hasher_hash_str(#module, "std.math");
  h = hasher_new(#cert)
    .write_tag(7).write_bool(true).write_bool(false).write_u8(255).write_u32(123456)
    .write_u64(0xFFFF_FFFF_FFFF_FFFF).write_i64(i64_min).write_u128(u128_max).write_i128(i128_min)
    .write_str("café 🦀").write_bytes([0, 1, 2, 3]).write_digest(nested).write_address(nested);
  snap_hex = h.snapshot.to_hex;
  fin_hex = h.finish.to_hex;

  vals = [10, 20, 30];
  cb = hasher_new(#ast)
    .write_slice(vals.len, (acc, i) -> acc.write_u64(vals[i] else #outOfBounds -> 0))
    .write_option(false, (acc) -> acc.write_u32(0))
    .write_option(true, (acc) -> acc.write_u32(99))
    .write_variant(5, (acc) -> acc.write_str("payload"))
    .finish;
  err_len = match digest_from_hex("abcd") {
    #invalidLength(actual) -> digest_parse_error_display(#invalidLength(actual:)),
    _ -> "",
  };
  err_hex = match digest_from_hex("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaazaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa") {
    #invalidHexByte(index, byte) -> digest_parse_error_display(#invalidHexByte(index:, byte:)),
    _ -> "",
  };
  (snap_hex, fin_hex, cb.to_hex, err_len, err_hex)
}

probe_det_and_fnv(seed: int, s: Utf8String, len: int) -> [int] {
  pat = pattern_bytes(len);
  h_mix = det_hasher_with_seed(seed)
    .write(pat)
    .write_u8(1)
    .write_u16(2)
    .write_u32(3)
    .write_u64(4)
    .write_u128(5)
    .write_usize(6)
    .write_isize(-1)
    .write_isize(-2147483648)
    .write_isize(42)
    .finish;
  bh = det_build_hasher_with_seed(seed);
  [
    det_hasher_hash_one_str(s),
    det_hasher_hash_one_seeded_str(seed, s),
    bh.hash_one_str(s),
    det_hasher_new().write(pat).finish,
    h_mix,
    fnv1a_64(pat),
  ]
}

probe_splitmix(seed: int, count: int) -> [int] {
  st = loop i {
    initial .rng = splitmix64_new(seed);
    initial .out: [int] = [];
    while i < count;
    (n1, v64) = rng.next_u64;
    (n2, v32) = n1.next_u32;
    rng' = n2;
    out' = out.push(v64).push(v32);
  };
  st.out
}

probe_fast_map() -> [int] {
  m0 = fast_map_new();
  m1 = fast_map_insert(fast_map_insert(m0, "alpha", 11), "beta", 22);
  m2 = fast_map_insert(fast_map_remove(m1, "alpha"), "gamma", 33);
  s1 = fast_set_insert(fast_set_insert(fast_set_new(), 7), 42);
  // P1-2 tombstone-churn check: 64 distinct key insert/remove cycles keeping 1 live entry must not grow cap.
  mc = loop i {
    initial .acc = fast_map_insert(fast_map_new(), "anchor", 77);
    while i < 64;
    k = "tmp_" ++ hash_int_to_dec(i);
    acc' = fast_map_remove(fast_map_insert(acc, k, i), k);
  }.acc;
  sc = loop i {
    initial .acc = fast_set_insert(fast_set_new(), 7);
    while i < 64;
    acc' = fast_set_remove(fast_set_insert(acc, 1000 + i), 1000 + i);
  }.acc;
  [
    fast_map_get(m2, "alpha") else #notFound -> -1,
    fast_map_get(m2, "beta") else #notFound -> -1,
    fast_map_get(m2, "gamma") else #notFound -> -1,
    if fast_set_contains(s1, 42) then 1 else 0,
    if fast_set_contains(s1, 99) then 1 else 0,
    mc.states.len,
    sc.states.len,
    fast_map_get(mc, "anchor") else #notFound -> -1,
    if fast_set_contains(sc, 7) then 1 else 0,
  ]
}

main() -> int = 0;
"#;
    let j = JitHarness::compile("diff_hash", driver)?;

    // 1. Differential BLAKE3 + domain-separated framed Hasher across all 8 domains and multi-chunk lengths.
    let lengths = [0usize, 1, 64, 65, 1024, 1025, 2048, 2049, 3072];
    for (di, &dom) in Domain::ALL.iter().enumerate() {
        for &len in &lengths {
            if di > 0 && len > 1025 {
                continue;
            }
            let pat: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
            let want_typed = Hasher::hash_bytes(dom, &pat).to_hex();
            let mut ch = Hasher::with_domain("custom.dom");
            ch.write_bytes(&pat);
            let want_custom = ch.finish().to_hex();

            let v = j.call(
                "probe_domain_pattern",
                &[
                    Value::Int(Int::from(di as i64)),
                    Value::Int(Int::from(len as i64)),
                ],
            )?;
            let Value::Tuple(parts) = &v else {
                return Err("expected 3-tuple".into());
            };
            assert_eq!(
                expect_str(&parts[0])?,
                want_typed,
                "Domain::{dom:?} len={len} mismatch"
            );
            assert_eq!(
                expect_str(&parts[1])?,
                want_custom,
                "custom domain len={len} mismatch"
            );
            assert_eq!(expect_str(&parts[2])?.len(), 64);
        }
    }

    // 2. All structured Hasher primitives, callbacks, snapshot, and DigestParseError formatting.
    let mut rh = Hasher::new(Domain::Cert);
    rh.write_tag(7);
    rh.write_bool(true);
    rh.write_bool(false);
    rh.write_u8(255);
    rh.write_u32(123_456);
    rh.write_u64(u64::MAX);
    rh.write_i64(i64::MIN);
    rh.write_u128(u128::MAX);
    rh.write_i128(i128::MIN);
    rh.write_str("café 🦀");
    rh.write_bytes(&[0, 1, 2, 3]);
    let nested = Hasher::hash_str(Domain::Module, "std.math");
    rh.write_digest(nested);
    rh.write_address(&nested);
    let want_snap = rh.snapshot().to_hex();
    let want_fin = rh.finish().to_hex();

    let mut rcb = Hasher::new(Domain::Ast);
    rcb.write_slice(&[10u64, 20, 30], |h, &x| h.write_u64(x));
    rcb.write_option::<u32>(None, |h, &x| h.write_u32(x));
    rcb.write_option(Some(&99u32), |h, &x| h.write_u32(x));
    rcb.write_variant(5, |h| h.write_str("payload"));
    let want_cb = rcb.finish().to_hex();

    let want_err_len = Digest::from_hex("abcd")
        .err()
        .unwrap_or(DigestParseError::InvalidLength { actual: 0 })
        .to_string();
    let want_err_hex =
        Digest::from_hex("aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaazaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa")
            .err()
            .unwrap_or(DigestParseError::InvalidLength { actual: 0 })
            .to_string();

    let sp_val = j.call("probe_structured_all_prims", &[])?;
    let Value::Tuple(sp) = &sp_val else {
        return Err("expected 5-tuple".into());
    };
    assert_eq!(expect_str(&sp[0])?, want_snap);
    assert_eq!(expect_str(&sp[1])?, want_fin);
    assert_eq!(expect_str(&sp[2])?, want_cb);
    assert_eq!(expect_str(&sp[3])?, want_err_len);
    assert_eq!(expect_str(&sp[4])?, want_err_hex);

    // 3. Differential DetHasher, DetBuildHasher, and FNV-1a across seeds & lengths.
    for &(seed, text, len) in &[
        (0u64, "", 0usize),
        (1, "compiler_symbol", 1),
        (99, "a\0b", 7),
        (0x243f_6a88_85a3_08d3, "café 🦀", 23),
        (u64::MAX, "0123456789abcdef_tail", 64),
    ] {
        let pat: Vec<u8> = (0..len).map(|i| (i % 251) as u8).collect();
        let mut h_mix = DetHasher::with_seed(seed);
        h_mix.write(&pat);
        h_mix.write_u8(1);
        h_mix.write_u16(2);
        h_mix.write_u32(3);
        h_mix.write_u64(4);
        h_mix.write_u128(5);
        h_mix.write_usize(6);
        h_mix.write_isize(-1);
        h_mix.write_isize(i32::MIN as isize);
        h_mix.write_isize(42);
        let mut h_raw = DetHasher::new();
        h_raw.write(&pat);
        let bh = DetBuildHasher::with_seed(seed);
        let want = vec![
            DetHasher::hash_one(text),
            DetHasher::hash_one_seeded(seed, text),
            bh.hash_one(text),
            h_raw.finish(),
            h_mix.finish(),
            fnv1a_64(&pat),
        ];
        let got = expect_u64s(&j.call(
            "probe_det_and_fnv",
            &[
                Value::Int(Int::from(seed)),
                Value::Str(text.to_owned()),
                Value::Int(Int::from(len as i64)),
            ],
        )?)?;
        assert_eq!(
            got, want,
            "DetHasher/FNV-1a mismatch for seed={seed} len={len}"
        );
    }

    // 4. Differential SplitMix64 across seeds.
    for seed in [0u64, 42, 123_456_789, u64::MAX] {
        let mut rng = SplitMix64::new(seed);
        let mut want = Vec::with_capacity(32);
        for _ in 0..16 {
            want.push(rng.next_u64());
            want.push(u64::from(rng.next_u32()));
        }
        let got = expect_u64s(&j.call(
            "probe_splitmix",
            &[Value::Int(Int::from(seed)), Value::Int(Int::from(16i64))],
        )?)?;
        assert_eq!(got, want, "SplitMix64 mismatch for seed={seed}");
    }

    // 5. FastHashMap / FastHashSet parity.
    let mut rm: FastHashMap<&str, i64> = FastHashMap::default();
    rm.insert("alpha", 11);
    rm.insert("beta", 22);
    rm.remove("alpha");
    rm.insert("gamma", 33);
    let mut rs: FastHashSet<u32> = FastHashSet::default();
    rs.insert(7);
    rs.insert(42);
    let want_fm = vec![
        rm.get("alpha").copied().unwrap_or(-1),
        rm.get("beta").copied().unwrap_or(-1),
        rm.get("gamma").copied().unwrap_or(-1),
        i64::from(rs.contains(&42)),
        i64::from(rs.contains(&99)),
        16,
        16,
        77,
        1,
    ];
    let got_fm = expect_ints(&j.call("probe_fast_map", &[])?)?;
    assert_eq!(got_fm, want_fm);
    Ok(())
}

fn assert_four_way_and_aot_under_1mb(tag: &str, entry_src: &str, expected: &str) -> TestRes {
    let linked = link_staged_entry(tag, entry_src)?;
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected, "[{tag}] output mismatch");
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] AOT {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let unit = compile_source_with_mode(
        tag,
        &linked,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors() && unit.diagnostics.warning_count() == 0);
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.canonical, expected);
    assert_eq!(jit_out.live_objects, 0);

    let tmp = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(tmp.path().join("aot_bin")))?;
    let elf_bytes = fs::read(&built.binary.path)?;
    audit_stripped_elf(tag, &elf_bytes)
}

#[test]
fn four_way_differential_and_stripped_aot_elf_under_1mb() -> TestRes {
    // 1. Full pure-Zed `zed/selfhost/span/` (facade smoke + all 7 unit suites).
    let span_entry = "\
//! Full 4-way differential & AOT ELF entrypoint for `span`.
import span.lib.{span_facade_smoke};
import span.tests.{span_run_all_tests};

/// Runs all self-hosted `span` smoke and unit suites.
main() -> int = span_facade_smoke() + span_run_all_tests();
";
    assert_four_way_and_aot_under_1mb("r8_selfhost_port_span_4way", span_entry, "int:2")?;

    // 2. Full pure-Zed `zed/selfhost/hash/` (facade smoke + all 5 unit suites & BLAKE3).
    let hash_entry = "\
//! Full 4-way differential & AOT ELF entrypoint for `hash`.
import hash.lib.{hash_facade_smoke};
import hash.tests.{hash_run_all_tests};

/// Runs all self-hosted `hash` smoke and unit suites.
main() -> int = hash_facade_smoke() + hash_run_all_tests();
";
    assert_four_way_and_aot_under_1mb("r8_selfhost_port_hash_4way", hash_entry, "int:2")?;

    // 3. Combined cross-crate `span` + `hash` facade binary.
    let combined_entry = "\
//! Combined 4-way differential & AOT ELF entrypoint for `span` + `hash`.
import hash.lib.{hash_facade_smoke};
import span.lib.{span_facade_smoke};

/// Runs both `span` and `hash` facade smoke suites together.
main() -> int = span_facade_smoke() + hash_facade_smoke();
";
    assert_four_way_and_aot_under_1mb("r8_selfhost_port_span_hash_4way", combined_entry, "int:2")
}
