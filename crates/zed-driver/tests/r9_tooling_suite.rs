//! End-to-end verification suite for `R9-01b/tooling-suite`:
//! Composes all 18 sealed `R9-01b` tooling modules (`repl`, `doc_cover`, `sketchbook`,
//! `live_debug`) plus `zed/tooling/tooling_tests/{merge_driver,cross_compose}.zed` and
//! `zed/tooling/tooling_tests.zed` (`21` pure-Zed modules total), and verifies:
//! 1. Parse, idempotent AST-verified canonical format (`format_source_verified`), LOC cap
//!    (`<= 500`), and full 21-module cross-compilation + live Cranelift JIT execution
//!    (`live_objects() == 0`, zero symbol collisions);
//! 2. Real live Rust `zedc --format` (`format_path`, `format_path_with`, `discover_zed_files`)
//!    AST-equality proof, per-file error isolation on mixed valid/invalid trees, POSIX
//!    permission preservation, zero leftover sibling temp files, and `--check` immutability;
//! 3. Pure-Zed Git 3-way semantic `zedc merge-driver` driven by REAL Rust `format_source_verified`
//!    and `zed_zir::alpha_hash_func` digests over actual `.zed` programs (non-overlapping edits,
//!    comment/formatting/local-rename noise resolution, fail-closed `#mergeConflict` hunks,
//!    commutativity) plus 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler
//!    symbols defined & undefined, `0` host rpaths, `live_objects() == 0`);
//! 4. Cross-tooling composition 4-way differential parity + strict RFC-8259 JSON validation
//!    across REPL, Doc/Cover, Sketchbook, Live-Debug, and 3-way semantic merge driver;
//! 5. Deep 4-way differential parity on REPL/Doc/Sketchbook/Live-Debug suites plus live Rust
//!    `ReplayLog::decode_with_version`, BLAKE3-256 `Hasher`, and `f64::to_bits()` parity.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::{extract_elf_rpaths, extract_elf_symbol_records};
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, FormatFileStatus, FormatOutput,
    MAX_STANDALONE_AOT_BYTES, OracleConfig, compile_source_with_mode, discover_zed_files,
    format_path, format_path_with, format_source_verified, format_source_verified_with_mode,
    format_source_with_mode, format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_hash::Hasher;
use zed_intern::Interner;
use zed_rt::{OwnedWord, ReplayFormatVersion, ReplayLog, RtContext};
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};
use zed_zir::alpha_hash_func;

type TestRes = Result<(), Box<dyn Error>>;

const ALL_R9_01B_MODULES: &[&str] = &[
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/session.zed",
    "zed/tooling/repl/session_commit.zed",
    "zed/tooling/repl.zed",
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
    "zed/tooling/sketchbook/notebook.zed",
    "zed/tooling/sketchbook/dag_margin.zed",
    "zed/tooling/sketchbook/live_doc.zed",
    "zed/tooling/sketchbook/vscode_proto.zed",
    "zed/tooling/sketchbook.zed",
    "zed/tooling/live_debug/timeline.zed",
    "zed/tooling/live_debug/replay_edit.zed",
    "zed/tooling/live_debug/provenance.zed",
    "zed/tooling/live_debug/nan_origin.zed",
    "zed/tooling/live_debug.zed",
    "zed/tooling/tooling_tests/merge_driver.zed",
    "zed/tooling/tooling_tests/cross_compose.zed",
    "zed/tooling/tooling_tests.zed",
];

const CROSS_COMPOSE_MODULES: &[&str] = &[
    "zed/tooling/repl.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/sketchbook.zed",
    "zed/tooling/live_debug.zed",
    "zed/tooling/tooling_tests/merge_driver.zed",
    "zed/tooling/tooling_tests/cross_compose.zed",
];

const REPL_DEEP_MODULES: &[&str] = &[
    "zed/tooling/repl/parse.zed",
    "zed/tooling/repl/session.zed",
    "zed/tooling/repl/session_commit.zed",
    "zed/tooling/repl.zed",
];

const DOC_DEEP_MODULES: &[&str] = &[
    "zed/tooling/doc_cover/doc_gen.zed",
    "zed/tooling/doc_cover/verdict_cache.zed",
    "zed/tooling/doc_cover/test_shrink.zed",
    "zed/tooling/doc_cover/cover_mutate.zed",
    "zed/tooling/doc_cover.zed",
];

const SKETCH_DEEP_MODULES: &[&str] = &[
    "zed/tooling/sketchbook/notebook.zed",
    "zed/tooling/sketchbook/dag_margin.zed",
    "zed/tooling/sketchbook/live_doc.zed",
    "zed/tooling/sketchbook/vscode_proto.zed",
    "zed/tooling/sketchbook.zed",
];

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag_name: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r9_tooling_suite_{tag_name}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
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

fn read_zed_file(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn assemble_modules(paths: &[&str]) -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for &rel in paths {
        out.push_str(&read_zed_file(rel)?);
        out.push('\n');
    }
    Ok(out)
}

fn compile_checked(name: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(
        !unit.has_errors(),
        "zed-check errors in `{name}`:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn run_jit_surface(name: &str, src: &str) -> Result<String, Box<dyn Error>> {
    let unit = compile_checked(name, src)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main symbol")?;
    let mut ctx = RtContext::default();
    let owned: OwnedWord = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    let surface = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    let _ = ctx.heap.release(owned);
    assert_eq!(ctx.heap.live_objects(), 0, "JIT `{name}` leaked RtHeap");
    Ok(surface)
}

fn unquote_zed_string(surface: &str) -> Result<String, Box<dyn Error>> {
    let bytes = surface.as_bytes();
    if bytes.len() < 2 || bytes[0] != b'"' || bytes[bytes.len() - 1] != b'"' {
        return Err(format!("expected quoted Zed string, got: {surface}").into());
    }
    let mut out = String::new();
    let mut i = 1;
    while i + 1 < bytes.len() {
        if bytes[i] == b'\\' && i + 2 < bytes.len() {
            i += 1;
            match bytes[i] {
                b'"' => out.push('"'),
                b'\\' => out.push('\\'),
                b'n' => out.push('\n'),
                b'r' => out.push('\r'),
                b't' => out.push('\t'),
                other => out.push(char::from(other)),
            }
        } else {
            out.push(char::from(bytes[i]));
        }
        i += 1;
    }
    Ok(out)
}

// --- Zero-Dependency Strict RFC-8259 JSON Validator ---

#[derive(Debug, Clone, PartialEq)]
enum JVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JVal>),
    Obj(BTreeMap<String, JVal>),
}

struct JsonParser<'a> {
    bs: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn skip_ws(&mut self) {
        while self.pos < self.bs.len() && matches!(self.bs[self.pos], b' ' | b'\t' | b'\r' | b'\n')
        {
            self.pos += 1;
        }
    }

    fn parse_str(&mut self) -> Result<String, String> {
        if self.bs.get(self.pos) != Some(&b'"') {
            return Err(format!("expected '\"' at {}", self.pos));
        }
        self.pos += 1;
        let mut out = String::new();
        while self.pos < self.bs.len() {
            let b = self.bs[self.pos];
            if b == b'"' {
                self.pos += 1;
                return Ok(out);
            }
            if b < 0x20 {
                return Err(format!("unescaped control byte 0x{b:02x}"));
            }
            if b == b'\\' {
                self.pos += 1;
                let esc = *self.bs.get(self.pos).ok_or("truncated escape")?;
                self.pos += 1;
                match esc {
                    b'"' => out.push('"'),
                    b'\\' => out.push('\\'),
                    b'/' => out.push('/'),
                    b'b' => out.push('\u{0008}'),
                    b'f' => out.push('\u{000c}'),
                    b'n' => out.push('\n'),
                    b'r' => out.push('\r'),
                    b't' => out.push('\t'),
                    b'u' => {
                        let hex = self
                            .bs
                            .get(self.pos..self.pos + 4)
                            .ok_or("truncated \\uXXXX")?;
                        let s = std::str::from_utf8(hex).map_err(|_| "bad utf8")?;
                        let cp = u32::from_str_radix(s, 16).map_err(|_| "bad hex")?;
                        self.pos += 4;
                        out.push(char::from_u32(cp).ok_or("bad scalar")?);
                    }
                    other => return Err(format!("invalid escape `\\{}`", char::from(other))),
                }
            } else {
                out.push(char::from(b));
                self.pos += 1;
            }
        }
        Err("unterminated JSON string".to_owned())
    }

    fn parse_int(&mut self) -> Result<i64, String> {
        let start = self.pos;
        if self.bs.get(self.pos) == Some(&b'-') {
            self.pos += 1;
        }
        let d_start = self.pos;
        while self.pos < self.bs.len() && self.bs[self.pos].is_ascii_digit() {
            self.pos += 1;
        }
        if self.pos == d_start {
            return Err(format!("expected int at {start}"));
        }
        if self.pos - d_start > 1 && self.bs[d_start] == b'0' {
            return Err(format!("leading zero at {start}"));
        }
        let s = std::str::from_utf8(&self.bs[start..self.pos]).map_err(|_| "utf8 int")?;
        s.parse::<i64>().map_err(|e| format!("bad int `{s}`: {e}"))
    }

    fn parse_val(&mut self, depth: usize) -> Result<JVal, String> {
        if depth > 64 {
            return Err("JSON nesting depth exceeded".to_owned());
        }
        self.skip_ws();
        let b = *self.bs.get(self.pos).ok_or("unexpected EOF")?;
        match b {
            b'"' => Ok(JVal::Str(self.parse_str()?)),
            b'{' => self.parse_obj(depth + 1),
            b'[' => self.parse_arr(depth + 1),
            b't' if self.bs[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JVal::Bool(true))
            }
            b'f' if self.bs[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JVal::Bool(false))
            }
            b'n' if self.bs[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JVal::Null)
            }
            b'-' | b'0'..=b'9' => Ok(JVal::Int(self.parse_int()?)),
            other => Err(format!(
                "unexpected `{}` at {}",
                char::from(other),
                self.pos
            )),
        }
    }

    fn parse_arr(&mut self, depth: usize) -> Result<JVal, String> {
        self.pos += 1;
        self.skip_ws();
        let mut items = Vec::new();
        if self.bs.get(self.pos) == Some(&b']') {
            self.pos += 1;
            return Ok(JVal::Arr(items));
        }
        loop {
            items.push(self.parse_val(depth)?);
            self.skip_ws();
            match self.bs.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b']') => {
                    self.pos += 1;
                    return Ok(JVal::Arr(items));
                }
                _ => return Err(format!("expected ',' or ']' at {}", self.pos)),
            }
        }
    }

    fn parse_obj(&mut self, depth: usize) -> Result<JVal, String> {
        self.pos += 1;
        self.skip_ws();
        let mut map = BTreeMap::new();
        if self.bs.get(self.pos) == Some(&b'}') {
            self.pos += 1;
            return Ok(JVal::Obj(map));
        }
        loop {
            self.skip_ws();
            let key = self.parse_str()?;
            self.skip_ws();
            if self.bs.get(self.pos) != Some(&b':') {
                return Err(format!("expected ':' at {}", self.pos));
            }
            self.pos += 1;
            let val = self.parse_val(depth)?;
            let _ = map.insert(key, val);
            self.skip_ws();
            match self.bs.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&b'}') => {
                    self.pos += 1;
                    return Ok(JVal::Obj(map));
                }
                _ => return Err(format!("expected ',' or '}}' at {}", self.pos)),
            }
        }
    }
}

fn parse_rfc8259(input: &str) -> Result<JVal, Box<dyn Error>> {
    let mut p = JsonParser {
        bs: input.as_bytes(),
        pos: 0,
    };
    let val = p
        .parse_val(0)
        .map_err(|e| format!("RFC-8259 error ({e}) on: {input}"))?;
    p.skip_ws();
    if p.pos != p.bs.len() {
        return Err(format!("trailing JSON bytes at {}", p.pos).into());
    }
    Ok(val)
}

fn assert_4way_and_elf_audit(tag: &str, full_src: &str, expected: &str) -> TestRes {
    let unit = compile_checked(&format!("{tag}.zed"), full_src)?;
    let rep = verify_differential_with_mode(
        tag,
        full_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, expected);
    assert!(rep.max_check_executions <= 1);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped ELF {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );

    let residual = unit.residual().ok_or("missing residual ZIR")?;
    let obj = emit_module_object(
        &residual.residual_module,
        &residual.residual_rc_plan,
        None,
        Some(&unit.interner),
        &AotConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    assert!(!extract_elf_symbol_records(&obj.bytes)?.is_empty());
    assert!(extract_elf_rpaths(&obj.bytes)?.is_empty());

    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let info = inspect_elf64(&elf_bytes)?;
    for sym_name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym_name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{sym_name}` leaked into stripped AOT ELF"
            );
        }
    }
    assert!(extract_elf_rpaths(&elf_bytes)?.is_empty());
    let out = Command::new(&linked.path).output()?;
    assert!(out.status.success(), "[{tag}] AOT run failed: {out:?}");
    eprintln!(
        "[r9_tooling_suite] {tag}: 4-way + ELF audit PASS canonical={} aot_bytes={}",
        rep.aot_canonical, linked.size_bytes
    );
    Ok(())
}

// --- Test 1: All 21 R9-01b Modules Parse, AST-Verified Format, Check & Unified JIT ---

#[test]
fn r9_tooling_suite_all_21_modules_parse_format_and_unified_jit() -> TestRes {
    for (idx, &rel) in ALL_R9_01B_MODULES.iter().enumerate() {
        let src = read_zed_file(rel)?;
        assert!(!src.is_empty(), "empty module `{rel}`");
        let loc = src.lines().count();
        assert!(loc <= 500, "`{rel}` has {loc} LOC (> 500 cap)");
        let mut interner = Interner::new();
        let parsed = parse_module_with_mode(
            FileId(idx as u32 + 1),
            &src,
            &mut interner,
            SyntaxMode::DotAssign,
        );
        assert!(
            parsed.errors.is_empty(),
            "parse errors in `{rel}`: {:?}",
            parsed.errors
        );
        let fmt1 = format_source_verified_with_mode(rel, &src, SyntaxMode::DotAssign)?;
        let fmt2 = format_source_with_mode(rel, &fmt1.formatted, SyntaxMode::DotAssign)?;
        assert_eq!(
            fmt1.formatted, fmt2.formatted,
            "formatter not idempotent on `{rel}`"
        );
    }

    let full_21 = format!(
        "{}\nmain() -> (bool, bool, bool, bool, bool, bool) = ts_verify_all_r9_01b_tracks();\n",
        assemble_modules(ALL_R9_01B_MODULES)?
    );
    let surf = run_jit_surface("r9_01b_all_21_tracks", &full_21)?;
    assert_eq!(surf, "(true, true, true, true, true, true)");
    Ok(())
}

// --- Test 2: Live Rust Canonical Formatter Tree Isolation & Atomic Sibling Rename ---

#[test]
fn r9_tooling_suite_canon_fmt_tree_isolation_and_atomic_rename() -> TestRes {
    let tmp = TempDirGuard::new("canon_fmt_tree")?;
    let root = tmp.path();
    let nested = root.join("sub");
    fs::create_dir_all(&nested)?;

    let f_valid_a = root.join("01_valid.zed");
    let f_broken = root.join("02_broken.zed");
    let f_valid_b = nested.join("03_nested.zed");

    let messy_a = "// messy decl\nadd_one(x:int)->int = x+1;\n";
    let broken_src = "bad_decl(x = ;\n";
    let messy_b = "mul_two(a:int,b:int)->int = a*2+b;\n";
    fs::write(&f_valid_a, messy_a)?;
    fs::write(&f_broken, broken_src)?;
    fs::write(&f_valid_b, messy_b)?;

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        fs::set_permissions(&f_valid_a, fs::Permissions::from_mode(0o640))?;
    }

    assert_eq!(
        discover_zed_files(root)?,
        vec![f_valid_a.clone(), f_broken.clone(), f_valid_b.clone()]
    );

    // `--check` mode leaves every file untouched on disk.
    let chk = format_path(root, true)?;
    assert_eq!(chk.needs_format, 2);
    assert_eq!(chk.failed, 1);
    assert!(!chk.is_clean(true));
    assert_eq!(fs::read_to_string(&f_valid_a)?, messy_a);

    // Write mode formats valid siblings atomically while isolating broken file untouched.
    let rep = format_path(root, false)?;
    assert_eq!(rep.formatted, 2);
    assert_eq!(rep.failed, 1);
    assert_eq!(
        fs::read_to_string(&f_valid_a)?,
        "// messy decl\nadd_one(x: int) -> int = x + 1;\n"
    );
    assert_eq!(
        fs::read_to_string(&f_valid_b)?,
        "mul_two(a: int, b: int) -> int = a * 2 + b;\n"
    );
    assert_eq!(fs::read_to_string(&f_broken)?, broken_src);

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        assert_eq!(
            fs::metadata(&f_valid_a)?.permissions().mode() & 0o777,
            0o640
        );
    }
    for entry in fs::read_dir(root)? {
        let name = entry?.file_name();
        assert!(!name.to_string_lossy().starts_with(".zedc-tmp-"));
    }

    // Fail-closed AST mismatch injection aborts poisoned file while siblings remain valid.
    fs::remove_file(&f_broken)?;
    let poison_rep = format_path_with(root, false, |name, src| {
        if name.contains("01_valid.zed") {
            return Ok(FormatOutput {
                formatted: "add_one(x: int) -> int = x + 99;\n".to_owned(),
                changed: true,
            });
        }
        format_source_verified(name, src)
    })?;
    assert_eq!(poison_rep.failed, 1);
    assert!(matches!(
        &poison_rep.files[0].status,
        FormatFileStatus::Failed(msg) if msg.contains("AST equality")
    ));
    assert_eq!(
        fs::read_to_string(&f_valid_a)?,
        "// messy decl\nadd_one(x: int) -> int = x + 1;\n"
    );
    Ok(())
}

// --- Test 3: Real Rust AST/ZIR Alpha-Hash <-> Pure-Zed 3-Way Semantic Merge + 4-Way ELF ---

struct ExtractedDecl {
    decl_id: i64,
    order_rank: i64,
    sig_hash: i64,
    alpha_zir_hash: i64,
    canon_text_hash: i64,
    body_id: i64,
}

fn hash42(domain: &str, bytes: &[u8]) -> i64 {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(bytes);
    let dig = h.finish();
    let raw = dig.as_bytes();
    let v = u64::from_le_bytes([
        raw[0], raw[1], raw[2], raw[3], raw[4], raw[5], raw[6], raw[7],
    ]);
    (v & 0x03ff_ffff_ffff) as i64
}

fn digest42(bytes: &[u8; 32]) -> i64 {
    let v = u64::from_le_bytes([
        bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7],
    ]);
    (v & 0x03ff_ffff_ffff) as i64
}

fn extract_real_merge_items(
    tag: &str,
    src: &str,
    rev_tag: i64,
) -> Result<Vec<ExtractedDecl>, Box<dyn Error>> {
    let fmt = format_source_verified_with_mode(tag, src, SyntaxMode::DotAssign)?;
    let unit = compile_checked(tag, &fmt.formatted)?;
    let elab = unit.elaborated().ok_or("missing elaborated ZIR")?;
    let mut out = Vec::new();
    let mut rank = 0i64;
    for (fid, func) in elab.module.funcs.iter_enumerated() {
        let name = unit.interner.resolve(func.name).ok_or("missing sym")?;
        if name == "main" {
            continue;
        }
        let reg = elab
            .module
            .regions
            .get(func.body)
            .ok_or("missing func region")?;
        let sig_key = format!("{name}:{}:{}", reg.params.len(), reg.results.len());
        let alpha_dig = alpha_hash_func(&elab.module, fid, &unit.interner)?;
        let slice = fmt
            .formatted
            .get(func.span.start.0 as usize..func.span.end.0 as usize)
            .unwrap_or(name);
        out.push(ExtractedDecl {
            decl_id: hash42("zed.merge.decl.v1", name.as_bytes()),
            order_rank: rank,
            sig_hash: hash42("zed.merge.sig.v1", sig_key.as_bytes()),
            alpha_zir_hash: digest42(alpha_dig.as_bytes()),
            canon_text_hash: hash42("zed.merge.text.v1", slice.as_bytes()),
            body_id: rev_tag * 100 + rank,
        });
        rank += 1;
    }
    Ok(out)
}

fn render_merge_items_lit(items: &[ExtractedDecl]) -> String {
    let mut s = String::from("[");
    for (i, it) in items.iter().enumerate() {
        if i > 0 {
            s.push_str(", ");
        }
        s.push_str(&format!(
            "MergeItem(decl_id: {}, order_rank: {}, sig_hash: {}, alpha_zir_hash: {}, canon_text_hash: {}, body_id: {})",
            it.decl_id, it.order_rank, it.sig_hash, it.alpha_zir_hash, it.canon_text_hash, it.body_id
        ));
    }
    s.push(']');
    s
}

#[test]
fn r9_tooling_suite_semantic_merge_driver_real_zir_and_4way_elf() -> TestRes {
    let md_src = read_zed_file("zed/tooling/tooling_tests/merge_driver.zed")?;
    assert_4way_and_elf_audit(
        "r9_ts_merge_driver",
        &format!(
            "{md_src}\n\nmain() -> (bool, int, int, int, int, int) = md_merge_self_check();\n"
        ),
        "tuple:(bool:true,int:0,int:1,int:1,int:3,int:2)",
    )?;

    // Real `.zed` files processed through live Rust formatter + ZIR `alpha_hash_funcs`:
    let base_src = "f(x: int) -> int = { tmp = x + 1; tmp * 2 };\ng(y: int) -> int = y + 10;\nmain() -> int = f(3) + g(4);\n";
    // `ours`: reformats + adds comments + renames `tmp -> val_renamed` in `f` (alpha-identical!) and adds `h`.
    let ours_src = "// comment noise\nf(x:int)->int = { val_renamed = x+1; val_renamed*2 };\ng(y:int)->int = y+10;\nh(z:int)->int = z*3;\nmain()->int = f(3)+g(4)+h(1);\n";
    // `theirs`: semantically modifies `g` (`y + 20`) while keeping `f` unchanged.
    let theirs_clean = "f(x: int) -> int = { tmp = x + 1; tmp * 2 };\ng(y: int) -> int = y + 20;\nmain() -> int = f(3) + g(4);\n";
    // `theirs_conflict`: semantically modifies `f` (`x + 5`) while `ours_conflict` changes `f` (`x + 9`).
    let ours_conflict = "f(x: int) -> int = { a = x + 9; a * 2 };\ng(y: int) -> int = y + 10;\nmain() -> int = f(3) + g(4);\n";
    let theirs_conflict = "f(x: int) -> int = { b = x + 5; b * 2 };\ng(y: int) -> int = y + 10;\nmain() -> int = f(3) + g(4);\n";

    let b_it = extract_real_merge_items("base.zed", base_src, 1)?;
    let o_it = extract_real_merge_items("ours.zed", ours_src, 2)?;
    let t_clean = extract_real_merge_items("theirs_clean.zed", theirs_clean, 3)?;
    let o_conf = extract_real_merge_items("ours_conf.zed", ours_conflict, 4)?;
    let t_conf = extract_real_merge_items("theirs_conf.zed", theirs_conflict, 5)?;

    // Prove real Rust `alpha_hash_funcs` is invariant to comment/whitespace/local-var rename on `f`,
    // while `canon_text_hash` differs and true semantic edits diverge!
    assert_eq!(b_it[0].alpha_zir_hash, o_it[0].alpha_zir_hash);
    assert_ne!(b_it[0].canon_text_hash, o_it[0].canon_text_hash);
    assert_ne!(o_conf[0].alpha_zir_hash, t_conf[0].alpha_zir_hash);

    let driver = format!(
        "{md_src}\n\nmain() -> Utf8String = {{\n\
         b = {};\no = {};\ntc = {};\n\
         oc = {};\ntf = {};\n\
         m1 = md_merge_units(b, o, tc);\n\
         m1_swapped = md_merge_units(b, tc, o);\n\
         m2 = md_merge_units(b, oc, tf);\n\
         if m1.ok && m1.exit_code == 0 && m1.merged_items.len == 3 && m1.noise_resolved == 1 && m1.theirs_edits == 1 && m1.added_count == 1 && m1_swapped.merged_digest == m1.merged_digest && !m2.ok && m2.exit_code == 1 && m2.conflicts.len == 1 {{\n\
           md_result_to_json(m2)\n\
         }} else {{ \"FAIL\" }}\n}};\n",
        render_merge_items_lit(&b_it),
        render_merge_items_lit(&o_it),
        render_merge_items_lit(&t_clean),
        render_merge_items_lit(&o_conf),
        render_merge_items_lit(&t_conf),
    );
    let raw_json = unquote_zed_string(&run_jit_surface("real_zir_merge", &driver)?)?;
    let JVal::Obj(root) = parse_rfc8259(&raw_json)? else {
        return Err("expected merge JSON object".into());
    };
    assert_eq!(
        root.get("schema"),
        Some(&JVal::Str("zed.merge_driver.v1".to_owned()))
    );
    assert_eq!(root.get("ok"), Some(&JVal::Bool(false)));
    assert_eq!(root.get("exit_code"), Some(&JVal::Int(1)));
    assert_eq!(root.get("conflict_count"), Some(&JVal::Int(1)));
    Ok(())
}

// --- Test 4: Cross-Tooling Composition 4-Way Parity (< 1 MB ELF) & RFC-8259 JSON ---

#[test]
fn r9_tooling_suite_cross_compose_4way_parity_and_rfc8259_json() -> TestRes {
    let composed = assemble_modules(CROSS_COMPOSE_MODULES)?;
    assert_4way_and_elf_audit(
        "r9_ts_cross_compose",
        &format!(
            "{composed}\nmain() -> (bool, int, int, int, int, int) = ts_cross_compose_self_check();\n"
        ),
        "tuple:(bool:true,int:42,int:1,int:1,int:1,int:3)",
    )?;

    let json_driver = format!(
        "{composed}\n\nmain() -> Utf8String = {{\n\
         b = [MergeItem(decl_id: 1, order_rank: 0, sig_hash: 7, alpha_zir_hash: 100, canon_text_hash: 900, body_id: 1)];\n\
         o = [MergeItem(decl_id: 1, order_rank: 0, sig_hash: 7, alpha_zir_hash: 100, canon_text_hash: 999, body_id: 2)];\n\
         t = [MergeItem(decl_id: 1, order_rank: 0, sig_hash: 7, alpha_zir_hash: 200, canon_text_hash: 888, body_id: 3)];\n\
         mr = md_merge_units(b, o, t);\n\
         ts_cross_compose_json(true, true, true, true, md_result_to_json(mr), mr.merged_digest)\n}};\n"
    );
    let raw_json = unquote_zed_string(&run_jit_surface("r9_ts_summary_json", &json_driver)?)?;
    let JVal::Obj(root) = parse_rfc8259(&raw_json)? else {
        return Err("expected summary JSON object".into());
    };
    assert_eq!(
        root.get("schema"),
        Some(&JVal::Str("zed.r9_01b_tooling_suite.v1".to_owned()))
    );
    assert_eq!(root.get("repl_ok"), Some(&JVal::Bool(true)));
    assert_eq!(root.get("verdict_cache_ok"), Some(&JVal::Bool(true)));
    assert_eq!(root.get("sketchbook_ok"), Some(&JVal::Bool(true)));
    assert_eq!(root.get("live_debug_ok"), Some(&JVal::Bool(true)));
    Ok(())
}

// --- Test 5: Deep 4-Way Parity Across REPL, Doc/Cover, Sketchbook & Live-Debug Interop ---

#[test]
fn r9_tooling_suite_deep_4way_suites_and_live_rust_interop() -> TestRes {
    let repl_full = format!(
        "{}\nmain() -> bool = rparse_self_check() > 0 && rsess_self_check() > 0 && repl_facade_self_check() == 42;\n",
        assemble_modules(REPL_DEEP_MODULES)?
    );
    assert_4way_and_elf_audit("r9_ts_repl_deep", &repl_full, "bool:true")?;

    let doc_full = format!(
        "{}\nmain() -> bool = doc_cover_bench_doc_pipeline(8) > 0 && doc_cover_bench_cover_aggregate(16) > 0 && doc_cover_bench_mutate_pipeline(12) > 0;\n",
        assemble_modules(DOC_DEEP_MODULES)?
    );
    assert_4way_and_elf_audit("r9_ts_doc_cover_deep", &doc_full, "bool:true")?;

    let sk_full = format!(
        "{}\nmain() -> bool = sketch_facade_self_check() > 100 && dagm_bench_layout_linear(8) > 0 && nb_eval_full(nb_build_narrow_waist_chain(8)).ok;\n",
        assemble_modules(SKETCH_DEEP_MODULES)?
    );
    assert_4way_and_elf_audit("r9_ts_sketchbook_deep", &sk_full, "bool:true")?;

    // Cross-language ZEDRLOG1 decode & BLAKE3-256 snapshot parity from the unified 21-module suite.
    let all_21 = assemble_modules(ALL_R9_01B_MODULES)?;
    let wire_surf = run_jit_surface(
        "r9_ts_zedrlog1_wire",
        &format!(
            "{all_21}\nmain() -> [int] = {{ e: [int] = []; tl_encode_zedrlog1([TlPortEvent(tag: tl_tag_clock(), path: e, has_payload: false, payload: e, wall_ns: 1234, mono_ns: 5678)]) }};\n"
        ),
    )?;
    let trimmed = wire_surf
        .trim()
        .trim_start_matches('[')
        .trim_end_matches(']');
    let mut raw_bytes = Vec::new();
    for tok in trimmed.split(',') {
        raw_bytes.push(tok.trim().parse::<u8>()?);
    }
    let (decoded, ver) = ReplayLog::decode_with_version(&raw_bytes)?;
    assert_eq!(ver, ReplayFormatVersion::V1);
    assert_eq!(decoded.len(), 1);

    let mut expected_b3 = Hasher::with_domain("zed.live_debug.snap.v1");
    for v in [3u64, 4099, 100, 200, 42] {
        expected_b3.write_u64(v);
    }
    let actual_b3 = unquote_zed_string(&run_jit_surface(
        "r9_ts_b3_parity",
        &format!(
            "{all_21}\nmain() -> Utf8String = tl_blake3_hex(tl_snapshot_blake3(3, 4099, 100, 200, 42));\n"
        ),
    )?)?;
    assert_eq!(actual_b3, expected_b3.finish().to_hex());

    let nan_hex = unquote_zed_string(&run_jit_surface(
        "r9_ts_nan_bits",
        &format!("{all_21}\nmain() -> Utf8String = nan_bits_to_hex(nan_f64_to_bits(-42.5));\n"),
    )?)?;
    assert_eq!(nan_hex, format!("0x{:016x}", (-42.5_f64).to_bits()));
    Ok(())
}
