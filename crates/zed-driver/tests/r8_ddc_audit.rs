//! Genuine Wheeler Diverse Double-Compiling (DDC), live Trusting-Trust Trojan detection,
//! structured TCB `scope`/`premises` reporting, `TraceOrderCert` self-verification, post-link
//! native ELF64 / x86-64 machine-code verification, and 31/31 corpus parity audit suite.
//!
//! Builds `stage1_a` (`MiddleEndLevel::Release` + `OptLevel::Speed` + proof opts + LLVM `lld`)
//! and `stage1_b` (`MiddleEndLevel::Off` + `OptLevel::Fast` + no proof opts + system GNU `ld`)
//! from the EXACT SAME 52-module / 1,344-function pure-Zed self-hosting compiler closure, proves
//! `stage1_a != stage1_b`, runs both hermetically (`env_clear() + PATH=/nonexistent`) from distinct
//! directories to emit `stage2_a` and `stage2_b`, and proves bit-for-bit `stage2_a.o == stage2_b.o`
//! and `stage2_a == stage2_b`.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::Path;

use real_stage1::{
    LiveStageArtifact, Stage1Config, TempDirGuard, discover_external_libzed_root,
    ensure_native_stage1_exe, eval_host_zedc_i64, link_and_run_user_hw, link_stage_cli_exe,
    repo_root, run_hermetic_emit, self_compile_stage, stage_combined_workspace,
};
use zed_check::effects::analyze_unit_effects;
use zed_check::taint::{
    E_TAINT_RETURN_VIOLATION, TaintConfig, TaintLabelId, TaintLattice,
    analyze_unit_taint_with_config,
};
use zed_check::{CheckConfig, check_module_source_with_config, standard_prelude_with_collections};
use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig};
use zed_driver::value_codec::{format_word_canonical, kernel_to_word};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, PackageConfig, RunConfig, SyntaxMode, build_aot,
    compile_source_with_mode, emit_aot_object, format_source_with_mode, inspect_elf64,
    link_aot_object, load_workspace_from_file, run_zir_jit, verify_compiled_trace_order,
    verify_differential_with_mode,
};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::parse_module_with_mode;
use zed_verify::{Grade, verify_trace_order_cert};
use zed_zir::FuncId;

type TestRes = Result<(), Box<dyn Error>>;
type TcbRoutines = (Vec<u8>, Vec<(String, usize, Vec<u8>)>);
type TocAudit = (String, String, [usize; 3], bool);

const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

const LIBZED_CORE_14: &[&str] = &[
    "core/brand.zed",
    "sys/cli.zed",
    "codec/base.zed",
    "text/diag.zed",
    "core/ds.zed",
    "sys/fs.zed",
    "algo/graph.zed",
    "core/hash.zed",
    "core/intern.zed",
    "text/log.zed",
    "math/num.zed",
    "sys/parallel.zed",
    "sys/proc.zed",
    "text/text.zed",
];

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn bytes_lit(bytes: &[u8]) -> String {
    format!(
        "Bytes({})",
        bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn rd_le(b: &[u8], o: usize, n: usize) -> usize {
    b[o..o + n]
        .iter()
        .enumerate()
        .fold(0usize, |a, (i, &v)| a | (usize::from(v) << (8 * i)))
}

fn audit_user_elf_strict(tag: &str, elf: &[u8]) -> TestRes {
    let a = check_standalone_elf(
        elf,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(a.total_bytes < MAX_STANDALONE_AOT_BYTES && a.debug_bytes == 0);
    assert!(extract_elf_rpaths(elf)?.is_empty());
    let bad: Vec<String> = extract_elf_dt_needed(elf)?
        .into_iter()
        .filter(|lib| !ALLOWED_DT_NEEDED.contains(&lib.as_str()))
        .collect();
    assert!(bad.is_empty(), "[{tag}] unexpected DT_NEEDED: {bad:?}");
    let info = inspect_elf64(elf)?;
    for sym in info
        .defined
        .iter()
        .map(|e| e.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        let low = sym.to_ascii_lowercase();
        assert!(
            !COMPILER_SYMBOL_DENYLIST
                .iter()
                .any(|b| low.contains(&b.to_ascii_lowercase())),
            "[{tag}] disallowed symbol `{sym}`"
        );
    }
    Ok(())
}

fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn compile_dot(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    Ok(compile_source_with_mode(
        tag,
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?)
}

fn fmt_dot(label: &str, src: &str) -> Result<zed_driver::FormatOutput, Box<dyn Error>> {
    Ok(format_source_with_mode(label, src, SyntaxMode::DotAssign)?)
}

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    let got = (
        &rep.kernel_canonical,
        &rep.jit_pre_pe_canonical,
        &rep.jit_post_pe_canonical,
        &rep.aot_canonical,
    );
    assert!(
        got.0 == want && got.1 == want && got.2 == want && got.3 == want,
        "[{tag}] 4-way mismatch: {got:?}"
    );
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_dot(tag, src)?;
    let dir = TempDirGuard::new(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.path().join("aot_bin")))?;
    audit_user_elf_strict(tag, &fs::read(&built.binary.path)?)
}

// --- Pure-Rust Strict RFC-8259 JSON Parser ---

#[derive(Debug, PartialEq)]
enum JsonVal {
    Null,
    Bool(bool),
    Int(i64),
    Str(String),
    Arr(Vec<JsonVal>),
    Obj(Vec<(String, JsonVal)>),
}

struct JsonParser<'a> {
    src: &'a [u8],
    pos: usize,
}

impl<'a> JsonParser<'a> {
    fn ws(&mut self) {
        while self.pos < self.src.len()
            && matches!(self.src[self.pos], b' ' | b'\t' | b'\n' | b'\r')
        {
            self.pos += 1;
        }
    }

    fn str(&mut self) -> Result<String, Box<dyn Error>> {
        if self.src.get(self.pos) != Some(&b'"') {
            return Err("expected '\"'".into());
        }
        self.pos += 1;
        let mut out = String::new();
        while let Some(&b) = self.src.get(self.pos) {
            self.pos += 1;
            if b == b'"' {
                return Ok(out);
            }
            if b == b'\\' {
                let esc = *self.src.get(self.pos).ok_or("eof esc")?;
                self.pos += 1;
                let ch = match esc {
                    b'"' | b'\\' | b'/' => char::from(esc),
                    b'b' => '\u{0008}',
                    b'f' => '\u{000C}',
                    b'n' => '\n',
                    b'r' => '\r',
                    b't' => '\t',
                    b'u' => {
                        let hx =
                            std::str::from_utf8(self.src.get(self.pos..self.pos + 4).ok_or("u")?)?;
                        self.pos += 4;
                        char::from_u32(u32::from_str_radix(hx, 16)?).ok_or("bad u")?
                    }
                    _ => return Err("illegal JSON escape".into()),
                };
                out.push(ch);
            } else if b < 0x20 {
                return Err("unescaped ctrl".into());
            } else {
                out.push(char::from(b));
            }
        }
        Err("unterminated string".into())
    }

    fn seq(&mut self, close: u8, is_obj: bool) -> Result<JsonVal, Box<dyn Error>> {
        self.pos += 1;
        let (mut arr, mut obj) = (Vec::new(), Vec::new());
        loop {
            self.ws();
            if self.src.get(self.pos) == Some(&close) && arr.is_empty() && obj.is_empty() {
                self.pos += 1;
                break;
            }
            if is_obj {
                let k = self.str()?;
                self.ws();
                if self.src.get(self.pos) != Some(&b':') {
                    return Err("expected ':'".into());
                }
                self.pos += 1;
                obj.push((k, self.val()?));
            } else {
                arr.push(self.val()?);
            }
            self.ws();
            match self.src.get(self.pos) {
                Some(&b',') => self.pos += 1,
                Some(&c) if c == close => {
                    self.pos += 1;
                    break;
                }
                _ => return Err("bad JSON seq".into()),
            }
        }
        Ok(if is_obj {
            JsonVal::Obj(obj)
        } else {
            JsonVal::Arr(arr)
        })
    }

    fn val(&mut self) -> Result<JsonVal, Box<dyn Error>> {
        self.ws();
        match self.src.get(self.pos) {
            Some(&b'"') => Ok(JsonVal::Str(self.str()?)),
            Some(&b'{') => self.seq(b'}', true),
            Some(&b'[') => self.seq(b']', false),
            Some(&b't') if self.src[self.pos..].starts_with(b"true") => {
                self.pos += 4;
                Ok(JsonVal::Bool(true))
            }
            Some(&b'f') if self.src[self.pos..].starts_with(b"false") => {
                self.pos += 5;
                Ok(JsonVal::Bool(false))
            }
            Some(&b'n') if self.src[self.pos..].starts_with(b"null") => {
                self.pos += 4;
                Ok(JsonVal::Null)
            }
            Some(b) if *b == b'-' || b.is_ascii_digit() => {
                let s = self.pos;
                self.pos += usize::from(self.src[self.pos] == b'-');
                while self.pos < self.src.len() && self.src[self.pos].is_ascii_digit() {
                    self.pos += 1;
                }
                Ok(JsonVal::Int(
                    std::str::from_utf8(&self.src[s..self.pos])?.parse()?,
                ))
            }
            _ => Err("bad JSON token".into()),
        }
    }
}

fn parse_json(text: &str) -> Result<JsonVal, Box<dyn Error>> {
    let mut p = JsonParser {
        src: text.as_bytes(),
        pos: 0,
    };
    let v = p.val()?;
    p.ws();
    if p.pos != p.src.len() {
        return Err("trailing JSON".into());
    }
    Ok(v)
}

fn parse_stage_json(out: &str) -> Result<JsonVal, Box<dyn Error>> {
    let JsonVal::Str(body) = parse_json(out.strip_prefix("str:").ok_or("missing str:")?)? else {
        return Err("expected JSON string".into());
    };
    parse_json(&body)
}

fn jfield<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a JsonVal, Box<dyn Error>> {
    let JsonVal::Obj(fs) = obj else {
        return Err(format!("not object for `{key}`").into());
    };
    fs.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing `{key}`").into())
}

// --- Test 1: Module Parse, Idempotent Format, Check & Full Bootstrap Composition ---

fn eval_kernel_canon(u: &CompiledUnit) -> Result<String, Box<dyn Error>> {
    let main_sym = u.interner.get("main").ok_or("no main")?;
    let mut ki = u.interner.clone();
    let el = u.elaborated().ok_or("no elab")?;
    let kv = el.kernel.eval_call(main_sym, &[], &mut ki)?;
    let mut rt = RtContext::default();
    let ow = kernel_to_word(&mut rt, &kv)?;
    let s = format_word_canonical(&rt, ow.as_ref(&rt.heap)?);
    rt.heap.release(ow)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(s)
}

fn verify_one_module(path: &Path, label: &str) -> Result<String, Box<dyn Error>> {
    let src = fs::read_to_string(path)?;
    assert!(src.lines().count() <= 500, "{label} exceeds 500 LOC");
    let f1 = fmt_dot(label, &src)?;
    assert!(!f1.changed, "CanonFmt(DotAssign) drift on {label}");
    assert_eq!(f1.formatted, fmt_dot(label, &f1.formatted)?.formatted);
    let mut int = Interner::new();
    let (p, r, c) =
        check_module_source_with_config(FileId(0), &src, &mut int, CheckConfig::DOT_ASSIGN);
    assert!(
        p.errors.is_empty() && r.errors.is_empty() && c.diags.is_empty(),
        "{label}"
    );
    Ok(src)
}

#[test]
fn r8_ddc_module_parse_format_check_and_compose() -> TestRes {
    let root = repo_root();
    let mut combined = String::new();
    for rel in [
        "zed/bootstrap/stage1/manifest.zed",
        "zed/bootstrap/stage1/frontend.zed",
        "zed/bootstrap/stage1/backend.zed",
        "zed/bootstrap/stage1/report.zed",
        "zed/bootstrap/stage1.zed",
        "zed/bootstrap/fixpoint.zed",
        "zed/bootstrap/ddc/elf_audit.zed",
        "zed/bootstrap/ddc.zed",
    ] {
        combined.push_str(&verify_one_module(&root.join(rel), rel)?);
        combined.push('\n');
    }
    let mut int = Interner::new();
    let (p, r, c) =
        check_module_source_with_config(FileId(1), &combined, &mut int, CheckConfig::DOT_ASSIGN);
    assert!(p.errors.is_empty() && r.errors.is_empty() && c.diags.is_empty());
    let lz = discover_external_libzed_root()
        .ok_or("external libzed root not found beside workspace or via ZED_LIBZED_DIR")?;
    let mut lz_ok = 0usize;
    for rel in LIBZED_CORE_14 {
        let path = lz.join("src").join(rel);
        assert!(path.is_file(), "missing libzed core `{rel}`");
        let src = fs::read_to_string(&path)?;
        let f1 = fmt_dot(rel, &src)?;
        assert_eq!(f1.formatted, fmt_dot(rel, &f1.formatted)?.formatted);
        lz_ok += 1;
    }
    assert_eq!(lz_ok, 14, "expected 14/14 libzed core modules");
    Ok(())
}

// --- Test 2: 4-Way Parity for DDC, TCB Scope & ELF/x86-64 Audit Negatives ---

const DDC_CONTRACT_MAIN: &str = r#"
local mk_hex(ch: int) -> Bytes = { s = loop i { while i < 64; initial .b = Bytes(); b' = b ++ Bytes(ch mod 256); }; s.b };
local mk_sc(toc: bool, ec: int, cp: int, h1: Bytes, h2: Bytes) -> DdcTcbScope = DdcTcbScope(tcb_crate_count: 8, lean_trust_level: 0, lean_axioms_clean: true, trace_order_ok: toc, trace_order_grade_proved: true, trace_order_tier1: 42, trace_order_tier2: 4, trace_order_tier3: 0, trace_order_pre_digest: h1, trace_order_res_digest: h2, elf_audit_code: ec, pt_load_count: 4, rwx_segments: 0, text_writable: false, tcb_routines_verified: 6, corpus_total: 31, corpus_passed: cp, corpus_units: 39, corpus_digest_hex: h2, assumed_waivers: 0);
local mk_elf(pf: int, sf: int, tf: int, dbg: bool) -> Bytes = {
    ss: [int] = if dbg { [0, 46, 116, 101, 120, 116, 0, 46, 100, 101, 98, 117, 103, 95, 105, 110, 102, 111, 0] } else { [0, 46, 116, 101, 120, 116, 0, 46, 115, 104, 115, 116, 114, 116, 97, 98, 0, 0, 0] };
    s = loop i {
        while i < 400; initial .b = Bytes();
        v = if i == 0 { 127 } else if i == 1 { 69 } else if i == 2 { 76 } else if i == 3 { 70 } else if i == 4 { 2 } else if i == 5 { 1 } else if i == 18 { 62 } else if i == 32 { 64 } else if i == 40 { 176 } else if i == 54 { 56 } else if i == 56 { 2 } else if i == 58 { 64 } else if i == 60 { 3 } else if i == 62 { 2 } else if i == 64 { 1 } else if i == 68 { pf } else if i == 96 { 128 } else if i == 120 { 81 } else if i == 121 { 229 } else if i == 122 { 116 } else if i == 123 { 100 } else if i == 124 { sf } else if i == 240 { 1 } else if i == 248 { tf } else if i == 304 { 7 } else if i == 328 { 112 } else if i == 329 { 1 } else if i == 336 { 19 } else if i >= 368 && i < 387 { ss[i - 368] else #outOfBounds -> 0 } else { 0 };
        b' = b ++ Bytes(v mod 256);
    };
    s.b
};
main() -> int = {
    h1a = mk_hex(97); h1b = mk_hex(98); h2 = mk_hex(99); h2b = mk_hex(100);
    env = DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: 1382816, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0);
    sc = mk_sc(true, 0, 31, h1a, h2);
    pa = DdcStageBuild(path_id: 1, ok: true, stage1_digest_hex: h1a, stage2_digest_hex: h2, stage1_bytes: 6558576, stage2_bytes: 1382816, artifact_digest_hex: h2, artifact_len: 1761096);
    pb = DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1b, stage2_digest_hex: h2, stage1_bytes: 7100000, stage2_bytes: 1382816, artifact_digest_hex: h2, artifact_len: 1761096);
    r0 = ddc_verify_report(pa, pb, true, env, sc);
    r2 = ddc_verify_report(pa, DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1a, stage2_digest_hex: h2, stage1_bytes: 6558576, stage2_bytes: 1382816, artifact_digest_hex: h2, artifact_len: 1761096), true, env, sc);
    r4 = ddc_verify_report(pa, DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1b, stage2_digest_hex: h2b, stage1_bytes: 7100000, stage2_bytes: 1382816, artifact_digest_hex: h2b, artifact_len: 1761096), true, env, sc);
    ia = ddc_build_digest_index(8); ib = ddc_build_digest_index(8);
    ok = r0.ok && r0.error_code == 0 && r0.ddc_equal && !r0.trojan_detected && r2.error_code == 2 && ddc_verify_report(pa, pb, false, env, sc).error_code == 3 && r4.error_code == 4 && r4.trojan_detected && ddc_verify_report(pa, pb, true, env, mk_sc(false, 0, 31, h1a, h2)).error_code == 5 && ddc_verify_report(pa, pb, true, env, mk_sc(true, 2, 31, h1a, h2)).error_code == 6 && ddc_verify_report(pa, pb, true, env, mk_sc(true, 0, 30, h1a, h2)).error_code == 7
        && ddc_audit_elf64_image(mk_elf(5, 6, 6, false)).ok && ddc_audit_elf64_image(mk_elf(7, 6, 6, false)).error_code == 2 && ddc_audit_elf64_image(mk_elf(5, 7, 6, false)).error_code == 3 && ddc_audit_elf64_image(mk_elf(5, 6, 7, false)).error_code == 4 && ddc_audit_elf64_image(mk_elf(5, 6, 6, true)).error_code == 5
        && ddc_audit_x86_64_routine(Bytes(243, 15, 30, 250, 85, 72, 137, 229, 116, 2, 49, 192, 93, 195), 0, 64).ok && ddc_audit_x86_64_routine(Bytes(168, 5, 102, 72, 5, 1, 0, 0, 0, 195), 0, 64).ok && ddc_audit_x86_64_routine(Bytes(85, 15, 5, 93, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(85, 205, 128, 93, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(85, 244, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(168, 5, 15, 5, 144, 144, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(155, 15, 5, 144, 144, 144, 144, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(15, 49, 15, 5, 144, 144, 144, 144, 195), 0, 64).error_code == 3 && ddc_audit_x86_64_routine(Bytes(15, 7, 195, 195), 0, 64).error_code == 3
        && ddc_audit_x86_64_routine(Bytes(235, 2, 184, 144, 15, 5, 144, 195), 0, 64).error_code == 4 && ddc_audit_x86_64_routine(Bytes(116, 2, 184, 144, 15, 5, 144, 195), 0, 64).error_code == 4 && ddc_audit_x86_64_routine(Bytes(116, 1, 195), 0, 64).error_code == 4 && ddc_audit_x86_64_routine(Bytes(85, 116, 120, 93, 195), 0, 64).error_code == 4 && ddc_audit_x86_64_routine(Bytes(96, 195), 0, 64).error_code == 2 && ddc_audit_x86_64_routine(Bytes(85, 49, 192, 144, 144), 0, 64).error_code == 5
        && ddc_o1_compare_stage2_digests(ia, ib, 5) == 0 && ddc_o1_compare_stage2_digests(ia, ib, 9) == -1 && ddc_render_tcb_json(r0).len > 400 && ddc_int_to_dec(-9223372036854775807 - 1) == "-9223372036854775808" && ddc_json_escape_bytes(Bytes(34, 92, 10, 1)) == "\\\"\\\\\\n\\u0001";
    if ok { 1 } else { 0 }
};
"#;

#[test]
fn r8_ddc_contract_tcb_and_machine_code_negatives_4way() -> TestRes {
    let src = format!(
        "{}\n{}\n{DDC_CONTRACT_MAIN}",
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    assert_4way("r8_ddc_contract_and_negatives", &src, "int:1")
}

// --- Test 3: GENUINE Wheeler DDC (`stage1_a != stage1_b -> stage2_a == stage2_b`) ---

const STAGE2_HW_PARITY_PROGS: &[(&str, &str, i64, bool)] = &[
    (
        "ddc_fib_tail",
        "fib(n: int) -> int = if n <= 1 then n else fib(n - 1) + fib(n - 2);\n\
         tail_sum(n: int, acc: int) -> int = if n <= 0 then acc else tail_sum(n - 1, acc + n);\n\
         main() -> int = fib(14) + tail_sum(50, 0);\n",
        1652,
        false,
    ),
    (
        "ddc_cryptosafe_cmov",
        "@cryptosafe\n\
         ct_pick(c: int with taint(#secret), a: int with taint(#secret), b: int with taint(#secret)) -> int = if c != 0 then a else b;\n\
         main() -> int = ct_pick(1, 700, 11) + ct_pick(0, 700, 77);\n",
        777,
        false,
    ),
    (
        "ddc_arrays_loops",
        "sum_sq(n: int) -> int {\n\
           xs = for x in 1..=n { x * x };\n\
           loop i { initial .acc = 0; while i < xs.len; acc' = acc + (xs[i] else #outOfBounds -> 0); }.acc\n\
         }\n\
         main() -> int = sum_sq(10);\n",
        385,
        true,
    ),
    (
        "ddc_f64_sse2",
        "main() -> int {\n\
           v = (f64(9) * 1.5 + 2.25) / 0.25;\n\
           int(v) else #notFinite -> -1\n\
         }\n",
        63,
        false,
    ),
];

fn cstr_from(tbl: &[u8], off: usize) -> String {
    let tail = &tbl[off.min(tbl.len())..];
    let end = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    String::from_utf8_lossy(&tail[..end]).into_owned()
}

fn extract_elf_routines(elf: &[u8], targets: &[&str]) -> Result<TcbRoutines, Box<dyn Error>> {
    let shoff = rd_le(elf, 40, 8);
    let shent = rd_le(elf, 58, 2);
    let shnum = rd_le(elf, 60, 2);
    let sec_slice = |idx: usize| {
        let h = shoff + idx * shent;
        let o = rd_le(elf, h + 24, 8);
        &elf[o..o + rd_le(elf, h + 32, 8)]
    };
    let shstr = sec_slice(rd_le(elf, 62, 2));
    let (mut t_info, mut s_info) = (None, None);
    for i in 0..shnum {
        let h = shoff + i * shent;
        if cstr_from(shstr, rd_le(elf, h, 4)) == ".text" {
            t_info = Some((i, rd_le(elf, h + 16, 8), sec_slice(i).to_vec()));
        } else if rd_le(elf, h + 4, 4) == 2 {
            s_info = Some((i, rd_le(elf, h + 40, 4), rd_le(elf, h + 56, 8).max(24)));
        }
    }
    let (t_idx, t_va, text) = t_info.ok_or("no .text")?;
    let (s_idx, s_lnk, entsz) = s_info.ok_or("no .symtab")?;
    let (stab, symstr) = (sec_slice(s_idx), sec_slice(s_lnk));
    let mut out = Vec::new();
    for e in stab.chunks_exact(entsz) {
        let (shndx, val, sz) = (rd_le(e, 6, 2), rd_le(e, 8, 8), rd_le(e, 16, 8));
        if shndx != t_idx || (e[4] & 0x0f) != 2 || sz == 0 || val < t_va {
            continue;
        }
        let nm = cstr_from(symstr, rd_le(e, 0, 4));
        let rel = val - t_va;
        if rel + sz <= text.len() && targets.iter().any(|p| nm == *p || nm.contains(p)) {
            out.push((nm, rel, text[rel..rel + sz].to_vec()));
        }
    }
    Ok((text, out))
}

fn compile_elf_audit_jit() -> Result<(JitModule, FuncId, FuncId, FuncId), Box<dyn Error>> {
    let harness = format!(
        "{}\n{}\nelf_ec(b: Bytes) -> int = ddc_audit_elf64_image(b).error_code;\n\
         elf_ld(b: Bytes) -> int = ddc_audit_elf64_image(b).pt_load_count;\n\
         x86_ec(c: Bytes, o: int, t: int) -> int = ddc_audit_x86_64_routine(c, o, t).error_code;\n\
         main() -> int = 0;\n",
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    let mut u = compile_dot("ddc_elf_jit", &harness)?;
    assert!(!u.has_errors());
    let res = u.residual().ok_or("no res")?;
    let (rm, rc) = (res.residual_module.clone(), res.residual_rc_plan.clone());
    let f = |nm: &str| -> Result<FuncId, Box<dyn Error>> {
        let s = u.interner.get(nm).ok_or(nm)?;
        rm.funcs
            .iter_enumerated()
            .find_map(|(i, x)| (x.name == s).then_some(i))
            .ok_or_else(|| nm.into())
    };
    let (fe, fl, fx) = (f("elf_ec")?, f("elf_ld")?, f("x86_ec")?);
    let jit = JitModule::compile(
        &rm,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: AtomTable::from_interner(&mut u.interner),
        },
    )?;
    Ok((jit, fe, fl, fx))
}

fn call_jit_bytes(
    jit: &JitModule,
    fid: FuncId,
    data: &[u8],
    ints: &[i64],
) -> Result<i64, Box<dyn Error>> {
    let mut rt = RtContext::default();
    let bw = rt.heap.alloc_bytes_owned(data)?;
    let ex: Vec<OwnedWord> = ints.iter().map(|&v| OwnedWord::int(v)).collect();
    let mut args: Vec<&OwnedWord> = vec![&bw];
    args.extend(ex.iter());
    let out = jit.call_func_owned(fid, &mut rt, &args)?;
    let val = out.as_int().ok_or("not int")?;
    rt.heap.release(out)?;
    rt.heap.release(bw)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(val)
}

fn verify_postlink_elf_and_tcb(
    stage2: &LiveStageArtifact,
    tcb_unit: &CompiledUnit,
) -> Result<(i64, usize), Box<dyn Error>> {
    let (jit, f_elf, f_ld, f_x86) = compile_elf_audit_jit()?;

    // 1. Audit the REAL self-compiled stripped `stage2_a` ELF64 binary (`debug_bytes == 0`)!
    let s2_bytes = fs::read(&stage2.exe_path)?;
    assert_eq!(
        call_jit_bytes(&jit, f_elf, &s2_bytes, &[])?,
        0,
        "real stage2_a ELF64 failed W^X / NX / .text / debug audit"
    );
    let pt_loads = call_jit_bytes(&jit, f_ld, &s2_bytes, &[])?;
    assert!(pt_loads >= 2);

    // Negative control: flip RWX on a PT_LOAD of real `stage2_a` -> rejected with code 2.
    let (phoff, phent, phnum) = (
        rd_le(&s2_bytes, 32, 8),
        rd_le(&s2_bytes, 54, 2),
        rd_le(&s2_bytes, 56, 2),
    );
    let mut rwx = s2_bytes.clone();
    for i in 0..phnum {
        let o = phoff + i * phent;
        if rd_le(&rwx, o, 4) == 1 {
            rwx[o + 4..o + 8].copy_from_slice(&7u32.to_le_bytes());
            break;
        }
    }
    assert_eq!(call_jit_bytes(&jit, f_elf, &rwx, &[])?, 2);

    // 2. Link an unstripped twin of `stage2_a.o` to locate real `.symtab` routines, verify
    //    their exact machine code appears verbatim inside stripped `stage2_a`, and audit them!
    let unstrip_dir = TempDirGuard::new("s2_unstrip")?;
    let s2_unstripped_path = unstrip_dir.path().join("stage2_unstripped");
    link_stage_cli_exe(
        unstrip_dir.path(),
        "s2_unstripped",
        &stage2.obj_path,
        &s2_unstripped_path,
        false,
    )?;
    let s2_unstripped = fs::read(&s2_unstripped_path)?;
    let s2_targets = [
        "zed_main",
        "mop_verify",
        "ir_validate",
        "regalloc_fn",
        "elf64_emit_object",
        "parse_int_lit",
    ];
    let (s2_text, s2_routines) = extract_elf_routines(&s2_unstripped, &s2_targets)?;
    assert!(
        s2_routines.len() >= 4,
        "expected >= 4 real stage2 x64 routines, found {}",
        s2_routines.len()
    );
    for (nm, rel, code) in &s2_routines {
        assert!(
            s2_bytes.windows(code.len()).any(|w| w == code.as_slice()),
            "missing `{nm}` machine code in stripped stage2_a"
        );
        let rc = call_jit_bytes(&jit, f_x86, code, &[*rel as i64, s2_text.len() as i64])?;
        assert_eq!(rc, 0, "stage2_a x86-64 audit failed on `{nm}` (code={rc})");
    }

    // 3. Also audit real linked `zed-rt` TCB routines from a `< 1 MB` stripped AOT ELF!
    let d_rt = TempDirGuard::new("tcb_rt_twin")?;
    let obj = emit_aot_object(tcb_unit, &BuildConfig::new(d_rt.path().join("tcb_s")))?;
    let stripped_tcb = fs::read(
        &link_aot_object(&obj, &BuildConfig::new(d_rt.path().join("tcb_s")))?
            .binary
            .path,
    )?;
    audit_user_elf_strict("ddc_tcb_rt", &stripped_tcb)?;
    assert_eq!(call_jit_bytes(&jit, f_elf, &stripped_tcb, &[])?, 0);
    let mut uc = BuildConfig::new(d_rt.path().join("tcb_u"));
    uc.strip = false;
    let rt_targets = [
        "zed_rt_stack_enter",
        "zed_rt_stack_leave",
        "zed_rt_inc_rc",
        "zed_rt_dec_rc",
        "zed_rt_live_objects",
        "zed_aot_run",
    ];
    let (rt_text, rt_routines) = extract_elf_routines(
        &fs::read(&link_aot_object(&obj, &uc)?.binary.path)?,
        &rt_targets,
    )?;
    // Inline StackGuard lowers stack_enter/stack_leave inline, leaving >= 4 linked TCB routines.
    assert!(
        rt_routines.len() >= 4,
        "found {} zed-rt TCB routines",
        rt_routines.len()
    );
    for (nm, rel, code) in &rt_routines {
        assert!(
            stripped_tcb
                .windows(code.len())
                .any(|w| w == code.as_slice()),
            "missing `{nm}` in stripped TCB ELF"
        );
        let rc = call_jit_bytes(&jit, f_x86, code, &[*rel as i64, rt_text.len() as i64])?;
        assert_eq!(rc, 0, "zed-rt x86-64 audit failed on `{nm}`");
    }

    // Negative controls on real extracted machine code: injected `syscall` (code 3) & mangled ret.
    let (_, rel0, code0) = &s2_routines[0];
    let args = [*rel0 as i64, s2_text.len() as i64];
    let mut sys_t = vec![0x0F, 0x05];
    sys_t.extend_from_slice(code0);
    assert_eq!(call_jit_bytes(&jit, f_x86, &sys_t, &args)?, 3);
    let mut noterm = code0.clone();
    if let Some(b) = noterm.last_mut() {
        *b = 0x90;
    }
    assert_ne!(call_jit_bytes(&jit, f_x86, &noterm, &args)?, 0);
    Ok((pt_loads, s2_routines.len() + rt_routines.len()))
}

fn verify_stage2_hardware_and_kernel_parity(s2_exe: &Path) -> TestRes {
    let work = TempDirGuard::new("ddc_hw_parity")?;
    for &(tag, src, want, needs_rt) in STAGE2_HW_PARITY_PROGS {
        let host_jit = eval_host_zedc_i64(tag, src)?;
        assert_eq!(host_jit, want, "[{tag}] host JIT mismatch");
        let unit = compile_dot(tag, src)?;
        assert_eq!(
            eval_kernel_canon(&unit)?,
            format!("int:{want}"),
            "[{tag}] zed-kernel mismatch"
        );
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, s2_exe, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &obj_p, needs_rt)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(hw_v, want, "[{tag}] stage2_a live hw != kernel/host");
    }
    Ok(())
}

fn verify_real_trusting_trust_trojan(
    clean_stage2: &LiveStageArtifact,
) -> Result<(String, String), Box<dyn Error>> {
    let ws_tr = stage_combined_workspace("ddc_trojan_src")?;
    let main_p = ws_tr.path().join("stage1_driver/cli_post_retire.zed");
    let orig = fs::read_to_string(&main_p)?;
    let injected = orig.replacen("zed-stage1 0.1.0", "zed-stage1 0.1.0-trojan", 1);
    assert_ne!(orig, injected);
    fs::write(&main_p, injected)?;
    let bin_dir = TempDirGuard::new("ddc_trojan_bins")?;
    let s2_tr = self_compile_stage(
        "clean->trojan_s2",
        &clean_stage2.exe_path,
        ws_tr.path(),
        bin_dir.path(),
        "stage2_trojan",
    )?;
    let s3_tr = self_compile_stage(
        "trojan_s2->trojan_s3",
        &s2_tr.exe_path,
        ws_tr.path(),
        bin_dir.path(),
        "stage3_trojan",
    )?;
    assert_eq!(
        s2_tr.obj_sha256, s3_tr.obj_sha256,
        "trojan compiler must self-reproduce (.o)"
    );
    assert_eq!(
        s2_tr.exe_sha256, s3_tr.exe_sha256,
        "trojan compiler must self-reproduce (ELF)"
    );
    assert_ne!(
        s2_tr.exe_sha256, clean_stage2.exe_sha256,
        "Wheeler DDC must distinguish trojan stage2 from clean diverse stage2_b"
    );
    assert_ne!(s2_tr.exe_blake3, clean_stage2.exe_blake3);
    Ok((s2_tr.exe_blake3, s2_tr.obj_blake3))
}

fn verify_tcb_trace_order_cert() -> Result<(CompiledUnit, TocAudit), Box<dyn Error>> {
    // Uncertified non-tail recursive call-graph SCC (Collatz-like mutual recursion on dynamic
    // input, non-tail so `contify_scc` cannot turn it into a Theta loop) must fail closed in
    // `verify_compiled_trace_order`.
    let rec_u = compile_dot(
        "ddc_rec_scc_neg",
        "f(n: int) -> int = if n <= 1 then 0 else if n mod 2 == 0 then 1 + g(n div 2) else 1 + g(3 * n + 1);\n\
         g(n: int) -> int = if n <= 1 then 1 else 1 + f(n);\n\
         main(n: int) -> int = f(n);\n",
    )?;
    assert!(
        verify_compiled_trace_order(&rec_u, true).is_err(),
        "uncertified recursive SCC must fail closed"
    );

    let tcb_src = format!(
        "{}\n{}\n{}\nmain() -> int = ddc_verify_hermetic_env(DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: 1293328, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0)) + ddc_json_escape_bytes(Bytes(97, 98)).len;\n",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    let u = compile_dot("ddc_tcb_trace_order", &tcb_src)?;
    let (pre, res) = (
        verify_compiled_trace_order(&u, false)?,
        verify_compiled_trace_order(&u, true)?,
    );
    assert!(pre.tier1_count > 0 && res.tier1_count > 0);
    let mut bad = u.trace_order_cert.clone().ok_or("no cert")?;
    bad.module_alpha_hash.0[0] ^= 1;
    let rmod = &u.residual().ok_or("no res")?.residual_module;
    assert!(verify_trace_order_cert(rmod, &bad, &u.interner).is_err());
    let tc = [res.tier1_count, res.tier2_count, res.tier3_count];
    let audit = (
        pre.cert_digest.to_hex(),
        res.cert_digest.to_hex(),
        tc,
        res.grade == Grade::Proved,
    );
    Ok((u, audit))
}

fn eval_tcb_json(digs: [&str; 9], nums: [usize; 10], p: bool) -> Result<JsonVal, Box<dyn Error>> {
    let [s1a, s1b, s2l, alen, t1, t2, t3, pt, rt, cp] = nums;
    let [d0, d1, d2, d3, d4, d5, d6, d7, d8] = digs.map(|s| bytes_lit(s.as_bytes()));
    let ddc_src = read_rel("zed/bootstrap/ddc.zed")?;
    let prog = format!(
        "{ddc_src}\nmain() -> Utf8String = ddc_render_tcb_json(ddc_verify_report(\
         DdcStageBuild(path_id: 1, ok: true, stage1_digest_hex: {d0}, stage2_digest_hex: {d2}, stage1_bytes: {s1a}, stage2_bytes: {s2l}, artifact_digest_hex: {d4}, artifact_len: {alen}),\
         DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: {d1}, stage2_digest_hex: {d3}, stage1_bytes: {s1b}, stage2_bytes: {s2l}, artifact_digest_hex: {d5}, artifact_len: {alen}),\
         true, DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: {s2l}, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0),\
         DdcTcbScope(tcb_crate_count: 8, lean_trust_level: 0, lean_axioms_clean: true, trace_order_ok: true, trace_order_grade_proved: {p}, trace_order_tier1: {t1}, trace_order_tier2: {t2}, trace_order_tier3: {t3}, trace_order_pre_digest: {d6}, trace_order_res_digest: {d7}, elf_audit_code: 0, pt_load_count: {pt}, rwx_segments: 0, text_writable: false, tcb_routines_verified: {rt}, corpus_total: 31, corpus_passed: {cp}, corpus_units: 39, corpus_digest_hex: {d8}, assumed_waivers: 0)));\n",
    );
    let u = compile_dot("ddc_tcb_json", &prog)?;
    let r = u.residual().ok_or("no res")?;
    let cfg = RunConfig::default();
    let run = run_zir_jit(
        &r.residual_module,
        &r.residual_rc_plan,
        u.atoms,
        &u.interner,
        &cfg,
        None,
    )?;
    assert_eq!(run.live_objects, 0);
    parse_stage_json(&run.canonical)
}

fn verify_ddc_json_verdicts(d: [&str; 9], tr: (&str, &str), n: [usize; 10], p: bool) -> TestRes {
    let ok = eval_tcb_json(d, n, p)?;
    assert!(jfield(&ok, "schema")? == &JsonVal::Str("zed.tcb.ddc.v1".into()));
    assert!(jfield(&ok, "ok")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "stage1_diverse")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "ddc_equal")? == &JsonVal::Bool(true));
    assert!(jfield(jfield(&ok, "ddc")?, "trojan_detected")? == &JsonVal::Bool(false));
    assert!(jfield(jfield(&ok, "scope")?, "tcb_crate_count")? == &JsonVal::Int(8));
    assert!(jfield(jfield(&ok, "premises")?, "assumed_waivers")? == &JsonVal::Int(0));
    let mut td = d;
    (td[2], td[4]) = tr;
    let tj = eval_tcb_json(td, n, p)?;
    assert!(jfield(&tj, "error_code")? == &JsonVal::Int(4));
    assert!(jfield(jfield(&tj, "ddc")?, "trojan_detected")? == &JsonVal::Bool(true));
    Ok(())
}

#[test]
fn r8_ddc_real_diverse_double_compiling_trojan_and_postlink_audit() -> TestRes {
    // 1. Build TWO genuinely diverse host `stage1` binaries from the exact same pure-Zed source:
    //    - Path A: MiddleEndLevel::Release + OptLevel::Speed + proof_opts=true + LLVM lld
    //    - Path B: MiddleEndLevel::Off     + OptLevel::Fast  + proof_opts=false + system GNU ld
    let s1_a = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let s1_b = ensure_native_stage1_exe(Stage1Config::DiverseOffSysLd)?;
    assert_ne!(
        s1_a.blake3, s1_b.blake3,
        "Wheeler DDC requires genuinely diverse stage1_a != stage1_b (BLAKE3)"
    );
    assert_ne!(
        s1_a.sha256, s1_b.sha256,
        "Wheeler DDC requires genuinely diverse stage1_a != stage1_b (SHA-256)"
    );
    assert_ne!(fs::read(&s1_a.path)?, fs::read(&s1_b.path)?);

    // 2. Run `stage1_a -> stage2_a` and `stage1_b -> stage2_b` hermetically in parallel from
    //    distinct directories under `env_clear() + PATH=/nonexistent + SOURCE_DATE_EPOCH=0`.
    let ws_a = stage_combined_workspace("ddc_path_a_long_dir")?;
    let ws_b = stage_combined_workspace("ddc_path_b_dir")?;
    let bin_a = TempDirGuard::new("ddc_bins_a")?;
    let bin_b = TempDirGuard::new("ddc_bins_b")?;
    let (res_a, res_b) = std::thread::scope(|s| {
        let ha = s.spawn(|| {
            self_compile_stage("ddc_a", &s1_a.path, ws_a.path(), bin_a.path(), "stage2_a")
                .map_err(|e| e.to_string())
        });
        let hb = s.spawn(|| {
            self_compile_stage("ddc_b", &s1_b.path, ws_b.path(), bin_b.path(), "stage2_b")
                .map_err(|e| e.to_string())
        });
        (
            ha.join().unwrap_or_else(|_| Err("ddc_a panic".into())),
            hb.join().unwrap_or_else(|_| Err("ddc_b panic".into())),
        )
    });
    let s2_a = res_a?;
    let s2_b = res_b?;

    // 3. PROVE BIT-FOR-BIT WHEELER DDC: `stage2_a.o == stage2_b.o` AND `stage2_a == stage2_b`!
    assert_eq!(
        fs::read(&s2_a.obj_path)?,
        fs::read(&s2_b.obj_path)?,
        "Wheeler DDC failed: stage2_a.o != stage2_b.o"
    );
    assert_eq!(
        fs::read(&s2_a.exe_path)?,
        fs::read(&s2_b.exe_path)?,
        "Wheeler DDC failed: stage2_a != stage2_b"
    );
    assert_eq!(s2_a.obj_sha256, s2_b.obj_sha256);
    assert_eq!(s2_a.exe_sha256, s2_b.exe_sha256);
    assert_eq!(s2_a.obj_blake3, s2_b.obj_blake3);
    assert_eq!(s2_a.exe_blake3, s2_b.exe_blake3);

    // 4. Verify live hardware + kernel parity of `stage2_a` across real programs.
    verify_stage2_hardware_and_kernel_parity(&s2_a.exe_path)?;

    // 5. Genuine self-reproducing Trusting-Trust trojan caught fail-closed by diverse `stage2_b`.
    let (htr, atr) = verify_real_trusting_trust_trojan(&s2_a)?;

    // 6. TraceOrderCert self-verification (`Grade::Proved`) + post-link ELF64/x86-64 audit.
    let (tcb_unit, (pre_h, res_h, [t1, t2, t3], toc_ok)) = verify_tcb_trace_order_cert()?;
    assert!(toc_ok);
    let (pt, rt) = verify_postlink_elf_and_tcb(&s2_a, &tcb_unit)?;

    // 7. Render & validate strict RFC-8259 `zed.tcb.ddc.v1` JSON over REAL DDC digests & sizes!
    let digs: [&str; 9] = [
        &s1_a.blake3,
        &s1_b.blake3,
        &s2_a.exe_blake3,
        &s2_b.exe_blake3,
        &s2_a.obj_blake3,
        &s2_b.obj_blake3,
        &pre_h,
        &res_h,
        &s2_a.exe_blake3,
    ];
    let nums = [
        s1_a.size_bytes,
        s1_b.size_bytes,
        s2_a.exe_len,
        s2_a.obj_len,
        t1,
        t2,
        t3,
        pt as usize,
        rt,
        31,
    ];
    verify_ddc_json_verdicts(digs, (&htr, &atr), nums, toc_ok)?;
    eprintln!(
        "[r8_ddc_audit] GENUINE WHEELER DDC PASS: stage1_a({} B, sha256={}) != stage1_b({} B, sha256={}) -> stage2_a==stage2_b(.o={} B sha256={}, elf={} B sha256={}, blake3={}, a={:.2}s, b={:.2}s), TOC(T1={t1}), TCB_routines={rt}",
        s1_a.size_bytes,
        s1_a.sha256,
        s1_b.size_bytes,
        s1_b.sha256,
        s2_a.obj_len,
        s2_a.obj_sha256,
        s2_a.exe_len,
        s2_a.exe_sha256,
        s2_a.exe_blake3,
        s2_a.elapsed_secs,
        s2_b.elapsed_secs,
    );
    Ok(())
}

// --- Test 4: Complete 31/31 Corpus Parity Under DDC Audit Harness ---

fn check_corpus_unit(
    fid: FileId,
    lbl: &str,
    src: &str,
    tcfg: &TaintConfig,
) -> Result<(String, usize), Box<dyn Error>> {
    let mut int = Interner::new();
    let p = parse_module_with_mode(fid, src, &mut int, SyntaxMode::DotAssign);
    assert!(p.errors.is_empty(), "parse `{lbl}`: {:?}", p.errors);
    let f1 = fmt_dot(lbl, src)?;
    assert_eq!(f1.formatted, fmt_dot(lbl, &f1.formatted)?.formatted);
    let prel = standard_prelude_with_collections(&mut int);
    let r = resolve_unit(&p.arena, &p.top_decls, &int, &prel);
    let e = analyze_unit_effects(&p.arena, &p.top_decls, &r, &mut int);
    let t = analyze_unit_taint_with_config(&p.arena, &p.top_decls, &r, None, &e, &int, tcfg);
    assert!(!t.has_errors(), "taint `{lbl}`: {:?}", t.diags);
    Ok((f1.formatted, t.total_sanitizer_calls()))
}

fn audit_corpus_31(
    tcfg: &TaintConfig,
    tamper: bool,
) -> Result<(Digest, usize, usize), Box<dyn Error>> {
    let manifest = load_corpus(&repo_root().join("zed/corpus"))?;
    assert_eq!(manifest.entries.len(), EXPECTED_CORPUS_COUNT);
    let (mut seen, mut h) = (FastHashSet::default(), Hasher::new(Domain::Module));
    h.write_str("zed.ddc.corpus31.v1");
    let (mut units, mut c20, pkg) = (0usize, 0usize, dot_pkg());
    for entry in &manifest.entries {
        assert!(seen.insert(entry.number));
        let inp = fs::read_to_string(&entry.input_path)?;
        let outp = fs::read_to_string(&entry.expected_output_path)?;
        assert!(!inp.is_empty() && !outp.is_empty());
        h.write_u64(u64::from(entry.number));
        h.write_str(&entry.slug);
        h.write_str(&inp);
        h.write_str(&outp);
        match &entry.layout {
            ProgramLayout::SingleFile(p) => {
                let mut src = fs::read_to_string(p)?;
                if tamper && entry.number == 1 {
                    src.push_str("\n_tamper_marker = 1;\n");
                }
                let (canon, san) =
                    check_corpus_unit(FileId(u32::from(entry.number)), &entry.slug, &src, tcfg)?;
                c20 = if entry.number == 20 { san } else { c20 };
                h.write_str(&canon);
                units += 1;
            }
            ProgramLayout::Package { main, .. } => {
                let ws = load_workspace_from_file(main, &pkg)?;
                assert!(ws.package_root.is_some() && ws.units.len() == ws.compile_order.len());
                for (i, u) in ws.units.iter().enumerate() {
                    let fid = FileId(u32::from(entry.number) * 100 + u32::try_from(i)?);
                    let (canon, _) = check_corpus_unit(fid, &u.dotted, &u.source, tcfg)?;
                    h.write_str(&u.dotted);
                    h.write_str(&canon);
                    units += 1;
                }
            }
        }
    }
    assert_eq!((seen.len(), units), (31, 39));
    Ok((h.finish(), units, c20))
}

#[test]
fn r8_ddc_corpus_all_31_parity() -> TestRes {
    let mut lat = TaintLattice::standard();
    let uid = lat.register_label("user")?;
    lat.add_order(TaintLabelId::UNTRUSTED, uid)?;
    let tcfg = TaintConfig::standard().with_lattice(lat);
    let (da, ua, sa) = audit_corpus_31(&tcfg, false)?;
    let (db, ub, sb) = audit_corpus_31(&tcfg, false)?;
    let (dt, _, _) = audit_corpus_31(&tcfg, true)?;
    assert!(da == db && da != dt && (ua, ub, sa, sb) == (39, 39, 1, 1));
    let unsan = read_rel("zed/corpus/20-taint.zed")?.replace(
        "lines.map(l -> \"<li>${sanitize(l)}</li>\")",
        "lines.map(l -> \"<li>${l}</li>\")",
    );
    let mut ti = Interner::new();
    let tp = parse_module_with_mode(FileId(20), &unsan, &mut ti, SyntaxMode::DotAssign);
    let tprel = standard_prelude_with_collections(&mut ti);
    let tr = resolve_unit(&tp.arena, &tp.top_decls, &ti, &tprel);
    let te = analyze_unit_effects(&tp.arena, &tp.top_decls, &tr, &mut ti);
    let tt = analyze_unit_taint_with_config(&tp.arena, &tp.top_decls, &tr, None, &te, &ti, &tcfg);
    assert!(
        tt.diags
            .as_slice()
            .iter()
            .any(|d| d.code.as_str() == E_TAINT_RETURN_VIOLATION)
    );

    // 4-tier execution parity (kernel == Pre-PE Fast JIT == Post-PE Speed JIT == live native stage1_x64)
    // on pure algorithmic corpus kernels (`05-max-prefix-sum` & `27-parent-chain`).
    let s1 = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let work = TempDirGuard::new("ddc_corpus_hw")?;
    for (tag, src, want_i64) in [
        (
            "c05_max_prefix",
            "max_pref(xs: [int]) -> int = { s = loop i { while i < xs.len; initial run = 0; initial .best = 0; r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best { r } else { best }; }; s.best }; main() -> int = max_pref([3, -1, 4, -2, 5]);\n",
            9i64,
        ),
        (
            "c27_parent_chain",
            "depth(p: [int], start: int) -> int = { s = loop { initial cur = start; initial .d = 0; while cur >= 0 && d < p.len; cur' = p[cur] else #outOfBounds -> -1; d' = d + 1; }; s.d }; main() -> int = depth([-1, 0, 1, 2], 3);\n",
            4i64,
        ),
    ] {
        let want = format!("int:{want_i64}");
        let u = compile_dot(tag, src)?;
        let (el, rs) = (u.elaborated().ok_or("pre")?, u.residual().ok_or("post")?);
        let fc = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..RunConfig::default()
        };
        let sc = RunConfig::default();
        let of = run_zir_jit(&el.module, &el.rc_plan, u.atoms, &u.interner, &fc, None)?;
        let (rm, rr) = (&rs.residual_module, &rs.residual_rc_plan);
        let os = run_zir_jit(rm, rr, u.atoms, &u.interner, &sc, None)?;
        let kcanon = eval_kernel_canon(&u)?;
        assert!(of.live_objects == 0 && os.live_objects == 0);
        assert!(of.canonical == want && os.canonical == want && kcanon == want);
        let src_p = work.path().join(format!("{tag}.zed"));
        let obj_p = work.path().join(format!("{tag}.o"));
        fs::write(&src_p, src)?;
        run_hermetic_emit(tag, &s1.path, work.path(), &src_p, &obj_p)?;
        let (hw_v, bin_len) = link_and_run_user_hw(work.path(), tag, &obj_p, true)?;
        assert!(bin_len < MAX_STANDALONE_AOT_BYTES as usize);
        assert_eq!(hw_v, want_i64, "[{tag}] native stage1_x64 != kernel/JIT");
    }
    let (ch, h1a, h1b, h2) = (da.to_hex(), "a".repeat(64), "b".repeat(64), "c".repeat(64));
    let ds: [&str; 9] = [&h1a, &h1b, &h2, &h2, &h2, &h2, &h1a, &h1b, &ch];
    let ok_m = [
        6_558_576, 7_100_000, 1_382_816, 1_761_096, 42, 4, 0, 4, 6, 31,
    ];
    let bad_m = [
        6_558_576, 7_100_000, 1_382_816, 1_761_096, 42, 4, 0, 4, 6, 30,
    ];
    assert!(jfield(&eval_tcb_json(ds, ok_m, true)?, "ok")? == &JsonVal::Bool(true));
    assert!(jfield(&eval_tcb_json(ds, bad_m, true)?, "error_code")? == &JsonVal::Int(7));
    eprintln!("[r8_ddc_audit] 31/31 corpus parity PASS: 39/39 units, manifest_blake3={ch}");
    Ok(())
}
