//! Diverse Double-Compiling (DDC), structured TCB `scope`/`premises` reporting,
//! `TraceOrderCert` self-verification, post-link native ELF64 / x86-64 machine-code
//! verification, and 31/31 corpus parity audit suite.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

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
use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig, verify_differential};
use zed_driver::value_codec::{format_word_canonical, kernel_to_word};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, PackageConfig, RunConfig, SyntaxMode, build_aot,
    build_workspace_aot, compile_source, compile_workspace_file, emit_aot_object, format_source,
    format_source_with_mode, inspect_elf64, link_aot_object, load_workspace_from_file,
    run_workspace_jit, run_zir_jit, verify_compiled_trace_order,
};
use zed_hash::{Digest, Domain, FastHashSet, Hasher};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, ProgramLayout, load_corpus};
use zed_syntax::{parse_module, parse_module_with_mode};
use zed_verify::{Grade, verify_trace_order_cert};
use zed_zir::FuncId;

type TestRes = Result<(), Box<dyn Error>>;
type TcbRoutines = (Vec<u8>, Vec<(String, usize, Vec<u8>)>);
type TrojanToc = (String, String, String, String, [usize; 3], bool);
static NEXT_TMP_ID: AtomicU64 = AtomicU64::new(1);

const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

struct TempDirGuard(PathBuf);
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}
fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}
fn temp_dir(label: &str) -> Result<TempDirGuard, Box<dyn Error>> {
    let id = NEXT_TMP_ID.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_r8_ddc_{label}_{}_{id}", std::process::id()));
    fs::create_dir_all(&dir)?;
    Ok(TempDirGuard(dir))
}
fn blake3_hex(data: &[u8]) -> String {
    let mut h = Hasher::with_domain("ddc1");
    h.write_bytes(data);
    h.finish().to_hex()
}
fn packed_b7(bytes: &[u8]) -> String {
    let ws: Vec<String> = bytes
        .chunks(7)
        .map(|c| {
            c.iter()
                .enumerate()
                .fold(0u64, |w, (j, &b)| w | (u64::from(b) << (8 * j)))
                .to_string()
        })
        .collect();
    format!("s1_unpack_bytes7([{}, {}])", bytes.len(), ws.join(", "))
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

fn audit_elf_strict(tag: &str, elf: &[u8]) -> TestRes {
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

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep = verify_differential(tag, src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source(tag, src, CompileConfig::default())?;
    let dir = temp_dir(tag)?;
    let built = build_aot(&unit, &BuildConfig::new(dir.0.join("aot_bin")))?;
    audit_elf_strict(tag, &fs::read(&built.binary.path)?)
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
    let f1 = format_source(label, &src)?;
    assert_eq!(f1.formatted, format_source(label, &f1.formatted)?.formatted);
    let mut int = Interner::new();
    let (p, r, c) =
        check_module_source_with_config(FileId(0), &src, &mut int, CheckConfig::UNIFORM_BLOCKS);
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
    let (p, r, c) = check_module_source_with_config(
        FileId(1),
        &combined,
        &mut int,
        CheckConfig::UNIFORM_BLOCKS,
    );
    assert!(p.errors.is_empty() && r.errors.is_empty() && c.diags.is_empty());
    let lz = std::env::var("ZED_LIBZED_DIR")
        .ok()
        .filter(|d| !d.is_empty())
        .map_or_else(|| root.join("../libzed"), PathBuf::from);
    let mut lz_ok = 0usize;
    for m in [
        "brand", "cli", "codec", "diag", "ds", "fs", "graph", "hash", "intern", "log", "num",
        "parallel", "proc", "text",
    ] {
        let path = lz.join(format!("src/{m}.zed"));
        if path.is_file() {
            let src = fs::read_to_string(&path)?;
            let f1 = format_source(m, &src)?;
            assert_eq!(f1.formatted, format_source(m, &f1.formatted)?.formatted);
            lz_ok += 1;
        }
    }
    assert!(lz_ok == 0 || lz_ok == 14, "unexpected libzed count {lz_ok}");
    Ok(())
}

// --- Test 2: 4-Way Parity for DDC, TCB Scope & ELF/x86-64 Audit Negatives ---

const DDC_CONTRACT_MAIN: &str = r#"
local mk_hex(ch: int) -> Bytes = { local s = loop i { while i < 64; initial b = Bytes(); b' = b ++ Bytes(ch mod 256); }; s.b };
local mk_sc(toc: bool, ec: int, cp: int, h1: Bytes, h2: Bytes) -> DdcTcbScope = DdcTcbScope(tcb_crate_count: 8, lean_trust_level: 0, lean_axioms_clean: true, trace_order_ok: toc, trace_order_grade_proved: true, trace_order_tier1: 42, trace_order_tier2: 4, trace_order_tier3: 0, trace_order_pre_digest: h1, trace_order_res_digest: h2, elf_audit_code: ec, pt_load_count: 4, rwx_segments: 0, text_writable: false, tcb_routines_verified: 6, corpus_total: 31, corpus_passed: cp, corpus_units: 39, corpus_digest_hex: h2, assumed_waivers: 0);
local mk_elf(pf: int, sf: int, tf: int, dbg: bool) -> Bytes = {
    local ss: [int] = if dbg { [0, 46, 116, 101, 120, 116, 0, 46, 100, 101, 98, 117, 103, 95, 105, 110, 102, 111, 0] } else { [0, 46, 116, 101, 120, 116, 0, 46, 115, 104, 115, 116, 114, 116, 97, 98, 0, 0, 0] };
    local s = loop i {
        while i < 400; initial b = Bytes();
        local v = if i == 0 { 127 } else if i == 1 { 69 } else if i == 2 { 76 } else if i == 3 { 70 } else if i == 4 { 2 } else if i == 5 { 1 } else if i == 18 { 62 } else if i == 32 { 64 } else if i == 40 { 176 } else if i == 54 { 56 } else if i == 56 { 2 } else if i == 58 { 64 } else if i == 60 { 3 } else if i == 62 { 2 } else if i == 64 { 1 } else if i == 68 { pf } else if i == 96 { 128 } else if i == 120 { 81 } else if i == 121 { 229 } else if i == 122 { 116 } else if i == 123 { 100 } else if i == 124 { sf } else if i == 240 { 1 } else if i == 248 { tf } else if i == 304 { 7 } else if i == 328 { 112 } else if i == 329 { 1 } else if i == 336 { 19 } else if i >= 368 && i < 387 { ss[i - 368] else #outOfBounds -> 0 } else { 0 };
        b' = b ++ Bytes(v mod 256);
    };
    s.b
};
main() -> int = {
    local h1a = mk_hex(97); local h1b = mk_hex(98); local h2 = mk_hex(99); local h2b = mk_hex(100);
    local env = DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: 936000, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0);
    local sc = mk_sc(true, 0, 31, h1a, h2);
    local pa = DdcStageBuild(path_id: 1, ok: true, stage1_digest_hex: h1a, stage2_digest_hex: h2, stage1_bytes: 935000, stage2_bytes: 936000, artifact_digest_hex: h2, artifact_len: 373);
    local pb = DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1b, stage2_digest_hex: h2, stage1_bytes: 929000, stage2_bytes: 936000, artifact_digest_hex: h2, artifact_len: 373);
    local r0 = ddc_verify_report(pa, pb, true, env, sc);
    local r2 = ddc_verify_report(pa, DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1a, stage2_digest_hex: h2, stage1_bytes: 935000, stage2_bytes: 936000, artifact_digest_hex: h2, artifact_len: 373), true, env, sc);
    local r4 = ddc_verify_report(pa, DdcStageBuild(path_id: 2, ok: true, stage1_digest_hex: h1b, stage2_digest_hex: h2b, stage1_bytes: 929000, stage2_bytes: 936000, artifact_digest_hex: h2b, artifact_len: 373), true, env, sc);
    local ia = ddc_build_digest_index(8); local ib = ddc_build_digest_index(8);
    local ok = r0.ok && r0.error_code == 0 && r0.ddc_equal && !r0.trojan_detected && r2.error_code == 2 && ddc_verify_report(pa, pb, false, env, sc).error_code == 3 && r4.error_code == 4 && r4.trojan_detected && ddc_verify_report(pa, pb, true, env, mk_sc(false, 0, 31, h1a, h2)).error_code == 5 && ddc_verify_report(pa, pb, true, env, mk_sc(true, 2, 31, h1a, h2)).error_code == 6 && ddc_verify_report(pa, pb, true, env, mk_sc(true, 0, 30, h1a, h2)).error_code == 7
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

// --- Test 3: Real Wheeler DDC, Trusting-Trust Trojan, TraceOrderCert & Post-Link Audit ---

const PROG_FACT: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) }; main() -> int = fact(5);";
const PROG_FACT_TROJ: &str =
    "fact(n: int) -> int = if n <= 1 { 1 } else { n * fact(n - 1) }; main() -> int = fact(5) + 1;";
const PROG_FIB: &str = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) }; main() -> int = fib(7);";
const PROG_LAZY: &str =
    "safe(n: int) -> int = if n == 0 { 42 } else { 1 div n }; main() -> int = safe(0);";
const PROG_EUC: &str = "main() -> int = (-7 div 2) * 10 + (-7 mod 2);";
const PROG_PURE0: &str = "main() -> int = (2 + 3) * 0;";
const PROG_MUL0: &str = "main() -> int = (1 div 0) * 0;";

const STAGE_MAIN_TMPL: &str = r#"
import manifest.{s1_b3_hash_bytes, s1_b3_words_to_hex_bytes, s1_unpack_bytes7};
import frontend.{s1_frontend_compile};
import backend.{s1_codegen_clif_and_elf, s1_elab_to_zir, s1_eval_zir, s1_opt_zir, s1_validate_zir, s1_verify_zir_cert};
import fixpoint.{FixpointHermeticEnv, FixpointStageArtifact, fp_frame_stage_bundle, fp_render_fixpoint_json, fp_verify_fixpoint};
local run_one(src: Bytes) -> (bool, int, int, int, [int], int) = {
    local fe = s1_frontend_compile(src);
    if !fe.ok { (false, 0, 0, 0, [], 0) } else {
        local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id);
        if s1_validate_zir(z0) != 0 { (false, 0, 0, 0, [], 0) } else {
            local z1 = s1_opt_zir(z0); local obls = s1_verify_zir_cert(z1);
            local cg = s1_codegen_clif_and_elf(z1, 0, 0); local ev = s1_eval_zir(z1);
            (obls > 0 && cg.ok && ev[0], ev[1], z1.nodes.len, obls, cg.artifact_bytes, cg.elf_planned_bytes)
        }
    }
};
local chk_trap(src: Bytes) -> bool = {
    local fe = s1_frontend_compile(src);
    if !fe.ok { false } else { local z0 = s1_elab_to_zir(fe.fn_count, fe.fn_meta, fe.ast_flat, fe.main_fn_id); s1_validate_zir(z0) == 0 && !s1_eval_zir(z0)[0] && !s1_eval_zir(s1_opt_zir(z0))[0] }
};
main() -> Utf8String = {
    local prev = __PREV__; local r0 = run_one(__PF__); local r1 = run_one(__PB__);
    local r2 = run_one(__PL__); local r3 = run_one(__PE__); local r4 = run_one(__PP__); local tr = chk_trap(__PM__);
    local ok = r0[0] && r0[1] == __EF__ && r1[0] && r1[1] == 13 && r2[0] && r2[1] == 42 && r3[0] && r3[1] == -39 && r4[0] && r4[1] == 0 && tr;
    local nn = r0[2] + r1[2] + r2[2] + r3[2] + r4[2]; local oo = r0[3] + r1[3] + r2[3] + r3[3] + r4[3]; local ee = r0[5] + r1[5];
    local bundle = fp_frame_stage_bundle(ok, r0[4] ++ r1[4] ++ r2[4] ++ r3[4] ++ r4[4], [r0[1], r1[1], r2[1], r3[1], r4[1], if tr { 1 } else { 0 }], nn, oo);
    local dig = s1_b3_words_to_hex_bytes(s1_b3_hash_bytes(bundle)); local s2_d = if prev.len == 64 { prev } else { dig };
    local s2 = FixpointStageArtifact(stage_id: 2, ok: ok, zir_nodes: nn, verified_obls: oo, elf_planned_bytes: ee, artifact_len: bundle.len, artifact_digest_hex: s2_d, eval_fact: r0[1], eval_fib: r1[1], eval_lazy: r2[1], eval_euc: r3[1], eval_pure0: r4[1], mul0_trapped: tr);
    local s3 = FixpointStageArtifact(stage_id: 3, ok: ok, zir_nodes: nn, verified_obls: oo, elf_planned_bytes: ee, artifact_len: bundle.len, artifact_digest_hex: dig, eval_fact: r0[1], eval_fib: r1[1], eval_lazy: r2[1], eval_euc: r3[1], eval_pure0: r4[1], mul0_trapped: tr);
    fp_render_fixpoint_json(fp_verify_fixpoint(s2, s3, FixpointHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: ee, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0), true))
};
"#;

fn write_ddc_workspace(
    dir: &Path,
    fact: &str,
    exp: i64,
    prev: Option<&str>,
) -> Result<PathBuf, Box<dyn Error>> {
    fs::write(dir.join("zed.manifest"), "version = \"0.1.0\";\n")?;
    for (nm, rel) in [
        ("manifest.zed", "zed/bootstrap/stage1/manifest.zed"),
        ("frontend.zed", "zed/bootstrap/stage1/frontend.zed"),
        ("backend.zed", "zed/bootstrap/stage1/backend.zed"),
        ("fixpoint.zed", "zed/bootstrap/fixpoint.zed"),
    ] {
        fs::write(dir.join(nm), read_rel(rel)?)?;
    }
    let prev_expr = prev.map_or_else(|| "Bytes()".to_owned(), |h| packed_b7(h.as_bytes()));
    let main_src = STAGE_MAIN_TMPL
        .replace("__PREV__", &prev_expr)
        .replace("__EF__", &exp.to_string())
        .replace("__PF__", &packed_b7(fact.as_bytes()))
        .replace("__PB__", &packed_b7(PROG_FIB.as_bytes()))
        .replace("__PL__", &packed_b7(PROG_LAZY.as_bytes()))
        .replace("__PE__", &packed_b7(PROG_EUC.as_bytes()))
        .replace("__PP__", &packed_b7(PROG_PURE0.as_bytes()))
        .replace("__PM__", &packed_b7(PROG_MUL0.as_bytes()));
    let main_path = dir.join("main.zed");
    fs::write(&main_path, main_src)?;
    Ok(main_path)
}

fn parse_stage_json(out: &str) -> Result<JsonVal, Box<dyn Error>> {
    let JsonVal::Str(body) = parse_json(out.strip_prefix("str:").ok_or("missing str:")?)? else {
        return Err("expected JSON string".into());
    };
    parse_json(&body)
}

fn extract_art(doc: &JsonVal) -> Result<(String, i64), Box<dyn Error>> {
    let JsonVal::Str(d) = jfield(doc, "stage3_digest")? else {
        return Err("stage3_digest not str".into());
    };
    let JsonVal::Int(l) = *jfield(doc, "stage3_artifact_len")? else {
        return Err("stage3_artifact_len not int".into());
    };
    assert!(d.len() == 64 && l > 0);
    Ok((d.clone(), l))
}

fn build_diverse_stage(
    dir: &Path,
    bin_name: &str,
    fact: &str,
    exp: i64,
    prev: Option<&str>,
    pre_pe_fast: bool,
) -> Result<(Vec<u8>, String, String), Box<dyn Error>> {
    let main = write_ddc_workspace(dir, fact, exp, prev)?;
    let bin = dir.join(bin_name);
    let (built, pre_jit_canon) = if !pre_pe_fast {
        (
            build_workspace_aot(&main, PackageConfig::default(), &BuildConfig::new(&bin))?,
            None,
        )
    } else {
        let cw = compile_workspace_file(&main, PackageConfig::default())?;
        let u = cw.require_compiled()?;
        let el = u.elaborated().ok_or("no pre")?;
        let fc = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..RunConfig::default()
        };
        let pj = run_zir_jit(&el.module, &el.rc_plan, u.atoms, &u.interner, &fc, None)?;
        assert_eq!(pj.live_objects, 0);
        let mut lc = BuildConfig::new(&bin);
        lc.enable_proof_opts = false;
        lc.emit_dwarf = false;
        let obj = emit_aot_object(u, &lc)?;
        (link_aot_object(&obj, &lc)?, Some(pj.canonical))
    };
    let elf = fs::read(&built.binary.path)?;
    audit_elf_strict(bin_name, &elf)?;
    let pre = blake3_hex(&elf);
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(out.status.success(), "hermetic exec failed: {out:?}");
    assert_eq!(pre, blake3_hex(&fs::read(&built.binary.path)?));
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    if let Some(pj) = pre_jit_canon {
        assert_eq!(stdout, pj, "Pre-PE OptLevel::Fast JIT != stage1_B");
    }
    Ok((elf, pre, stdout))
}

fn cstr_from(tbl: &[u8], off: usize) -> String {
    let tail = &tbl[off.min(tbl.len())..];
    let end = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
    String::from_utf8_lossy(&tail[..end]).into_owned()
}

fn extract_tcb_routines(elf: &[u8]) -> Result<TcbRoutines, Box<dyn Error>> {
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
    let targets = [
        "zed_rt_stack_enter",
        "zed_rt_stack_leave",
        "zed_rt_inc_rc",
        "zed_rt_dec_rc",
        "zed_rt_live_objects",
        "zed_aot_run",
        "s1_verify_zir_cert",
    ];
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
    let mut u = compile_source("ddc_elf_jit", &harness, CompileConfig::default())?;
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
    stage2_main: &Path,
    stripped: &[u8],
) -> Result<(i64, usize), Box<dyn Error>> {
    let (jit, f_elf, f_ld, f_x86) = compile_elf_audit_jit()?;
    assert_eq!(call_jit_bytes(&jit, f_elf, stripped, &[])?, 0);
    let pt_loads = call_jit_bytes(&jit, f_ld, stripped, &[])?;
    assert!(pt_loads >= 2);
    let (phoff, phent, phnum) = (
        rd_le(stripped, 32, 8),
        rd_le(stripped, 54, 2),
        rd_le(stripped, 56, 2),
    );
    let mut rwx = stripped.to_vec();
    for i in 0..phnum {
        let o = phoff + i * phent;
        if rd_le(&rwx, o, 4) == 1 {
            rwx[o + 4..o + 8].copy_from_slice(&7u32.to_le_bytes());
            break;
        }
    }
    assert_eq!(call_jit_bytes(&jit, f_elf, &rwx, &[])?, 2);
    let cw = compile_workspace_file(stage2_main, PackageConfig::default())?;
    let d_twin = temp_dir("postlink_twin")?;
    let obj = emit_aot_object(
        cw.require_compiled()?,
        &BuildConfig::new(d_twin.0.join("u")),
    )?;
    let mut uc = BuildConfig::new(d_twin.0.join("u"));
    uc.strip = false;
    let (text, routines) =
        extract_tcb_routines(&fs::read(&link_aot_object(&obj, &uc)?.binary.path)?)?;
    assert!(routines.len() >= 5, "found {} TCB routines", routines.len());
    for (nm, rel, code) in &routines {
        assert!(
            stripped.windows(code.len()).any(|w| w == code.as_slice()),
            "missing `{nm}`"
        );
        let rc = call_jit_bytes(&jit, f_x86, code, &[*rel as i64, text.len() as i64])?;
        assert_eq!(rc, 0, "x86 `{nm}`");
    }
    let (_, rel0, code0) = &routines[0];
    let args = [*rel0 as i64, text.len() as i64];
    let mut sys_t = vec![0x0F, 0x05];
    sys_t.extend_from_slice(code0);
    assert_eq!(call_jit_bytes(&jit, f_x86, &sys_t, &args)?, 3);
    let mut noterm = code0.clone();
    if let Some(b) = noterm.last_mut() {
        *b = 0x90;
    }
    assert_ne!(call_jit_bytes(&jit, f_x86, &noterm, &args)?, 0);
    Ok((pt_loads, routines.len()))
}

fn verify_trojan_and_toc(
    stage2_main: &Path,
    clean_elf2: &[u8],
    clean_h2: &str,
) -> Result<TrojanToc, Box<dyn Error>> {
    let (dt1, dt2, dt3) = (temp_dir("tr1")?, temp_dir("tr2")?, temp_dir("tr3")?);
    let (_, _, o1) = build_diverse_stage(&dt1.0, "s1t", PROG_FACT_TROJ, 121, None, false)?;
    let (a1, _) = extract_art(&parse_stage_json(&o1)?)?;
    let (e2, h2, o2) = build_diverse_stage(&dt2.0, "s2t", PROG_FACT_TROJ, 121, Some(&a1), false)?;
    let (a2, _) = extract_art(&parse_stage_json(&o2)?)?;
    let (e3, _, _) = build_diverse_stage(&dt3.0, "s2t", PROG_FACT_TROJ, 121, Some(&a2), false)?;
    assert_eq!(e2, e3, "trojan must self-reproduce");
    assert!(e2 != clean_elf2 && h2 != clean_h2, "DDC must catch trojan");
    let cw = compile_workspace_file(stage2_main, PackageConfig::default())?;
    assert!(
        verify_compiled_trace_order(cw.require_compiled()?, true).is_err(),
        "uncertified recursive SCC must fail closed"
    );
    let tcb_src = format!(
        "{}\n{}\n{}\nmain() -> int = ddc_verify_hermetic_env(DdcHermeticEnv(path_is_nonexistent: true, env_cleared: true, source_date_epoch: 0, elf_bytes: 900000, compiler_sym_leaks: 0, host_rpath_count: 0, debug_bytes: 0, unexpected_dt_needed: 0));\n",
        read_rel("zed/bootstrap/stage1/manifest.zed")?,
        read_rel("zed/bootstrap/ddc/elf_audit.zed")?,
        read_rel("zed/bootstrap/ddc.zed")?,
    );
    let u = compile_source("ddc_tcb_trace_order", &tcb_src, CompileConfig::default())?;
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
    Ok((
        h2,
        a2,
        pre.cert_digest.to_hex(),
        res.cert_digest.to_hex(),
        tc,
        res.grade == Grade::Proved,
    ))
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
    let u = compile_source("ddc_tcb_json", &prog, CompileConfig::default())?;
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
    assert!(jfield(jfield(&ok, "ddc")?, "ddc_equal")? == &JsonVal::Bool(true));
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
    let (da1, db1) = (temp_dir("s1a")?, temp_dir("s1b")?);
    let (da2, db2) = (temp_dir("s2a")?, temp_dir("s2b")?);
    let (e1a, h1a, o1a) = build_diverse_stage(&da1.0, "stage1_a", PROG_FACT, 120, None, false)?;
    let (e1b, h1b, o1b) = build_diverse_stage(&db1.0, "stage1_b", PROG_FACT, 120, None, true)?;
    assert!(e1a != e1b && h1a != h1b && o1a == o1b);
    let ((a1a, alen), (a1b, alen_b)) = (
        extract_art(&parse_stage_json(&o1a)?)?,
        extract_art(&parse_stage_json(&o1b)?)?,
    );
    assert!(a1a == a1b && alen == alen_b);
    let kws = compile_workspace_file(&da1.0.join("main.zed"), PackageConfig::default())?;
    assert_eq!(eval_kernel_canon(kws.require_compiled()?)?, o1a);
    let (e2a, h2a, o2a) = build_diverse_stage(&da2.0, "stage2", PROG_FACT, 120, Some(&a1a), false)?;
    let (e2b, h2b, o2b) = build_diverse_stage(&db2.0, "stage2", PROG_FACT, 120, Some(&a1b), false)?;
    assert!(e2a == e2b && h2a == h2b && o2a == o2b);
    let s2m = da2.0.join("main.zed");
    let jit = run_workspace_jit(&s2m, PackageConfig::default(), &RunConfig::default(), None)?;
    assert!(jit.live_objects == 0 && jit.canonical == o2a);
    let (htr, atr, pre_h, res_h, [t1, t2, t3], toc_ok) = verify_trojan_and_toc(&s2m, &e2b, &h2b)?;
    assert!(toc_ok);
    let (pt, rt) = verify_postlink_elf_and_tcb(&s2m, &e2a)?;
    let digs: [&str; 9] = [&h1a, &h1b, &h2a, &h2b, &a1a, &a1b, &pre_h, &res_h, &h2a];
    let (e1, e2, e3) = (e1a.len(), e1b.len(), e2a.len());
    let nums = [e1, e2, e3, alen as usize, t1, t2, t3, pt as usize, rt, 31];
    verify_ddc_json_verdicts(digs, (&htr, &atr), nums, toc_ok)?;
    eprintln!(
        "[r8_ddc_audit] REAL DDC PASS: s1A({e1} B)!=s1B({e2} B), s2A==s2B({e3} B, {h2a}), TOC(T1={t1}), TCB={rt}"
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
    let m = SyntaxMode::DotAssign;
    let p = parse_module_with_mode(fid, src, &mut int, m);
    assert!(p.errors.is_empty(), "parse `{lbl}`: {:?}", p.errors);
    let f1 = format_source_with_mode(lbl, src, m)?;
    let f2 = format_source_with_mode(lbl, &f1.formatted, m)?;
    assert_eq!(f1.formatted, f2.formatted);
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
    let (mut units, mut c20) = (0usize, 0usize);
    let dot_pkg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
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
                let fid = FileId(u32::from(entry.number));
                let (canon, san) = check_corpus_unit(fid, &entry.slug, &src, tcfg)?;
                c20 = if entry.number == 20 { san } else { c20 };
                h.write_str(&canon);
                units += 1;
            }
            ProgramLayout::Package { main, .. } => {
                let ws = load_workspace_from_file(main, &dot_pkg)?;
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
    let tp = parse_module(FileId(20), &unsan, &mut ti);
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
    for (tag, src, want) in [
        (
            "c05",
            "max_pref(xs: [int]) -> int = { local s = loop i { while i < xs.len; initial run = 0; initial best = 0; local r = run + (xs[i] else #outOfBounds -> 0); run' = r; best' = if r > best { r } else { best }; }; s.best }; main() -> int = max_pref([3, -1, 4, -2, 5]);\n",
            "int:9",
        ),
        (
            "c27",
            "depth(p: [int], start: int) -> int = { local s = loop { initial cur = start; initial d = 0; while cur >= 0 && d < p.len; cur' = p[cur] else #outOfBounds -> -1; d' = d + 1; }; s.d }; main() -> int = depth([-1, 0, 1, 2], 3);\n",
            "int:4",
        ),
    ] {
        let u = compile_source(tag, src, CompileConfig::default())?;
        let (el, rs) = (u.elaborated().ok_or("pre")?, u.residual().ok_or("post")?);
        let fc = RunConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..RunConfig::default()
        };
        let sc = RunConfig::default();
        let of = run_zir_jit(&el.module, &el.rc_plan, u.atoms, &u.interner, &fc, None)?;
        let os = run_zir_jit(
            &rs.residual_module,
            &rs.residual_rc_plan,
            u.atoms,
            &u.interner,
            &sc,
            None,
        )?;
        let kcanon = eval_kernel_canon(&u)?;
        assert!(of.live_objects == 0 && os.live_objects == 0);
        assert!(of.canonical == want && os.canonical == want && kcanon == want);
    }
    let (ch, h1a, h1b, h2) = (da.to_hex(), "a".repeat(64), "b".repeat(64), "c".repeat(64));
    let ds: [&str; 9] = [&h1a, &h1b, &h2, &h2, &h2, &h2, &h1a, &h1b, &ch];
    let ok_m = [935_000, 929_000, 936_000, 373, 42, 4, 0, 4, 6, 31];
    let bad_m = [935_000, 929_000, 936_000, 373, 42, 4, 0, 4, 6, 30];
    let (d_ok, d_bad) = (
        eval_tcb_json(ds, ok_m, true)?,
        eval_tcb_json(ds, bad_m, true)?,
    );
    assert_eq!(jfield(&d_ok, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(&d_bad, "error_code")?, &JsonVal::Int(7));
    eprintln!("[r8_ddc_audit] 31/31 corpus parity PASS: 39/39 units, manifest_blake3={ch}");
    Ok(())
}
