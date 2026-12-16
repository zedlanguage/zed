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
#[path = "../common/real_stage1.rs"]
pub(crate) mod real_stage1;

mod corpus;
mod ddc;
mod postlink;

use std::error::Error;
use std::fs;
use std::path::Path;

use real_stage1::{TempDirGuard, discover_external_libzed_root, repo_root};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig};
use zed_driver::value_codec::{format_word_canonical, kernel_to_word};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, PackageConfig, SyntaxMode, build_aot,
    compile_source_with_mode, format_source_with_mode, inspect_elf64,
    verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_span::FileId;

pub(crate) type TestRes = Result<(), Box<dyn Error>>;
pub(crate) type TcbRoutines = (Vec<u8>, Vec<(String, usize, Vec<u8>)>);
pub(crate) type TocAudit = (String, String, [usize; 3], bool);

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

pub(crate) fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

pub(crate) fn bytes_lit(bytes: &[u8]) -> String {
    format!(
        "Bytes({})",
        bytes
            .iter()
            .map(u8::to_string)
            .collect::<Vec<_>>()
            .join(", ")
    )
}

pub(crate) fn rd_le(b: &[u8], o: usize, n: usize) -> usize {
    b[o..o + n]
        .iter()
        .enumerate()
        .fold(0usize, |a, (i, &v)| a | (usize::from(v) << (8 * i)))
}

pub(crate) fn audit_user_elf_strict(tag: &str, elf: &[u8]) -> TestRes {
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

pub(crate) fn dot_pkg() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

pub(crate) fn compile_dot(tag: &str, src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    Ok(compile_source_with_mode(
        tag,
        src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?)
}

pub(crate) fn fmt_dot(label: &str, src: &str) -> Result<zed_driver::FormatOutput, Box<dyn Error>> {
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
pub(crate) enum JsonVal {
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

pub(crate) fn parse_stage_json(out: &str) -> Result<JsonVal, Box<dyn Error>> {
    let JsonVal::Str(body) = parse_json(out.strip_prefix("str:").ok_or("missing str:")?)? else {
        return Err("expected JSON string".into());
    };
    parse_json(&body)
}

pub(crate) fn jfield<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a JsonVal, Box<dyn Error>> {
    let JsonVal::Obj(fs) = obj else {
        return Err(format!("not object for `{key}`").into());
    };
    fs.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing `{key}`").into())
}

// --- Test 1: Module Parse, Idempotent Format, Check & Full Bootstrap Composition ---

pub(crate) fn eval_kernel_canon(u: &CompiledUnit) -> Result<String, Box<dyn Error>> {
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
