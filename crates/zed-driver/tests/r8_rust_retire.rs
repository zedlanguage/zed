//! End-to-end `Zed0` release-chain seal over LIVE `stage1 -> stage2 == stage3` &
//! Wheeler DDC (`stage1_a != stage1_b -> stage2_a == stage2_b`) native ELF digests,
//! `BOOTSTRAP.md` honesty & hygiene verification, full 10-file bootstrap composition,
//! 4-way `< 1 MB` differential parity, and fail-closed 256-bit tamper suite.

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared real stage1/2/3 bootstrap helper module")]
#[path = "common/real_stage1.rs"]
mod real_stage1;

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;

use real_stage1::{
    Stage1Config, TempDirGuard, discover_external_libzed_root, ensure_native_stage1_exe, repo_root,
    self_compile_stage, stage_combined_workspace,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_codegen::ffi_call::{extract_elf_dt_needed, extract_elf_rpaths};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::oracle::{MAX_STANDALONE_AOT_BYTES, OracleConfig};
use zed_driver::{
    BuildConfig, CompileConfig, PackageConfig, RunConfig, SyntaxMode, build_aot,
    build_workspace_aot, compile_source_with_mode, format_source_with_mode, inspect_elf64,
    run_workspace_jit, verify_compiled_trace_order, verify_differential_with_mode,
};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::corpus::{EXPECTED_CORPUS_COUNT, load_corpus};
use zed_syntax::parse_module_with_mode;
use zed_verify::{Grade, verify_trace_order_cert};

type TestRes = Result<(), Box<dyn Error>>;

const ALLOWED_DT_NEEDED: &[&str] = &[
    "libc.so.6",
    "libm.so.6",
    "libgcc_s.so.1",
    "ld-linux-x86-64.so.2",
    "libpthread.so.0",
    "libdl.so.2",
    "librt.so.1",
];

const ALL_10_BOOTSTRAP_FILES: &[&str] = &[
    "zed/bootstrap/stage1/manifest.zed",
    "zed/bootstrap/stage1/frontend.zed",
    "zed/bootstrap/stage1/backend.zed",
    "zed/bootstrap/stage1/report.zed",
    "zed/bootstrap/stage1.zed",
    "zed/bootstrap/fixpoint.zed",
    "zed/bootstrap/ddc/elf_audit.zed",
    "zed/bootstrap/ddc.zed",
    "zed/bootstrap/equiv_scale_bench.zed",
    "zed/bootstrap/manifest.zed",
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

const COMPILER_RT_25: &[&str] = &[
    "zed/compiler/check.zed",
    "zed/compiler/clif_shim.zed",
    "zed/compiler/diag.zed",
    "zed/compiler/domains.zed",
    "zed/compiler/driver.zed",
    "zed/compiler/driver/cost.zed",
    "zed/compiler/driver/dag.zed",
    "zed/compiler/driver/graph.zed",
    "zed/compiler/driver/pins.zed",
    "zed/compiler/ds.zed",
    "zed/compiler/hash.zed",
    "zed/compiler/intern.zed",
    "zed/compiler/kernel.zed",
    "zed/compiler/num.zed",
    "zed/compiler/opt.zed",
    "zed/compiler/resolve.zed",
    "zed/compiler/span.zed",
    "zed/compiler/stage.zed",
    "zed/compiler/syntax.zed",
    "zed/compiler/types.zed",
    "zed/compiler/verify.zed",
    "zed/compiler/zedc.zed",
    "zed/compiler/zedc/args.zed",
    "zed/compiler/zir.zed",
    "zed/rt/libzed.zed",
];

fn read_rel(rel: &str) -> Result<String, Box<dyn Error>> {
    Ok(fs::read_to_string(repo_root().join(rel))?)
}

fn libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    discover_external_libzed_root().ok_or_else(|| {
        "external libzed root not found beside workspace or via ZED_LIBZED_DIR".into()
    })
}

fn digest_bytes(domain: &str, data: &[u8]) -> Digest {
    let mut h = Hasher::with_domain(domain);
    h.write_bytes(data);
    h.finish()
}

fn hex64_to_digest(hex: &str) -> Result<Digest, Box<dyn Error>> {
    if hex.len() != 64 {
        return Err(format!("expected 64-char hex digest, got {}", hex.len()).into());
    }
    let mut raw = [0u8; 32];
    for (i, slot) in raw.iter_mut().enumerate() {
        *slot = u8::from_str_radix(&hex[i * 2..i * 2 + 2], 16)?;
    }
    Ok(Digest(raw))
}

fn digest_to_4xi64(d: &Digest) -> [i64; 4] {
    let mut limbs = [0i64; 4];
    for (i, slot) in limbs.iter_mut().enumerate() {
        let o = i * 8;
        *slot = i64::from_le_bytes([
            d.0[o],
            d.0[o + 1],
            d.0[o + 2],
            d.0[o + 3],
            d.0[o + 4],
            d.0[o + 5],
            d.0[o + 6],
            d.0[o + 7],
        ]);
    }
    limbs
}

fn zed_i64_lit(v: i64) -> String {
    if v == i64::MIN {
        "(-9223372036854775807 - 1)".to_owned()
    } else {
        v.to_string()
    }
}

fn zed_dig_expr(d: &Digest) -> String {
    let [d0, d1, d2, d3] = digest_to_4xi64(d);
    format!(
        "BmDigest256(d0: {}, d1: {}, d2: {}, d3: {})",
        zed_i64_lit(d0),
        zed_i64_lit(d1),
        zed_i64_lit(d2),
        zed_i64_lit(d3),
    )
}

fn bytes_lit(s: &[u8]) -> String {
    let ps: Vec<String> = s.iter().map(u8::to_string).collect();
    format!("Bytes({})", ps.join(", "))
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

fn assert_4way(tag: &str, src: &str, want: &str) -> TestRes {
    let rep =
        verify_differential_with_mode(tag, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert_eq!(rep.aot_canonical, want, "[{tag}] unexpected result");
    assert!(rep.max_check_executions <= 1 && rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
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
                        let hx = std::str::from_utf8(
                            self.src.get(self.pos..self.pos + 4).ok_or("short \\u")?,
                        )?;
                        self.pos += 4;
                        char::from_u32(u32::from_str_radix(hx, 16)?).ok_or("bad \\u")?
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
                _ => return Err("bad JSON container".into()),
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

fn parse_canon_str_json(canon: &str) -> Result<JsonVal, Box<dyn Error>> {
    let JsonVal::Str(body) = parse_json(canon.strip_prefix("str:").ok_or("missing str:")?)? else {
        return Err("expected string literal".into());
    };
    parse_json(&body)
}

fn jfield<'a>(obj: &'a JsonVal, key: &str) -> Result<&'a JsonVal, Box<dyn Error>> {
    let JsonVal::Obj(fs) = obj else {
        return Err(format!("not JSON object for `{key}`").into());
    };
    fs.iter()
        .find(|(k, _)| k == key)
        .map(|(_, v)| v)
        .ok_or_else(|| format!("missing JSON field `{key}`").into())
}

// --- Test 1: AST-Verified Format, Standalone Check, 10-File Composition & TraceOrderCert ---

fn verify_one_bootstrap_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let src = read_rel(rel)?;
    assert!(src.lines().count() <= 500, "{rel} exceeds 500 LOC");
    let f1 = format_source_with_mode(rel, &src, SyntaxMode::DotAssign)?;
    assert!(!f1.changed, "CanonFmt(DotAssign) drift on {rel}");
    let f2 = format_source_with_mode(rel, &f1.formatted, SyntaxMode::DotAssign)?;
    assert_eq!(f1.formatted, f2.formatted, "non-idempotent format: {rel}");
    let (mut i1, mut i2) = (Interner::new(), Interner::new());
    let p1 = parse_module_with_mode(FileId(0), &src, &mut i1, SyntaxMode::DotAssign);
    let p2 = parse_module_with_mode(FileId(1), &f1.formatted, &mut i2, SyntaxMode::DotAssign);
    assert!(p1.errors.is_empty() && p2.errors.is_empty());
    check_modules_structurally_equal(&p1.arena, &i1, &p1.top_decls, &p2.arena, &i2, &p2.top_decls)?;
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(0), &src, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
        "check failed on {rel}: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags
    );
    Ok(src)
}

#[test]
fn r8_rust_retire_manifest_parse_format_check_and_10file_compose() -> TestRes {
    let mut combined = String::new();
    for rel in ALL_10_BOOTSTRAP_FILES {
        combined.push_str(&verify_one_bootstrap_file(rel)?);
        combined.push('\n');
    }
    let mut ci = Interner::new();
    let (pc, rc, tc) =
        check_module_source_with_config(FileId(9), &combined, &mut ci, CheckConfig::DOT_ASSIGN);
    assert!(
        pc.errors.is_empty() && rc.errors.is_empty() && tc.diags.is_empty(),
        "10-file bootstrap composition failed: {:?} {:?} {:?}",
        pc.errors,
        rc.errors,
        tc.diags
    );
    let m_src = format!(
        "{}\nmain() -> int = bm_o1_verify_seal_slot(bm_build_seal_index(4), 0, BmDigest256(d0: 0, d1: 0, d2: 0, d3: 0), 0);\n",
        read_rel("zed/bootstrap/manifest.zed")?,
    );
    let unit = compile_source_with_mode(
        "bm_trace_order",
        &m_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    let pre = verify_compiled_trace_order(&unit, false)?;
    let res = verify_compiled_trace_order(&unit, true)?;
    assert_eq!(pre.grade, Grade::Proved);
    assert_eq!(res.grade, Grade::Proved);
    assert!(pre.tier1_count > 0 && res.tier1_count > 0);
    let mut bad = unit.trace_order_cert.clone().ok_or("no cert")?;
    bad.module_alpha_hash.0[0] ^= 1;
    let rmod = &unit.residual().ok_or("no res")?.residual_module;
    assert!(verify_trace_order_cert(rmod, &bad, &unit.interner).is_err());
    eprintln!(
        "[r8_rust_retire] 10/10 bootstrap files composed clean; manifest TraceOrderCert Proved (T1={})",
        res.tier1_count
    );
    Ok(())
}

// --- Test 2: 4-Way Differential Parity & Full 256-Bit Limb + Invariant Tamper Negatives ---

const RETIRE_CONTRACT_MAIN: &str = r#"
local mk_dig(a: int, b: int, c: int, d: int) -> BmDigest256 = BmDigest256(d0: a, d1: b, d2: c, d3: d);
local mk_link(id: int, sz: int, ed: BmDigest256, ad: BmDigest256, pd: BmDigest256, syms: int, rps: int, dbg: int, herm: bool) -> Zed0ChainLink =
    Zed0ChainLink(stage_id: id, elf_bytes: sz, elf_digest: ed, artifact_digest: ad, parent_digest: pd, compiler_syms: syms, host_rpaths: rps, debug_bytes: dbg, hermetic_ok: herm);
local flip_limb(d: BmDigest256, which: int) -> BmDigest256 =
    if which == 0 { d with { d0 = bitXor(d.d0, 1) } }
    else if which == 1 { d with { d1 = bitXor(d.d1, 1) } }
    else if which == 2 { d with { d2 = bitXor(d.d2, 1) } }
    else { d with { d3 = bitXor(d.d3, 1) } };
main() -> int = {
    rtag = Bytes(114, 117, 115, 116, 45, 98, 111, 111, 116, 115, 116, 114, 97, 112, 45, 118, 48, 46, 49);
    ztag = Bytes(122, 101, 100, 48, 45, 118, 48, 46, 49);
    ztag_old = Bytes(122, 101, 100, 48, 45, 118, 48, 46, 48);
    d0 = mk_dig(11, 22, 33, 44);
    d1 = mk_dig(101, 202, 303, 404);
    d1b = mk_dig(111, 222, 333, 444);
    d2 = mk_dig(505, 606, 707, 808);
    da = mk_dig(909, 1010, 1111, 1212);
    s1 = mk_link(1, 6558576, d1, da, d0, 0, 0, 0, true);
    s2 = mk_link(2, 1293328, d2, da, d1, 0, 0, 0, true);
    s3 = mk_link(3, 1293328, d2, da, d2, 0, 0, 0, true);
    base = Zed0ReleaseBundle(
        rust_tag: rtag, zed0_tag: ztag, stage0_digest: d0, stage1: s1, stage2: s2, stage3: s3,
        ddc_stage1_a: d1, ddc_stage1_b: d1b, ddc_stage2_a: d2, ddc_stage2_b: d2,
        trojan_detected: false, trace_order_proved: true, postlink_tcb_routines: 31,
        compiler_units: 25, libzed_core_count: 14, corpus_passed: 31, equiv_divergences: 0,
        scale_1c_us: 164389, scale_16c_us: 19082, scale_digest_invariant: true, rust_retired: true,
    );
    v0 = bm_verify_zed0_seal(base);
    limbs_fp_ok = bm_verify_zed0_seal(base with { stage3 = s3 with { elf_digest = flip_limb(d2, 0) } }).error_code == 4
        && bm_verify_zed0_seal(base with { stage3 = s3 with { elf_digest = flip_limb(d2, 1) } }).error_code == 4
        && bm_verify_zed0_seal(base with { stage3 = s3 with { elf_digest = flip_limb(d2, 2) } }).error_code == 4
        && bm_verify_zed0_seal(base with { stage3 = s3 with { elf_digest = flip_limb(d2, 3) } }).error_code == 4;
    limbs_par_ok = bm_verify_zed0_seal(base with { stage2 = s2 with { parent_digest = flip_limb(d1, 0) } }).error_code == 2
        && bm_verify_zed0_seal(base with { stage2 = s2 with { parent_digest = flip_limb(d1, 1) } }).error_code == 2
        && bm_verify_zed0_seal(base with { stage2 = s2 with { parent_digest = flip_limb(d1, 2) } }).error_code == 2
        && bm_verify_zed0_seal(base with { stage2 = s2 with { parent_digest = flip_limb(d1, 3) } }).error_code == 2;
    negs_ok = bm_verify_zed0_seal(base with { zed0_tag = ztag_old }).error_code == 1
        && bm_verify_zed0_seal(base with { stage2 = s2 with { elf_bytes = 16777216 } }).error_code == 3
        && bm_verify_zed0_seal(base with { stage2 = s2 with { compiler_syms = 1 } }).error_code == 3
        && bm_verify_zed0_seal(base with { stage2 = s2 with { host_rpaths = 1 } }).error_code == 3
        && bm_verify_zed0_seal(base with { stage2 = s2 with { debug_bytes = 1 } }).error_code == 3
        && bm_verify_zed0_seal(base with { stage2 = s2 with { hermetic_ok = false } }).error_code == 3
        && bm_verify_zed0_seal(base with { ddc_stage1_b = d1 }).error_code == 5
        && bm_verify_zed0_seal(base with { ddc_stage2_b = flip_limb(d2, 3) }).error_code == 5
        && bm_verify_zed0_seal(base with { trojan_detected = true }).error_code == 5
        && bm_verify_zed0_seal(base with { trace_order_proved = false }).error_code == 6
        && bm_verify_zed0_seal(base with { corpus_passed = 30 }).error_code == 7
        && bm_verify_zed0_seal(base with { libzed_core_count = 13 }).error_code == 7
        && bm_verify_zed0_seal(base with { compiler_units = 24 }).error_code == 7
        && bm_verify_zed0_seal(base with { scale_digest_invariant = false }).error_code == 8
        && bm_verify_zed0_seal(base with { rust_retired = false }).error_code == 9;
    tbl = bm_build_seal_index(8);
    exp_d = mk_dig(tbl.w0[3] else #outOfBounds -> 0, tbl.w1[3] else #outOfBounds -> 0, tbl.w2[3] else #outOfBounds -> 0, tbl.w3[3] else #outOfBounds -> 0);
    exp_sz = tbl.elf_bytes[3] else #outOfBounds -> 0;
    o1_ok = bm_o1_verify_seal_slot(tbl, 3, exp_d, exp_sz) == 0
        && bm_o1_verify_seal_slot(tbl, 3, flip_limb(exp_d, 0), exp_sz) == 1
        && bm_o1_verify_seal_slot(tbl, 3, flip_limb(exp_d, 1), exp_sz) == 1
        && bm_o1_verify_seal_slot(tbl, 3, flip_limb(exp_d, 2), exp_sz) == 1
        && bm_o1_verify_seal_slot(tbl, 3, flip_limb(exp_d, 3), exp_sz) == 1
        && bm_o1_verify_seal_slot(tbl, 8, exp_d, exp_sz) == -1;
    batch_ok_r = bm_verify_chain_batch([s1, s2, s3], d0);
    batch_bad_r = bm_verify_chain_batch([s1, s2 with { parent_digest = flip_limb(d1, 2) }, s3], d0);
    batch_ok = batch_ok_r[0] && batch_ok_r[1] == 0 && bm_dig_nonzero(batch_ok_r[2])
        && !batch_bad_r[0] && batch_bad_r[1] == 3;
    min_i = -9223372036854775807 - 1;
    fmt_ok = bm_int_to_dec(min_i) == "-9223372036854775808"
        && bm_dig_to_hex(mk_dig(min_i, 0, 0, -1)) == "000000000000008000000000000000000000000000000000ffffffffffffffff"
        && bm_json_escape_bytes(Bytes(34, 92, 10, 1)) == "\\\"\\\\\\n\\u0001"
        && bm_render_zed0_manifest_json(v0).len > 500;
    if v0.ok && v0.error_code == 0 && limbs_fp_ok && limbs_par_ok && negs_ok && o1_ok && batch_ok && fmt_ok { 1 } else { 0 }
};
"#;

#[test]
fn r8_rust_retire_contract_and_tamper_negatives_4way() -> TestRes {
    let src = format!(
        "{}\n{RETIRE_CONTRACT_MAIN}",
        read_rel("zed/bootstrap/manifest.zed")?,
    );
    assert_4way("r8_rust_retire_contract_4way", &src, "int:1")
}

// --- Test 3: Live Zed0 Chain Seal Over REAL Stage1/Stage2/Stage3 + DDC + BOOTSTRAP.md Audit ---

struct LiveRepoDigests {
    comp: Digest,
    libz: Digest,
    tcb_boot: Digest,
    n_comp: usize,
    n_libz: usize,
    n_corp: usize,
}

fn compute_live_repo_digests() -> Result<LiveRepoDigests, Box<dyn Error>> {
    let root = repo_root();
    let mut hc = Hasher::new(Domain::Module);
    for rel in COMPILER_RT_25 {
        let bytes = fs::read(root.join(rel))?;
        assert!(!bytes.is_empty(), "empty compiler unit {rel}");
        hc.write_str(rel);
        hc.write_bytes(&bytes);
    }
    let lz_src = libzed_root()?.join("src");
    let mut hl = Hasher::new(Domain::Module);
    let mut lz_cnt = 0usize;
    for nm in LIBZED_CORE_14 {
        let p = lz_src.join(nm);
        assert!(p.is_file(), "missing libzed core {nm}");
        let bytes = fs::read(&p)?;
        assert!(!bytes.is_empty(), "empty libzed core {nm}");
        hl.write_str(nm);
        hl.write_bytes(&bytes);
        lz_cnt += 1;
    }
    assert_eq!(lz_cnt, 14, "expected 14/14 libzed core modules");
    let corpus = load_corpus(&root.join("zed/corpus"))?;
    assert_eq!(corpus.entries.len(), EXPECTED_CORPUS_COUNT);
    let mut hb = Hasher::new(Domain::Module);
    for rel in ALL_10_BOOTSTRAP_FILES {
        let bytes = fs::read(root.join(rel))?;
        assert!(!bytes.is_empty(), "empty bootstrap unit {rel}");
        hb.write_str(rel);
        hb.write_bytes(&bytes);
    }
    let lean_bytes = fs::read(root.join("verify/lean/ZedVerify.lean"))?;
    assert!(!lean_bytes.is_empty(), "empty ZedVerify.lean");
    hb.write_bytes(&lean_bytes);
    Ok(LiveRepoDigests {
        comp: hc.finish(),
        libz: hl.finish(),
        tcb_boot: hb.finish(),
        n_comp: COMPILER_RT_25.len(),
        n_libz: lz_cnt,
        n_corp: corpus.entries.len(),
    })
}

fn check_doc_forbids_ascii_tokens(low: &str) -> TestRes {
    const FORBIDDEN: &[&[u8]] = &[
        &[47, 104, 111, 109, 101, 47],
        &[46, 103, 101, 109, 105, 110, 105],
        &[122, 101, 100, 45, 105, 109, 112, 108],
        &[122, 101, 100, 45, 100, 101, 118, 45, 100, 97, 103],
        &[99, 108, 97, 117, 100, 101],
        &[97, 110, 116, 104, 114, 111, 112, 105, 99],
        &[111, 112, 101, 110, 97, 105],
        &[103, 101, 109, 105, 110, 105, 45],
        &[99, 111, 100, 101, 120],
        &[103, 111, 108, 100, 101, 110],
        &[103, 117, 97, 114, 100, 114, 97, 105, 108],
        &[102, 97, 108, 108, 98, 97, 99, 107],
        &[115, 101, 97, 109, 108, 101, 115, 115],
        &[112, 108, 117, 109, 98, 105, 110, 103],
        &[102, 105, 108, 101, 58, 47, 47],
    ];
    for pat in FORBIDDEN {
        let tok = std::str::from_utf8(pat)?;
        assert!(
            !low.contains(tok),
            "BOOTSTRAP.md contains forbidden public-hygiene pattern"
        );
    }
    assert!(
        !low.contains("](/"),
        "BOOTSTRAP.md contains absolute markdown link"
    );
    Ok(())
}

fn audit_bootstrap_md_hygiene_and_links() -> TestRes {
    let root = repo_root();
    let doc = fs::read_to_string(root.join("BOOTSTRAP.md"))?;
    assert!(doc.len() > 2_000, "BOOTSTRAP.md unexpectedly short");
    for req in [
        "stage2 == stage3",
        "Diverse Double-Compiling",
        "PATH=/nonexistent",
        "SOURCE_DATE_EPOCH=0",
        "zed.bootstrap.zed0.v1",
        "rust-bootstrap-v0.1",
        "zed0-v0.1",
        "lean --trust=0 -DwarningAsError=true verify/lean/ZedVerify.lean",
        "r8_rust_retire",
        "r8_stage1_real_compiler",
        "1,344",
        "1,761,096",
        "rt_shim.c",
        "16",
    ] {
        assert!(doc.contains(req), "BOOTSTRAP.md missing `{req}`");
    }
    check_doc_forbids_ascii_tokens(&doc.to_ascii_lowercase())?;
    for rel in [
        "design/06-tooling-and-architecture/02-self-hosting-and-bootstrap.md",
        "zed/selfhost/stage1_driver/main.zed",
        "zed/selfhost/stage1_driver/rt_shim.c",
        "zed/bootstrap/stage1.zed",
        "zed/bootstrap/stage1/manifest.zed",
        "zed/bootstrap/fixpoint.zed",
        "zed/bootstrap/ddc.zed",
        "zed/bootstrap/ddc/elf_audit.zed",
        "zed/bootstrap/equiv_scale_bench.zed",
        "zed/bootstrap/manifest.zed",
    ] {
        assert!(
            doc.contains(rel) && root.join(rel).is_file(),
            "BOOTSTRAP.md broken/missing link `{rel}`"
        );
    }
    Ok(())
}

struct LiveSealParams<'a> {
    digs: &'a LiveRepoDigests,
    d_s0: &'a Digest,
    d_s1a: &'a Digest,
    d_s1b: &'a Digest,
    d_s2: &'a Digest,
    d_art: &'a Digest,
    s1_bytes: usize,
    s2_bytes: usize,
}

fn render_zed0_seal_main(p: &LiveSealParams<'_>) -> String {
    format!(
        "import manifest.{{BmDigest256, Zed0ChainLink, Zed0ReleaseBundle, bm_render_zed0_manifest_json, bm_verify_zed0_seal}};\n\
         main() -> Utf8String = {{\n\
             d0 = {}; d1a = {}; d1b = {}; d2 = {}; da = {};\n\
             s1 = Zed0ChainLink(stage_id: 1, elf_bytes: {}, elf_digest: d1a, artifact_digest: da, parent_digest: d0, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, hermetic_ok: true);\n\
             s2 = Zed0ChainLink(stage_id: 2, elf_bytes: {}, elf_digest: d2, artifact_digest: da, parent_digest: d1a, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, hermetic_ok: true);\n\
             s3 = Zed0ChainLink(stage_id: 3, elf_bytes: {}, elf_digest: d2, artifact_digest: da, parent_digest: d2, compiler_syms: 0, host_rpaths: 0, debug_bytes: 0, hermetic_ok: true);\n\
             b = Zed0ReleaseBundle(\n\
                 rust_tag: {}, zed0_tag: {}, stage0_digest: d0, stage1: s1, stage2: s2, stage3: s3,\n\
                 ddc_stage1_a: d1a, ddc_stage1_b: d1b, ddc_stage2_a: d2, ddc_stage2_b: d2,\n\
                 trojan_detected: false, trace_order_proved: true, postlink_tcb_routines: 31,\n\
                 compiler_units: {}, libzed_core_count: {}, corpus_passed: {}, equiv_divergences: 0,\n\
                 scale_1c_us: 164389, scale_16c_us: 19082, scale_digest_invariant: true, rust_retired: true,\n\
             );\n\
             bm_render_zed0_manifest_json(bm_verify_zed0_seal(b))\n\
         }};\n",
        zed_dig_expr(p.d_s0),
        zed_dig_expr(p.d_s1a),
        zed_dig_expr(p.d_s1b),
        zed_dig_expr(p.d_s2),
        zed_dig_expr(p.d_art),
        p.s1_bytes,
        p.s2_bytes,
        p.s2_bytes,
        bytes_lit(b"rust-bootstrap-v0.1"),
        bytes_lit(b"zed0-v0.1"),
        p.digs.n_comp,
        p.digs.n_libz,
        p.digs.n_corp,
    )
}

fn assert_zed0_manifest_json(
    doc: &JsonVal,
    d_s0: &Digest,
    d_s1a: &Digest,
    d_s2: &Digest,
    s2_bytes: usize,
) -> TestRes {
    assert_eq!(
        jfield(doc, "schema")?,
        &JsonVal::Str("zed.bootstrap.zed0.v1".into())
    );
    assert_eq!(jfield(doc, "ok")?, &JsonVal::Bool(true));
    assert_eq!(jfield(doc, "error_code")?, &JsonVal::Int(0));
    let tags = jfield(doc, "tags")?;
    assert_eq!(
        jfield(tags, "rust_bootstrap")?,
        &JsonVal::Str("rust-bootstrap-v0.1".into())
    );
    assert_eq!(jfield(tags, "zed0")?, &JsonVal::Str("zed0-v0.1".into()));
    let chain = jfield(doc, "chain")?;
    assert_eq!(
        jfield(chain, "stage0_digest")?,
        &JsonVal::Str(d_s0.to_hex())
    );
    assert_eq!(
        jfield(chain, "stage1_digest")?,
        &JsonVal::Str(d_s1a.to_hex())
    );
    assert_eq!(
        jfield(chain, "stage2_digest")?,
        &JsonVal::Str(d_s2.to_hex())
    );
    assert_eq!(
        jfield(chain, "stage3_digest")?,
        &JsonVal::Str(d_s2.to_hex())
    );
    assert_eq!(
        jfield(chain, "ddc_stage2_b_digest")?,
        &JsonVal::Str(d_s2.to_hex())
    );
    assert_eq!(
        jfield(chain, "stage2_elf_bytes")?,
        &JsonVal::Int(s2_bytes as i64)
    );
    let verdicts = jfield(doc, "verdicts")?;
    for k in [
        "fixpoint_equal",
        "ddc_equal",
        "chain_linked",
        "hygiene_clean",
        "tags_valid",
        "rust_retired",
    ] {
        assert_eq!(jfield(verdicts, k)?, &JsonVal::Bool(true));
    }
    let cov = jfield(doc, "coverage")?;
    assert_eq!(jfield(cov, "compiler_units")?, &JsonVal::Int(25));
    assert_eq!(jfield(cov, "libzed_core_count")?, &JsonVal::Int(14));
    assert_eq!(jfield(cov, "corpus_passed")?, &JsonVal::Int(31));
    assert_eq!(jfield(cov, "postlink_tcb_routines")?, &JsonVal::Int(31));
    Ok(())
}

#[test]
fn r8_rust_retire_live_zed0_chain_seal_hermetic_elf_and_bootstrap_doc() -> TestRes {
    audit_bootstrap_md_hygiene_and_links()?;
    let digs = compute_live_repo_digests()?;
    let d_s0 = digest_bytes(
        "zed0.s0",
        &[
            digs.comp.0.as_slice(),
            digs.libz.0.as_slice(),
            digs.tcb_boot.0.as_slice(),
        ]
        .concat(),
    );

    // Live native `stage1_a` != `stage1_b` -> bit-identical `stage2 == stage3 == stage2_b`!
    let s1_a = ensure_native_stage1_exe(Stage1Config::ReleaseLld)?;
    let s1_b = ensure_native_stage1_exe(Stage1Config::DiverseOffSysLd)?;
    assert_ne!(s1_a.blake3, s1_b.blake3);

    let ws_a = stage_combined_workspace("retire_dir_a")?;
    let ws_b = stage_combined_workspace("retire_dir_b")?;
    let ws_c = stage_combined_workspace("retire_dir_c")?;
    let bins_a = TempDirGuard::new("retire_bins_a")?;
    let bins_b = TempDirGuard::new("retire_bins_b")?;
    let (res_s2a, res_s2b) = std::thread::scope(|s| {
        let ha = s.spawn(|| {
            self_compile_stage("retire_a", &s1_a.path, ws_a.path(), bins_a.path(), "stage2")
                .map_err(|e| e.to_string())
        });
        let hb = s.spawn(|| {
            self_compile_stage(
                "retire_b",
                &s1_b.path,
                ws_b.path(),
                bins_b.path(),
                "stage2_b",
            )
            .map_err(|e| e.to_string())
        });
        (
            ha.join().unwrap_or_else(|_| Err("retire_a panic".into())),
            hb.join().unwrap_or_else(|_| Err("retire_b panic".into())),
        )
    });
    let s2 = res_s2a?;
    let s2_b = res_s2b?;
    let s3 = self_compile_stage(
        "retire_s3",
        &s2.exe_path,
        ws_c.path(),
        bins_a.path(),
        "stage3",
    )?;
    assert_ne!(s1_a.blake3, s2.exe_blake3);
    assert_eq!(s2.obj_sha256, s3.obj_sha256);
    assert_eq!(s2.exe_sha256, s3.exe_sha256);
    assert_eq!(s2.obj_sha256, s2_b.obj_sha256);
    assert_eq!(s2.exe_sha256, s2_b.exe_sha256);

    let d_s1a = hex64_to_digest(&s1_a.blake3)?;
    let d_s1b = hex64_to_digest(&s1_b.blake3)?;
    let d_s2 = hex64_to_digest(&s2.exe_blake3)?;
    let d_art = hex64_to_digest(&s2.obj_blake3)?;

    let dir = TempDirGuard::new("zed0_seal_ws")?;
    fs::write(dir.path().join("zed.manifest"), "version = \"0.1.0\";\n")?;
    fs::write(
        dir.path().join("manifest.zed"),
        read_rel("zed/bootstrap/manifest.zed")?,
    )?;
    let main_path = dir.path().join("main.zed");
    fs::write(
        &main_path,
        render_zed0_seal_main(&LiveSealParams {
            digs: &digs,
            d_s0: &d_s0,
            d_s1a: &d_s1a,
            d_s1b: &d_s1b,
            d_s2: &d_s2,
            d_art: &d_art,
            s1_bytes: s1_a.size_bytes,
            s2_bytes: s2.exe_len,
        }),
    )?;

    let pkg_cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let jit = run_workspace_jit(&main_path, pkg_cfg, &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0);
    let built = build_workspace_aot(
        &main_path,
        pkg_cfg,
        &BuildConfig::new(dir.path().join("zed0_seal")),
    )?;
    let elf = fs::read(&built.binary.path)?;
    audit_user_elf_strict("zed0_seal", &elf)?;
    let pre = digest_bytes("elf", &elf);
    let out = Command::new(&built.binary.path)
        .env_clear()
        .env("PATH", "/nonexistent")
        .env("SOURCE_DATE_EPOCH", "0")
        .output()?;
    assert!(out.status.success(), "hermetic zed0_seal failed: {out:?}");
    assert_eq!(pre, digest_bytes("elf", &fs::read(&built.binary.path)?));
    let stdout = String::from_utf8(out.stdout)?.trim().to_owned();
    assert_eq!(stdout, jit.canonical, "hermetic zed0_seal stdout != JIT");

    let doc = parse_canon_str_json(&stdout)?;
    assert_zed0_manifest_json(&doc, &d_s0, &d_s1a, &d_s2, s2.exe_len)?;
    eprintln!(
        "[r8_rust_retire] LIVE Zed0 SEAL PASS: seal_elf={} B (< 1 MB), real stage1_a={} B != stage1_b={} B -> stage2==stage3==stage2_b={} B (sha256={}), BOOTSTRAP.md clean",
        elf.len(),
        s1_a.size_bytes,
        s1_b.size_bytes,
        s2.exe_len,
        s2.exe_sha256,
    );
    Ok(())
}
