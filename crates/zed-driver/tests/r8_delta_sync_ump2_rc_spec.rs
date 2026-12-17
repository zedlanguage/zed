//! UMP-2 Selfhost Lockstep Mirror Differential Parity, 4-Way `< 1 MB` Stripped AOT ELF &
//! Core-0 Hardware-PMU `1x -> 8x` Scaling Suite (`10-unified-memory-plan.md` §4.2).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_allocating,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig,
    build_aot, compile_source_with_mode, link_workspace_to_source, load_workspace_from_file,
    run_jit, verify_differential_with_mode,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::rc_specialize::{RcSpecConfig, specialize_rc_ownership};
use zed_span::Span;
use zed_verify::{
    Grade, RcSpecCertError, RcSpecCloneEntry, compute_rc_spec_cert_digest, verify_rc_spec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, StaticCard,
    ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SELFHOST_TEST_REL: &str = "zed/selfhost/opt/rc_specialize/rc_specialize_test.zed";
const SELFHOST_4WAY_REL: &str = "zed/selfhost/opt/rc_specialize/smoke_4way.zed";
const O1_MAX_RATIO: f64 = 1.5;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .unwrap_or_else(|_| PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../.."))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r8_ump2_selfhost_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn i64_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

/// Builds the canonical mixed `Unique`+`Dynamic` module matching
/// `zed/selfhost/opt/rc_specialize/rc_specialize_test.zed::build_mixed_caller_module` field-for-field.
fn build_canonical_mixed_module() -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let f_push = it.intern("push_helper");
    let f_main = it.intern("main");
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();

    let (h_fid, r_h, hps) = mb.begin_function(
        f_push,
        &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
        false,
        sp,
    )?;
    let (_, h_out) = mb.emit_prim(r_h, PrimOp::ArrayPush, &[hps[0], hps[1]], arr_fact(), sp)?;
    mb.set_region_results(r_h, &[h_out])?;

    let (m_fid, r_m, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let (_, c2) = mb.emit_const(r_m, ConstVal::Int(Int::from(2)), i64_fact(), sp)?;
    let (_, fresh) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
    let (_, r_u) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(h_fid),
        &[fresh, c1],
        &[arr_fact()],
        sp,
    )?;
    let (_, r_d) = mb.emit_apply(
        r_m,
        ApplyTarget::Direct(h_fid),
        &[mps[0], c2],
        &[arr_fact()],
        sp,
    )?;
    let (_, l1) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r_u[0]], i64_fact(), sp)?;
    let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[r_d[0]], i64_fact(), sp)?;
    let (_, sum) = mb.emit_prim(r_m, PrimOp::Add, &[l1, l2], i64_fact(), sp)?;
    mb.set_region_results(r_m, &[sum])?;
    Ok((mb.finish(), it))
}

/// Builds a scaling module with `n` independent mixed `Unique`+`Dynamic` helper callees (`O(n)` size).
fn build_scaling_mixed_module(n: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let mut helpers = Vec::with_capacity(n);
    for i in 0..n {
        let nm = it.intern(&format!("helper_{i}"));
        let (fid, rid, ps) = mb.begin_function(
            nm,
            &[ParamSpec::new(arr_fact()), ParamSpec::new(i64_fact())],
            false,
            sp,
        )?;
        let (_, out) = mb.emit_prim(rid, PrimOp::ArrayPush, &[ps[0], ps[1]], arr_fact(), sp)?;
        mb.set_region_results(rid, &[out])?;
        helpers.push(fid);
    }
    let f_main = it.intern("main");
    let (m_fid, r_m, mps) = mb.begin_function(f_main, &[ParamSpec::new(arr_fact())], true, sp)?;
    mb.set_entry(m_fid);
    let (_, c1) = mb.emit_const(r_m, ConstVal::Int(Int::from(1)), i64_fact(), sp)?;
    let mut acc = c1;
    for fid in helpers {
        let (_, fresh) = mb.emit_prim(r_m, PrimOp::ArrayMake, &[c1], arr_fact(), sp)?;
        let (_, ru) = mb.emit_apply(
            r_m,
            ApplyTarget::Direct(fid),
            &[fresh, c1],
            &[arr_fact()],
            sp,
        )?;
        let (_, rd) = mb.emit_apply(
            r_m,
            ApplyTarget::Direct(fid),
            &[mps[0], c1],
            &[arr_fact()],
            sp,
        )?;
        let (_, l1) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[ru[0]], i64_fact(), sp)?;
        let (_, l2) = mb.emit_prim(r_m, PrimOp::ArrayLen, &[rd[0]], i64_fact(), sp)?;
        let (_, s0) = mb.emit_prim(r_m, PrimOp::Add, &[acc, l1], i64_fact(), sp)?;
        let (_, s1) = mb.emit_prim(r_m, PrimOp::Add, &[s0, l2], i64_fact(), sp)?;
        acc = s1;
    }
    mb.set_region_results(r_m, &[acc])?;
    Ok((mb.finish(), it))
}

fn link_selfhost_entry(rel: &str, extra_main: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root();
    let ws = load_workspace_from_file(&root.join(rel), &PackageConfig::default())?;
    let linked = link_workspace_to_source(&ws);
    Ok(format!("{linked}\n{extra_main}\n"))
}

fn assert_scaling_report(rep: &ScalingReport, expect_bytes: BytesExpectation, max_work: f64) {
    eprintln!(
        "[r8_ump2_pmu] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(expect_bytes).is_ok(),
        "{}: bytes expectation {expect_bytes:?} failed: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    if matches!(expect_bytes, BytesExpectation::MustAllocate)
        && let Some(br) = rep.bytes_ratio
    {
        assert!(
            br <= PREFERRED_RATIO,
            "{}: bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn test_01_rust_vs_zed_rc_spec_cert_blake3_digest_parity() -> TestRes {
    let (m, it) = build_canonical_mixed_module()?;
    let rust_res = specialize_rc_ownership(&m, &it, &RcSpecConfig::default())?;
    assert_eq!(rust_res.stats.functions_specialized, 1);
    assert_eq!(rust_res.cert.clones.len(), 1);
    let rust_audit = verify_rc_spec_cert(&m, &rust_res.module, &it, &rust_res.cert)?;
    assert_eq!(rust_audit.grade, Grade::Proved);

    let rust_hex = format!(
        "str:\"{}:{}:{}\"",
        rust_res.cert.before_digest.to_hex(),
        rust_res.cert.after_digest.to_hex(),
        rust_res.cert.cert_digest.to_hex(),
    );

    let linked = link_selfhost_entry(
        SELFHOST_TEST_REL,
        "main() -> Utf8String = ump2_mixed_digests_hex();",
    )?;
    let unit = compile_source_with_mode(
        "r8_ump2_digest_parity",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let zed_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(
        zed_out.canonical, rust_hex,
        "bit-for-bit Rust vs. pure-Zed RcSpecCert BLAKE3 digest mismatch"
    );
    assert_eq!(zed_out.live_objects, 0, "pure-Zed JIT leaked live objects");
    eprintln!("[r8_ump2_parity] bit-for-bit BLAKE3 parity OK: {rust_hex}");
    Ok(())
}

#[test]
fn test_02_four_way_stripped_aot_elf_under_1mb_and_zero_leaks() -> TestRes {
    let linked = link_selfhost_entry(
        SELFHOST_4WAY_REL,
        "main() -> int = ump2_iso_clone_4way_smoke();",
    )?;
    let rep = verify_differential_with_mode(
        "r8_ump2_selfhost_4way",
        &linked,
        &OracleConfig::default(),
        DotAssign,
    )?;
    let expected = "int:15";
    assert_eq!(rep.kernel_canonical, expected, "kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "pre-PE JIT mismatch");
    assert_eq!(rep.jit_post_pe_canonical, expected, "post-PE JIT mismatch");
    assert_eq!(rep.aot_canonical, expected, "AOT ELF mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let guard = TempDirGuard::new("elf_audit")?;
    let elf_path = guard.0.join("ump2_selfhost_smoke");
    let unit = compile_source_with_mode(
        "r8_ump2_selfhost_elf",
        &linked,
        CompileConfig::default(),
        DotAssign,
    )?;
    let mut build_cfg = BuildConfig::new(elf_path.clone());
    build_cfg.strip = true;
    let _ = build_aot(&unit, &build_cfg)?;
    let elf_bytes = fs::read(&elf_path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(audit.debug_bytes, 0, "stripped ELF retained debug sections");
    assert!(
        extract_elf_rpaths(&elf_bytes)?.is_empty(),
        "stripped ELF contained RPATH/RUNPATH"
    );
    let jit_out = run_jit(&unit, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "live_objects() != 0");
    eprintln!(
        "[4way] r8_ump2_selfhost_4way: canonical={} stripped_elf={} bytes debug={} rpaths=0 live_objects=0",
        rep.aot_canonical, audit.total_bytes, audit.debug_bytes
    );
    Ok(())
}

#[test]
fn test_03_core0_pmu_scaling_1x_to_8x_and_negative_controls() -> TestRes {
    let rep_linear = check_scaling_allocating(
        "ump2_specialize_and_verify_linear",
        16,
        3,
        |n| build_scaling_mixed_module(n).ok(),
        |opt| {
            let counts = if let Some((m, it)) = opt
                && let Ok(res) = specialize_rc_ownership(m, it, &RcSpecConfig::default())
                && let Ok(audit) = verify_rc_spec_cert(m, &res.module, it, &res.cert)
            {
                (res.stats.functions_specialized, audit.clones_verified)
            } else {
                (0, 0)
            };
            black_box(counts)
        },
    )?;
    assert_scaling_report(&rep_linear, BytesExpectation::MustAllocate, PREFERRED_RATIO);

    let rep_o1 = check_scaling(
        "ump2_cert_digest_o1_expect_zero",
        16,
        5,
        |_n| {
            (
                Digest::from_bytes([0x11_u8; 32]),
                Digest::from_bytes([0x22_u8; 32]),
                vec![RcSpecCloneEntry {
                    base_func: FuncId(0),
                    spec_func: FuncId(2),
                    param_sig: vec![StaticCard::Unique, StaticCard::Scalar],
                    self_recursive_remapped: false,
                }],
            )
        },
        |(bd, ad, clones)| {
            let mut acc = 0_u64;
            for _ in 0..256 {
                let d = compute_rc_spec_cert_digest(*bd, *ad, clones);
                acc = acc.wrapping_add(u64::from(d.as_bytes()[0]));
            }
            black_box(acc)
        },
    )?;
    assert_scaling_report(&rep_o1, BytesExpectation::ExpectZero, O1_MAX_RATIO);

    // Negative control 1: quadratic O(n^2) workload MUST fail check_scaling (WorkLimitExceeded).
    let quad_res = check_scaling(
        "ump2_neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad_res.is_err(),
        "quadratic negative control did not fail check_scaling: {quad_res:?}"
    );

    // Negative control 2: heap allocation inside ExpectZero MUST fail.
    let rep_alloc = check_scaling_allocating(
        "ump2_neg_ctrl_alloc_in_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "allocation negative control failed to trigger ExpectZero error"
    );

    // Negative control 3: forged cert_digest MUST be rejected fail-closed.
    let (m, it) = build_canonical_mixed_module()?;
    let res = specialize_rc_ownership(&m, &it, &RcSpecConfig::default())?;
    let mut forged = res.cert.clone();
    forged.cert_digest = Digest::from_bytes([0_u8; 32]);
    let err = verify_rc_spec_cert(&m, &res.module, &it, &forged);
    assert!(
        matches!(err, Err(RcSpecCertError::CertMismatch { .. })),
        "forged cert_digest was not rejected with CertMismatch: {err:?}"
    );
    Ok(())
}
