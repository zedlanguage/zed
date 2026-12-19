//! DOCS/TODO §10.2 — Executable Lean 4 Differential Oracle (`ZedVerify.lean`
//! Computable Replayers <-> `zed-verify`):
//! 1. Verifies live `verify/lean/ZedVerify.lean` against `verify/lean/baseline.lock`
//!    (0 bypasses) and asserts verbatim anchors for `verifyCert`,
//!    `verifyBilinearCert`, `verifyTraceOrderCert`, and pinned `#guard` vectors.
//! 2. Cross-checks `zed-verify`'s Rust certificate checkers directly against
//!    1-to-1 executable Rust translations of `ZedVerify.lean`'s computable
//!    replayers across valid certificates and adversarial tampered mutations,
//!    proving 100% agreement (`Accept == Accept`, `Reject == Reject`).
//! 3. Verifies 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//!    JIT == stripped AOT ELF < 1 MB`, `debug_bytes == 0`, `0` compiler symbols,
//!    `0` RPATHs, `live_objects() == 0`) under `ZED_RT_ASSERT_UNIQUE=1`.
//! 4. Verifies Core-0 Hardware-PMU (`ZED_BENCH_REQUIRE_PMU=1`) `1x -> 8x`
//!    linear scaling + zero-alloc replay and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

#[path = "../../xtask/src/lean_gate_lex.rs"]
mod lean_gate_lex;

#[path = "../../xtask/src/lean_gate_sha256.rs"]
mod lean_gate_sha256;

#[expect(dead_code, reason = "integration test includes shared xtask module")]
#[path = "../../xtask/src/lean_gate.rs"]
mod lean_gate;

#[path = "audit_lean_oracle_parity/bilinear_oracle.rs"]
mod bilinear_oracle;
#[path = "audit_lean_oracle_parity/farkas_oracle.rs"]
mod farkas_oracle;
#[path = "audit_lean_oracle_parity/lean_source_anchor.rs"]
mod lean_source_anchor;
#[path = "audit_lean_oracle_parity/trace_order_oracle.rs"]
mod trace_order_oracle;

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot, compile_source,
    verify_unit_differential,
};
use zed_num::Int;
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_verify::{
    BilinearCert, Combine, FactorEntry, FarkasCert, FarkasStep, LinearIneq, LinearProblem,
    TensorEntry, VarDomain, verify_bilinear_cert, verify_farkas,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_lean_oracle_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn assert_pmu_linear(rep: &ScalingReport, bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[lean_oracle_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep.work_ratio <= 10.5,
        "work ratio {:.2}x exceeded 10.5x hard cap for `{}`",
        rep.work_ratio,
        rep.name
    );
    Ok(())
}

fn build_farkas_chain(n: usize) -> (LinearProblem, FarkasCert) {
    let mut premises = Vec::with_capacity(n + 1);
    premises.push(LinearIneq::from_pairs(&[(0, 1)], 1));
    for _ in 1..n {
        premises.push(LinearIneq::from_pairs(&[(0, 1)], 1));
    }
    premises.push(LinearIneq::from_pairs(&[(0, -1)], -2));

    let mut steps = Vec::with_capacity(2 * n + 1);
    steps.push(FarkasStep::Premise(0));
    steps.push(FarkasStep::Premise(n as u32));
    for i in 1..n {
        steps.push(FarkasStep::Premise(i as u32));
    }
    for _ in 0..n {
        steps.push(FarkasStep::Combine(Combine {
            w1: Int::one(),
            r1: 0,
            w2: Int::one(),
            r2: 1,
            divisor: None,
        }));
    }
    (
        LinearProblem {
            domains: vec![VarDomain::Int],
            premises,
            goal: None,
        },
        FarkasCert { steps },
    )
}

fn build_diagonal_bilinear(rank: u32) -> BilinearCert {
    let mut target = Vec::with_capacity(rank as usize);
    let mut u = Vec::with_capacity(rank as usize);
    let mut v = Vec::with_capacity(rank as usize);
    let mut w = Vec::with_capacity(rank as usize);
    for r in 0..rank {
        let sign = if r % 2 == 0 { 1 } else { -1 };
        target.push(TensorEntry::new(r, r, r, sign));
        u.push(FactorEntry::new(r, r, sign));
        v.push(FactorEntry::new(r, r, 1));
        w.push(FactorEntry::new(r, r, 1));
    }
    BilinearCert {
        dim_a: rank,
        dim_b: rank,
        dim_c: rank,
        rank_count: rank,
        scale: Int::one(),
        target,
        u,
        v,
        w,
    }
}

#[test]
fn test_lean_source_anchor_and_baseline_lock() -> TestRes {
    let (theorems, anchors) = lean_source_anchor::verify_live_lean_source_anchor(&repo_root())?;
    eprintln!(
        "[lean_oracle] baseline.lock clean ({theorems} theorems); verified {anchors} anchors"
    );
    Ok(())
}

#[test]
fn test_farkas_lean_oracle_parity_and_tamper_mutations() -> TestRes {
    let cases = farkas_oracle::run_farkas_differential_suite()?;
    assert!(cases >= 156, "expected >= 156 Farkas cases, got {cases}");
    eprintln!("[lean_oracle] Farkas verifyCert <-> verify_farkas: {cases}/{cases} 100% parity");
    Ok(())
}

#[test]
fn test_bilinear_lean_oracle_parity_and_tamper_mutations() -> TestRes {
    let cases = bilinear_oracle::run_bilinear_differential_suite()?;
    assert!(cases >= 86, "expected >= 86 Bilinear cases, got {cases}");
    eprintln!(
        "[lean_oracle] Bilinear verifyBilinearCert <-> verify_bilinear_cert: {cases}/{cases} 100% parity"
    );
    Ok(())
}

#[test]
fn test_trace_order_lean_oracle_parity_and_tamper_mutations() -> TestRes {
    let cases = trace_order_oracle::run_trace_order_differential_suite()?;
    assert!(cases >= 13, "expected >= 13 TraceOrder cases, got {cases}");
    eprintln!("[lean_oracle] TraceOrder verifyTraceOrderCert: {cases}/{cases} 100% parity");
    Ok(())
}

#[test]
fn test_four_way_stripped_aot_elf_parity_and_zero_leak() -> TestRes {
    let src = r#"
farkas_contradiction(c1: int, b1: int, c2: int, b2: int) -> int = {
    sum_c = c1 + c2;
    sum_b = b1 + b2;
    if sum_c == 0 && sum_b < 0 then 1 else 0
};

hyperplane_dot(n0: int, n1: int, d0: int, d1: int) -> int =
    if n0 * d0 + n1 * d1 > 0 then 1 else 0;

main() -> int = {
    f_ok = farkas_contradiction(1, 5, -1, -10);
    f_bad = farkas_contradiction(1, 3, -1, -3);
    h_ok = hyperplane_dot(1, 2, -1, 1);
    h_bad = hyperplane_dot(1, 2, -2, 1);
    f_ok * 20 + (1 - f_bad) * 10 + h_ok * 7 + (1 - h_bad) * 5
};
"#;
    let mut unit = compile_source("lean_oracle_4way.zed", src, CompileConfig::default())?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "unexpected diagnostics: {:?}",
        unit.diagnostics
    );

    let expected = 42_i64;
    let rep = verify_unit_differential("lean_oracle_4way", &mut unit, &OracleConfig::default())?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, format!("int:{expected}"));
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "stripped AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes
    );

    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
    assert_eq!(out.as_ref(&ctx.heap)?.as_word().as_int(), Some(expected));
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "JIT heap leak detected");

    let elf_path = temp_elf_path("4way");
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let elf_bytes = fs::read(&built.binary.path)?;
    let audit = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "stripped ELF has debug bytes");
    assert_eq!(extract_elf_rpaths(&elf_bytes), Ok(Vec::new()));
    let run = Command::new(&built.binary.path).output()?;
    assert!(run.status.success(), "AOT exited with {run:?}");
    assert_eq!(String::from_utf8(run.stdout)?.trim(), rep.kernel_canonical);
    let _ = fs::remove_file(&built.binary.path);
    eprintln!(
        "[lean_oracle_4way] 4-way=int:{expected}, stripped_elf={} B (< 1 MB), live_objects=0",
        elf_bytes.len()
    );
    Ok(())
}

#[test]
fn test_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Linear 1x -> 8x scaling: Farkas certificate replay (N = 200 -> 1600)
    let rep_farkas = check_scaling(
        "farkas_verify_linear_1x_8x",
        200,
        3,
        build_farkas_chain,
        |(prob, cert)| {
            let ok = verify_farkas(prob, cert).is_ok();
            assert!(ok);
            black_box(ok)
        },
    )?;
    assert_pmu_linear(&rep_farkas, BytesExpectation::MustAllocate)?;

    // 2. Linear 1x -> 8x scaling: Bilinear rank-R diagonal replay (R = 40 -> 320)
    let rep_bilin = check_scaling(
        "bilinear_verify_linear_1x_8x",
        40,
        3,
        |n| build_diagonal_bilinear(n as u32),
        |cert| {
            let ok = verify_bilinear_cert(cert).is_ok();
            assert!(ok);
            black_box(ok)
        },
    )?;
    assert_pmu_linear(&rep_bilin, BytesExpectation::MustAllocate)?;

    // 3. Zero-alloc linear 1x -> 8x scaling: hyperplane dot-product check
    let rep_zero = check_scaling(
        "hyperplane_dot_zero_alloc_1x_8x",
        4_000,
        3,
        |n| {
            (0..n as i64)
                .map(|i| (1 + (i & 3), 2 + (i & 1)))
                .collect::<Vec<_>>()
        },
        |pairs| {
            let mut count = 0_i64;
            for &(a, b) in pairs {
                let dot = i128::from(a) * 3 + i128::from(b) * 5;
                if dot > 0 {
                    count += 1;
                }
            }
            assert_eq!(count, pairs.len() as i64);
            black_box(count)
        },
    )?;
    assert_pmu_linear(&rep_zero, BytesExpectation::ExpectZero)?;

    // Negative Control 1 (fail-closed): deliberate allocation under ExpectZero
    let neg_alloc = check_scaling(
        "neg_ctrl_unexpected_alloc",
        128,
        3,
        |n| n,
        |&n| {
            let mut v = Vec::with_capacity(n);
            for i in 0..n {
                v.push(i as i64);
            }
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation negative control to fail closed"
    );

    // Negative Control 2 (fail-closed): deliberate O(n^2) under Linear
    let neg_quad_res = check_scaling(
        "neg_ctrl_quadratic_work",
        160,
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
    let quad_ratio = match neg_quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
        Ok(rep) => match rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 }) {
            Err(BenchError::WorkLimitExceeded { ratio, .. }) => ratio,
            other => {
                return Err(
                    format!("expected WorkLimitExceeded negative control, got {other:?}").into(),
                );
            }
        },
        other => {
            return Err(
                format!("expected WorkLimitExceeded negative control, got {other:?}").into(),
            );
        }
    };

    // Negative Control 3 (fail-closed): deliberate oracle-tamper divergence detection
    let (prob, valid_cert) = build_farkas_chain(4);
    let mut tampered_cert = valid_cert.clone();
    if let Some(FarkasStep::Combine(c)) = tampered_cert.steps.last_mut() {
        c.w1 = Int::zero();
    }
    let lean_valid = farkas_oracle::lean_verify_cert(&prob, &valid_cert);
    let rust_tampered = verify_farkas(&prob, &tampered_cert).is_ok();
    assert_ne!(
        lean_valid, rust_tampered,
        "negative control 3 failed: tampered cert must diverge from valid oracle verdict"
    );
    assert!(
        !farkas_oracle::lean_verify_cert(&prob, &tampered_cert),
        "both oracles must reject tampered certificate"
    );
    eprintln!(
        "[lean_oracle_neg_ctrl] all 3 fail-closed negative controls verified \
         (UnexpectedAllocation, WorkLimitExceeded={:.2}x, OracleTamperDivergence)",
        quad_ratio
    );
    Ok(())
}
