//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for Layer-4 Farkas &
//! Omega/Presburger residual obligation discharge (`R3-03b1`, `R6-03`):
//! 1. `O(N)` linear discharge across `n -> 8n` independent integer-cut and
//!    Farkas-contradiction obligations (`RetiredInstructions` & heap bytes
//!    `<= 9.0x`, `MustAllocate`).
//! 2. `O(1)` `ExpectZero` fast-path on modules with 0 residual obligations
//!    (`<= 1.5x`, `0 -> 0 B`).
//! 3. `O(N)` direct `verify_linear_certificate` replay scaling plus explicit
//!    quadratic work and unexpected-allocation negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_check::IntrinsicCheckConfig;
use zed_driver::{
    discharge_residual_obligations, verify_linear_certificate, verify_omega_certificate,
};
use zed_intern::Interner;
use zed_span::FileId;
use zed_stage::{StageLimits, StagedUnit, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;
use zed_verify::{
    FarkasConclusion, LawContext, LinearIneq, LinearProblem, LinearWitness, OmegaVerdict,
    OmegaWorkBudget, VarDomain, prove_omega_contradiction,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_residual_module(n: usize) -> Option<(StagedUnit, Interner)> {
    let mut src = String::with_capacity(n * 192 + 64);
    for i in 0..n {
        let bound = 2 * (i as i64 + 2) + 1;
        let cut = i as i64 + 2;
        let _ = writeln!(
            src,
            "@require(2 * (x + y) <= {bound})\n\
             @ensure(x + y <= {cut})\n\
             cut_{i}(x: int, y: int) -> int = x + y;\n\
             @ensure(!(x >= 1 && y >= 1 && 2 * x + 3 * y <= 4))\n\
             farkas_{i}(x: int, y: int) -> int = x + y;"
        );
    }
    let _ = writeln!(src, "main() -> int = cut_0(1, 1) + farkas_0(1, 1);");
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::Legacy,
    )
    .ok()?;
    Some((staged, interner))
}

fn build_clean_module(n: usize) -> Option<(StagedUnit, Interner)> {
    let mut src = String::with_capacity(n * 64 + 64);
    for i in 0..n {
        let _ = writeln!(src, "clean_{i}(x: int) -> int = x + {i};");
    }
    let _ = writeln!(src, "main() -> int = clean_0(42);");
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::Legacy,
    )
    .ok()?;
    Some((staged, interner))
}

#[test]
fn layer4_residual_discharge_scales_linearly() -> BenchRes {
    // Sanity-verify exact certificate counts outside measured closure.
    let (mut probe, probe_int) = build_residual_module(4).ok_or("staging residual probe failed")?;
    let probe_rep = discharge_residual_obligations(
        &probe.parsed,
        &probe.resolved,
        &mut probe.typed,
        &probe_int,
    );
    assert!(!probe.typed.has_errors(), "{:?}", probe.typed.diags);
    assert_eq!(probe_rep.residual_rejected, 0);
    assert!(probe_rep.omega_proved >= 4, "{probe_rep:?}");
    assert!(probe_rep.farkas_verified >= 8, "{probe_rep:?}");
    assert_eq!(probe_rep.diagnostics_cleared, 12);

    let laws = LawContext::new();
    for ob in &probe_rep.certificates {
        match &ob.cert {
            zed_driver::DischargedCert::ProofKernel {
                proposition,
                proof_term,
                ..
            } => {
                let _ = verify_omega_certificate(&laws, proposition, proof_term)?;
            }
            zed_driver::DischargedCert::FarkasContradiction { linear_witness, .. } => {
                assert_eq!(
                    verify_linear_certificate(linear_witness, true)?,
                    FarkasConclusion::Infeasible
                );
            }
        }
    }

    let rep = check_scaling_fresh(
        "layer4_farkas_omega_discharge",
        4,
        5,
        build_residual_module,
        |unit| {
            let Some((mut staged, interner)) = unit else {
                return black_box(None);
            };
            let report = discharge_residual_obligations(
                &staged.parsed,
                &staged.resolved,
                &mut staged.typed,
                &interner,
            );
            black_box(Some((staged, interner, report)))
        },
    )?;
    let bytes_ratio = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    eprintln!(
        "layer4_farkas_omega_discharge: work {:.3}x ({} -> {}), bytes {:.3}x ({} -> {} B)",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "work ratio {:.3}x exceeded preferred 9.0x bound",
        rep.work_ratio
    );
    assert!(
        bytes_ratio <= 9.0,
        "bytes ratio {:.3}x exceeded preferred 9.0x bound",
        bytes_ratio
    );
    Ok(())
}

#[test]
fn zero_residual_fast_path_is_o1_zero_alloc() -> BenchRes {
    let (mut probe, probe_int) = build_clean_module(8).ok_or("staging clean probe failed")?;
    let rep_probe = discharge_residual_obligations(
        &probe.parsed,
        &probe.resolved,
        &mut probe.typed,
        &probe_int,
    );
    assert_eq!(rep_probe.diagnostics_cleared, 0);
    assert_eq!(rep_probe.farkas_verified, 0);

    let rep = check_scaling_fresh(
        "layer4_zero_residual_fast_path",
        16,
        7,
        build_clean_module,
        |unit| {
            let Some((mut staged, interner)) = unit else {
                return black_box(None);
            };
            let report = discharge_residual_obligations(
                &staged.parsed,
                &staged.resolved,
                &mut staged.typed,
                &interner,
            );
            black_box(Some((staged, interner, report)))
        },
    )?;
    eprintln!(
        "layer4_zero_residual_fast_path: work {:.3}x ({} -> {}), bytes {} -> {} B",
        rep.work_ratio, rep.work_small, rep.work_large, rep.bytes_small, rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn direct_farkas_verifier_scales_linearly_with_negative_controls() -> BenchRes {
    let problem = LinearProblem {
        domains: vec![VarDomain::Int, VarDomain::Int],
        premises: vec![
            LinearIneq::from_pairs(&[(0, -1)], -1),
            LinearIneq::from_pairs(&[(1, -1)], -1),
            LinearIneq::from_pairs(&[(0, 2), (1, 3)], 4),
        ],
        goal: None,
    };
    let OmegaVerdict::Proved { cert, .. } = prove_omega_contradiction(
        &problem.premises,
        &problem.domains,
        OmegaWorkBudget::DEFAULT,
    ) else {
        return Err("expected Farkas contradiction witness".into());
    };
    let witness = LinearWitness { problem, cert };

    let rep = check_scaling(
        "direct_verify_farkas_replay",
        32,
        7,
        |n| vec![witness.clone(); n],
        |batch| {
            let mut ok = 0usize;
            for w in batch {
                if verify_linear_certificate(w, true).is_ok() {
                    ok += 1;
                }
            }
            black_box(ok)
        },
    )?;
    let bytes_ratio = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    eprintln!(
        "direct_verify_farkas_replay: work {:.3}x ({} -> {}), bytes {:.3}x ({} -> {} B)",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= 9.0,
        "work ratio {:.3}x exceeded preferred 9.0x bound",
        rep.work_ratio
    );

    // Negative control 1: quadratic O(N^2) workload must be rejected.
    let quad = check_scaling(
        "quadratic_negative_control",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must trigger WorkLimitExceeded, got {quad:?}"
    );

    // Negative control 2: unexpected heap allocation must fail ExpectZero.
    let alloc_rep = check_scaling(
        "unexpected_alloc_negative_control",
        16,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating workload must fail ExpectZero"
    );
    Ok(())
}
