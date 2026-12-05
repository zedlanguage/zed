#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for [`zed_verify::proof_kernel`]
//! and [`zed_verify::bilinear`] (`R6-03/proof-kernel`):
//! 1. Iterative `ProofTerm::Chain` verification (`128 -> 1,024` steps, `MustAllocate`).
//! 2. Sparse `BilinearCert` verification (`64 -> 512` rank-1 blocks, `MustAllocate`).
//! 3. Steady-state `Theorem::grade()` + `Theorem::digest()` lookup (`4,096 -> 32,768`,
//!    `BytesExpectation::ExpectZero` `0 -> 0 B`).
//! 4. Quadratic `O(n^2)` and `ExpectZero` negative controls proving every check can fail.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::SymId;
use zed_num::Int;
use zed_verify::{
    BilinearCert, ChainKind, FactorEntry, Grade, LawContext, PathStep, ProofExpr, ProofKernel,
    ProofPath, ProofTerm, RewriteDir, TensorEntry, Theorem, verify_bilinear_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_chain_fixture(n: usize) -> Result<(LawContext, ProofExpr, ProofTerm), Box<dyn Error>> {
    let mut ctx = LawContext::new();
    let sym_f = SymId(2);
    let sym_b = SymId(3);
    let flip = ctx.register_axiom(
        vec![sym_b],
        ProofExpr::eq(
            ProofExpr::call(sym_f, vec![ProofExpr::var(sym_b), ProofExpr::int_lit(0)]),
            ProofExpr::call(sym_f, vec![ProofExpr::var(sym_b), ProofExpr::int_lit(1)]),
        ),
    )?;

    let e0 = ProofExpr::call(sym_f, vec![ProofExpr::int_lit(7), ProofExpr::int_lit(0)]);
    let e1 = ProofExpr::call(sym_f, vec![ProofExpr::int_lit(7), ProofExpr::int_lit(1)]);

    let mut claims = Vec::with_capacity(n + 1);
    let mut steps = Vec::with_capacity(n);
    claims.push(e0.clone());
    for i in 0..n {
        let dir = if i % 2 == 0 {
            claims.push(e1.clone());
            RewriteDir::LeftToRight
        } else {
            claims.push(e0.clone());
            RewriteDir::RightToLeft
        };
        steps.push(ProofTerm::Rewrite {
            rule: flip,
            direction: dir,
            at: ProofPath(vec![PathStep::BinaryLhs]),
            bindings: vec![(sym_b, ProofExpr::int_lit(7))],
        });
    }
    let goal = ProofExpr::eq(e0, if n % 2 == 0 { claims[n].clone() } else { e1 });
    let proof = ProofTerm::Chain {
        kind: ChainKind::Equality,
        claims,
        steps,
    };
    Ok((ctx, goal, proof))
}

fn build_sparse_bilinear_fixture(blocks: usize) -> BilinearCert {
    // `blocks` disjoint Gauss-style 2x2->2 rank-3 blocks (total rank = 3*blocks).
    let n = blocks as u32;
    let mut target = Vec::with_capacity(blocks * 4);
    let mut u = Vec::with_capacity(blocks * 4);
    let mut v = Vec::with_capacity(blocks * 4);
    let mut w = Vec::with_capacity(blocks * 5);
    for b in 0..n {
        let off = b * 2;
        let r0 = b * 3;
        target.push(TensorEntry::new(off, off, off, 1));
        target.push(TensorEntry::new(off, off + 1, off + 1, 1));
        target.push(TensorEntry::new(off + 1, off, off + 1, 1));
        target.push(TensorEntry::new(off + 1, off + 1, off, -1));

        u.push(FactorEntry::new(r0, off, 1));
        u.push(FactorEntry::new(r0 + 1, off + 1, 1));
        u.push(FactorEntry::new(r0 + 2, off, 1));
        u.push(FactorEntry::new(r0 + 2, off + 1, 1));

        v.push(FactorEntry::new(r0, off, 1));
        v.push(FactorEntry::new(r0 + 1, off + 1, 1));
        v.push(FactorEntry::new(r0 + 2, off, 1));
        v.push(FactorEntry::new(r0 + 2, off + 1, 1));

        w.push(FactorEntry::new(r0, off, 1));
        w.push(FactorEntry::new(r0, off + 1, -1));
        w.push(FactorEntry::new(r0 + 1, off, -1));
        w.push(FactorEntry::new(r0 + 1, off + 1, -1));
        w.push(FactorEntry::new(r0 + 2, off + 1, 1));
    }
    BilinearCert {
        dim_a: n * 2,
        dim_b: n * 2,
        dim_c: n * 2,
        rank_count: n * 3,
        scale: Int::one(),
        target,
        u,
        v,
        w,
    }
}

fn build_theorem_table(n: usize) -> Result<Vec<Theorem>, Box<dyn Error>> {
    let ctx = LawContext::new();
    let goal = ProofExpr::eq(ProofExpr::int_lit(2), ProofExpr::int_lit(2));
    let proof = ProofTerm::Eval {
        domains: vec![],
        max_points: 1,
    };
    let thm = ProofKernel::verify(&ctx, &goal, &proof)?;
    Ok(vec![thm; n])
}

fn assert_linear_report(label: &str, report: &ScalingReport) -> BenchRes {
    let bytes_ratio = report.bytes_ratio.unwrap_or(0.0);
    eprintln!(
        "[{label}] work={:.2}x ({} -> {} {:?}), bytes={:.2}x ({} -> {} B)",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= HARD_LIMIT_RATIO,
        "[{label}] work ratio {:.2}x exceeded hard cap {HARD_LIMIT_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "[{label}] work ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        report.work_ratio
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "[{label}] bytes ratio {bytes_ratio:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
    );
    Ok(())
}

#[test]
fn proof_term_chain_verification_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "proof_term_chain_verify",
        128,
        3,
        build_chain_fixture,
        |fixture| {
            assert!(fixture.is_ok());
            if let Ok((ctx, goal, proof)) = fixture {
                let thm = ProofKernel::verify(ctx, goal, proof);
                assert!(matches!(thm, Ok(ref t) if t.grade() == Grade::Proved));
                let _ = black_box(thm);
            }
        },
    )?;
    assert_linear_report("proof_term_chain_verify", &report)?;
    assert!(
        report.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero MUST reject allocating chain verification"
    );
    Ok(())
}

#[test]
fn sparse_bilinear_cert_verification_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "sparse_bilinear_cert_verify",
        64,
        3,
        build_sparse_bilinear_fixture,
        |cert| {
            let rep = verify_bilinear_cert(cert);
            assert!(matches!(rep, Ok(ref r) if r.grade == Grade::Proved));
            let _ = black_box(rep);
        },
    )?;
    assert_linear_report("sparse_bilinear_cert_verify", &report)
}

#[test]
fn theorem_grade_and_digest_lookup_zero_alloc_scales_linearly() -> BenchRes {
    let report = check_scaling(
        "theorem_grade_digest_lookup_zero_alloc",
        4_096,
        3,
        build_theorem_table,
        |fixture| {
            assert!(fixture.is_ok());
            let mut acc = 0u64;
            if let Ok(theorems) = fixture {
                for thm in theorems {
                    let g = u64::from(thm.grade() == Grade::Proved);
                    let b0 = u64::from(thm.digest().as_bytes()[0]);
                    acc = acc.wrapping_add(g.wrapping_add(b0));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[theorem_grade_digest_lookup_zero_alloc] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.metric,
        report.bytes_small,
        report.bytes_large
    );
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_eq!(report.bytes_small, 0);
    assert_eq!(report.bytes_large, 0);
    assert!(report.work_ratio <= PREFERRED_RATIO);
    Ok(())
}

#[test]
fn negative_controls_prove_scaling_and_zero_alloc_checks_can_fail() -> BenchRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_proof_kernel",
        160,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad {
        Err(err) => eprintln!("[neg_ctrl_quadratic_proof_kernel] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control must exceed hard cap {HARD_LIMIT_RATIO:.1}x, got {:.2}x",
                rep.work_ratio
            );
        }
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_proof_kernel",
        128,
        3,
        |n| n,
        |&n| {
            let v = vec![1u8; n];
            black_box(v)
        },
    )?;
    assert!(
        alloc_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "heap allocation under ExpectZero MUST fail assert_bytes"
    );
    Ok(())
}
