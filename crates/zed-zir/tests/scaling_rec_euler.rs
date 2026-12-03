#![forbid(unsafe_code)]
//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling suite for `R4-02a/fold-map-rec`
//! Euler-tour RVSDG ZIR lowering, structural/RC verification, and deep-tree evaluation:
//! 1. `N` variants lowered into Euler-tour ZIR + `validate_module` + `alpha_hash_module` +
//!    `plan_module_rc` + `verify_rc_balance` (`1x -> 8x`)
//! 2. `N` deep recursive tree nodes contracted via `eval_euler_fold` + `eval_fused_map_fold` (`1x -> 8x`)
//! 3. Explicit quadratic negative control proving `BenchError::WorkLimitExceeded`.
//!
//! Uses `check_scaling_fresh` so setup and teardown occur strictly outside measured windows,
//! enforcing `BytesExpectation::MustAllocate` and `<= PREFERRED_RATIO`.

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, WorkMetric,
    assert_bytes_ratio, black_box, check_scaling, check_scaling_fresh,
};
use zed_intern::{Interner, SymId};
use zed_zir::{
    EulerFieldVal, EulerMemberSpec, EulerNodeId, EulerScalar, EulerSlotKind, EulerTourPlan,
    EulerTreeArena, EulerVariantSpec, ZirRecFoldOp, ZirRecMapOp, ZirType, eval_euler_fold,
    eval_fused_map_fold, lower_rec_fold_to_zir, plan_module_rc, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_pmu(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio,
    );
    assert_bytes_ratio(report, BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

struct LowerSetup {
    op: ZirRecFoldOp,
    interner: Interner,
}

fn build_lower_setup(variant_count: usize) -> LowerSetup {
    let mut interner = Interner::new();
    let root_name = interner.intern("Expr");
    let mut variants = Vec::with_capacity(variant_count);
    for i in 0..variant_count {
        let tag = interner.intern(&format!("v_{i}"));
        let slots = if i % 2 == 0 {
            vec![EulerSlotKind::ScalarPayload(ZirType::Int)]
        } else {
            vec![
                EulerSlotKind::RecursiveChild { member_idx: 0 },
                EulerSlotKind::RecursiveChild { member_idx: 0 },
            ]
        };
        variants.push(EulerVariantSpec { tag, slots });
    }
    for s in [
        "__zed_rec_euler_enter",
        "__zed_rec_euler_exit",
        "__zed_rec_euler_driver",
        "work",
        "node",
        "member_idx",
        "res",
        "root",
    ] {
        let _ = interner.intern(s);
    }
    let op = ZirRecFoldOp {
        root_member: 0,
        members: vec![EulerMemberSpec {
            name: root_name,
            variants,
            result_ty: ZirType::Int,
        }],
        parallel_independent_children: true,
        fused_map_params: Vec::new(),
    };
    LowerSetup { op, interner }
}

struct EvalSetup {
    plan: Option<EulerTourPlan>,
    arena: EulerTreeArena,
    root: EulerNodeId,
    nil_tag: SymId,
}

fn build_eval_setup(depth: usize) -> EvalSetup {
    let mut interner = Interner::new();
    let list_name = interner.intern("List");
    let nil_tag = interner.intern("nil");
    let cons_tag = interner.intern("cons");
    let param_a = interner.intern("A");
    let plan = EulerTourPlan::new_map(
        ZirRecMapOp {
            root_member: 0,
            members: vec![EulerMemberSpec {
                name: list_name,
                variants: vec![
                    EulerVariantSpec {
                        tag: nil_tag,
                        slots: Vec::new(),
                    },
                    EulerVariantSpec {
                        tag: cons_tag,
                        slots: vec![
                            EulerSlotKind::MappedParam {
                                param: param_a,
                                src_ty: ZirType::Int,
                                dst_ty: ZirType::Int,
                            },
                            EulerSlotKind::RecursiveChild { member_idx: 0 },
                        ],
                    },
                ],
                result_ty: ZirType::Int,
            }],
            mapped_params: vec![param_a],
            parallel_independent_children: true,
        },
        &interner,
    )
    .ok();

    let mut arena = EulerTreeArena::with_capacity(depth + 1);
    let mut cur = arena.alloc(0, nil_tag, Vec::new());
    for i in (1..=depth).rev() {
        cur = arena.alloc(
            0,
            cons_tag,
            vec![
                EulerFieldVal::Scalar(EulerScalar::Int(i as i64)),
                EulerFieldVal::Child(cur),
            ],
        );
    }
    EvalSetup {
        plan,
        arena,
        root: cur,
        nil_tag,
    }
}

#[test]
fn zir_rec_euler_hardware_pmu_scaling_suite() -> TestRes {
    // 1. Scale Euler-tour ZIR lowering + validation + α-hashing + Perceus RC balance (16 -> 128 variants).
    let lower_rep = check_scaling_fresh(
        "zir_rec_euler_lower_validate_rc_1x_8x",
        16,
        3,
        build_lower_setup,
        |mut setup| {
            let ir_res = lower_rec_fold_to_zir(&setup.op, &mut setup.interner);
            assert!(ir_res.is_ok());
            if let Ok(ir) = ir_res {
                assert!(ir.verify_digest(&setup.interner));
                let rc_res = plan_module_rc(&ir.module);
                assert!(rc_res.is_ok());
                if let Ok(rc_plan) = rc_res {
                    assert!(verify_rc_balance(&ir.module, &rc_plan).is_ok());
                    return black_box((Some((ir, rc_plan)), setup));
                }
            }
            black_box((None, setup))
        },
    )?;
    assert_linear_pmu(&lower_rep)?;

    // 2. Scale constant-stack Euler-tour fold + fused map-fold evaluation (2048 -> 16384 nodes).
    let eval_rep = check_scaling_fresh(
        "zir_rec_euler_eval_deep_tree_1x_8x",
        2048,
        3,
        build_eval_setup,
        |setup| {
            let nil_tag = setup.nil_tag;
            let alg = |_m: u32, tag: SymId, scalars: &[EulerScalar], kids: &[i64]| {
                if tag == nil_tag {
                    0i64
                } else if let EulerScalar::Int(v) = scalars[0] {
                    v.wrapping_add(kids[0])
                } else {
                    0
                }
            };
            assert!(setup.plan.is_some());
            if let Some(plan) = &setup.plan {
                let s1 = eval_euler_fold(plan, &setup.arena, setup.root, alg);
                let s2 = eval_fused_map_fold(
                    plan,
                    &setup.arena,
                    setup.root,
                    |_p, s| match s {
                        EulerScalar::Int(v) => EulerScalar::Int(v.wrapping_mul(3).wrapping_add(1)),
                        other => other.clone(),
                    },
                    alg,
                );
                assert!(s1.is_ok() && s2.is_ok());
                return black_box((s1.ok(), s2.ok(), setup));
            }
            black_box((None, None, setup))
        },
    )?;
    assert_linear_pmu(&eval_rep)?;

    // 3. Explicit quadratic negative control proving `check_scaling` rejects O(n^2) work (~64x).
    let neg = check_scaling(
        "zir_rec_euler_quadratic_negative_control",
        256,
        1,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_mul(29))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc);
        },
    );
    match neg {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            assert!(ratio > 20.0, "expected ~64x, got {ratio:.2}x");
        }
        other => {
            return Err(format!("expected BenchError::WorkLimitExceeded, got {other:?}").into());
        }
    }

    if std::env::var("ZED_BENCH_REQUIRE_PMU").is_ok_and(|v| v == "1" || v == "true") {
        assert_eq!(lower_rep.metric, WorkMetric::RetiredInstructions);
        assert_eq!(eval_rep.metric, WorkMetric::RetiredInstructions);
    }

    Ok(())
}
