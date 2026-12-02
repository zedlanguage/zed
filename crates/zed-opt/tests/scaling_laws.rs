//! Hardware-PMU `1x -> 8x` scaling benchmarks for the 28-law RVSDG algebraic
//! rewrite engine and `VerifyCert` emission (`ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Runs sequentially in a single test entry point so [`CountingAllocator`] has
//! zero cross-thread contamination, keeps all setup/teardown outside measured
//! closures, and includes an explicit super-linear negative control proving the
//! scaling assertion rejects `O(n^2)` regressions.

use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{LawConfig, optimize_laws};
use zed_span::Span;
use zed_verify::validate_verify_cert;
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PrimOp, RegionKind, RemapMoveKind, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail,
    alpha_hash_cert,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct LawBenchFixture {
    module: ZirModule,
    interner: Interner,
    config: LawConfig,
}

fn assert_linear_scaling(
    report: &ScalingReport,
    bytes: BytesExpectation,
) -> Result<(), BenchError> {
    println!(
        "{}: {:?} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

fn build_multi_law_fixture(n: usize) -> LawBenchFixture {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_rng = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let err_sym = interner.intern("benchFail");
    let f_atom = EdgeFact::typed(ZirType::Atom(Some(err_sym)));

    let mut b = ModuleBuilder::new();
    let Ok((fid, root, ps)) = b.begin_function(
        interner.intern("bench_laws"),
        &[ParamSpec::new(f_arr.clone()), ParamSpec::new(f_int.clone())],
        true,
        sp,
    ) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    b.set_entry(fid);
    let Ok((_, rev_fl)) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int.clone(), sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((_, empty_arr)) = b.emit_prim(root, PrimOp::ArrayMake, &[], f_arr.clone(), sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((_, lo)) = b.emit_const(root, ConstVal::Int(Int::zero()), f_int.clone(), sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((_, hi)) = b.emit_const(root, ConstVal::Int(Int::from(100)), f_int.clone(), sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((_, k5)) = b.emit_const(root, ConstVal::Int(Int::from(5)), f_int.clone(), sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((_, err_v)) = b.emit_const(root, ConstVal::Atom(err_sym), f_atom, sp) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let Ok((id_body, id_ps)) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int.clone())])
    else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };
    let _ = b.set_region_results(id_body, &[id_ps[0]]);
    let Ok((_, id_lam)) = b.emit_lambda(
        root,
        id_body,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp,
    ) else {
        return LawBenchFixture {
            module: ZirModule::new(),
            interner,
            config: LawConfig::release(),
        };
    };

    let mut cur_arr = ps[0];
    let mut acc_int = ps[1];
    let mut reindex_nodes = Vec::with_capacity(n);

    for _ in 0..n {
        if let Ok((rn, r_out)) =
            b.emit_prim(root, PrimOp::Reindex, &[cur_arr, id_lam], f_arr.clone(), sp)
            && let Ok((_, rv1)) =
                b.emit_prim(root, PrimOp::SeqSort, &[r_out, rev_fl], f_arr.clone(), sp)
            && let Ok((_, rv2)) =
                b.emit_prim(root, PrimOp::SeqSort, &[rv1, rev_fl], f_arr.clone(), sp)
            && let Ok((_, cat)) = b.emit_prim(
                root,
                PrimOp::ArrayConcat,
                &[empty_arr, rv2],
                f_arr.clone(),
                sp,
            )
            && let Ok((_, rng)) = b.emit_prim(
                root,
                PrimOp::RangeMake { inclusive: false },
                &[lo, hi],
                f_rng.clone(),
                sp,
            )
            && let Ok((_, got)) = b.emit_prim(root, PrimOp::RangeGet, &[rng, k5], f_int.clone(), sp)
            && let Ok((_, next_acc)) =
                b.emit_prim(root, PrimOp::Add, &[acc_int, got], f_int.clone(), sp)
            && let Ok((_, _dead)) =
                b.emit_prim(root, PrimOp::Mul, &[next_acc, k5], f_int.clone(), sp)
            && let Ok((_, _bub)) =
                b.emit_prim(root, PrimOp::Add, &[k5, err_v], EdgeFact::default(), sp)
        {
            reindex_nodes.push(rn);
            cur_arr = cat;
            acc_int = next_acc;
        }
    }
    let _ = b.set_region_results(root, &[acc_int]);
    let mut module = b.finish();
    let mut cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: zed_hash::Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    cert.digest = alpha_hash_cert(&cert, &interner);
    for nid in reindex_nodes {
        module.remaps.push(NodeRemapInfo {
            node: nid,
            op: ZirRemapOp::Reindex {
                move_kind: RemapMoveKind::Repack,
                has_val_fn: false,
            },
            cert: Some(cert.clone()),
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let mut config = LawConfig::release();
    config.max_rewrites = n.saturating_mul(16).max(16_384);
    LawBenchFixture {
        module,
        interner,
        config,
    }
}

fn bench_multi_law_fixpoint_and_cert() -> Result<(), BenchError> {
    let sanity = build_multi_law_fixture(8);
    let sanity_res = optimize_laws(&sanity.module, &sanity.interner, &sanity.config);
    assert!(sanity_res.is_ok(), "multi-law sanity pass failed");
    if let Ok(res) = sanity_res {
        assert!(validate_verify_cert(&res.cert).is_ok());
        assert!(res.stats.rewrites_applied >= 32);
    }

    let report = check_scaling(
        "zed_opt_laws_28_multi_law_fixpoint",
        128,
        3,
        build_multi_law_fixture,
        |fx| {
            if let Ok(res) = optimize_laws(&fx.module, &fx.interner, &fx.config) {
                let _ = black_box((res.stats.rewrites_applied, res.cert.final_addr));
            }
        },
    )?;
    assert_linear_scaling(&report, BytesExpectation::MustAllocate)
}

fn bench_negative_control_rejects_quadratic() -> Result<(), BenchError> {
    let result = check_scaling(
        "zed_opt_laws_negative_control_quadratic",
        128,
        3,
        |n| (0..n).map(|i| i as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            let _ = black_box(acc);
        },
    );
    let rejected = match result {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            println!("negative control rejected quadratic workload at {ratio:.2}x");
            ratio >= HARD_LIMIT_RATIO
        }
        Ok(report) => {
            report
                .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                .is_err()
                || report.work_ratio >= HARD_LIMIT_RATIO
        }
        Err(other) => return Err(other),
    };
    assert!(
        rejected,
        "negative control failed: quadratic workload was not rejected"
    );
    Ok(())
}

#[test]
fn zed_opt_laws_scaling_suite() -> Result<(), BenchError> {
    bench_multi_law_fixpoint_and_cert()?;
    bench_negative_control_rejects_quadratic()?;
    Ok(())
}
