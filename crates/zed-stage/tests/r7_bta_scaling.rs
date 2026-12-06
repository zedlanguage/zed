//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R7-01/bta-graph` (`design/05-02 §3.1–§3.7`, `design/04-06 §8.3`).
//!
//! Compile in `zed-build` (`--profile bench-test --all-features --no-run`) and
//! execute ONLY the pre-compiled binary in `zed-test` on isolated CPUs
//! (`12-15,28-31`) with `ZED_BENCH_REQUIRE_PMU=1 --test-threads=1`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_types::{RecordField, RecordType, TypeArena, TypeId, TypeNode};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, NodeId, ParamSpec,
    PrimOp, RegionKind, ValueId, ZirModule, ZirType,
};

use zed_stage::{
    BtaConfig, BtaSeeds, BtaSummary, StageLimits, analyze_bta, collect_regular_subterms_readonly,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

fn build_linear_bta_module(
    n_funcs: usize,
) -> Result<(ZirModule, Interner, BtaSeeds), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fin_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(3)),
    ));
    let mut b = ModuleBuilder::new();
    let seeds = BtaSeeds::default();

    for i in 0..n_funcs {
        let name = interner.intern(&format!("fn_{i}"));
        let (_, rid, params) = b.begin_function(
            name,
            &[ParamSpec::new(fin_f.clone()), ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
        let (_, s_add) = b.emit_prim(rid, PrimOp::Add, &[c1, c2], int_f.clone(), sp)?;
        let (_, d_add) = b.emit_prim(rid, PrimOp::Add, &[params[1], s_add], int_f.clone(), sp)?;
        let (_, eq_v) = b.emit_prim(rid, PrimOp::Eq, &[params[0], c1], bool_f.clone(), sp)?;

        let (br0, bp0) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, b0_res) = b.emit_prim(br0, PrimOp::Add, &[bp0[0], c1], int_f.clone(), sp)?;
        b.set_region_results(br0, &[b0_res])?;

        let (br1, bp1) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (_, b1_res) = b.emit_prim(br1, PrimOp::Sub, &[bp1[0], c2], int_f.clone(), sp)?;
        b.set_region_results(br1, &[b1_res])?;

        let (_, g_out) = b.emit_gamma(
            rid,
            eq_v,
            &[d_add],
            &[br0, br1],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        b.set_region_results(rid, &g_out)?;
    }

    Ok((b.finish(), interner, seeds))
}

fn build_theta_chain_module(n_loops: usize) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_, rid, params) = b.begin_function(
        interner.intern("theta_chain"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (_, c8) = b.emit_const(rid, ConstVal::Int(Int::from(8)), int_f.clone(), sp)?;
    let mut carry_s = c0;
    let mut carry_d = params[0];
    for _ in 0..n_loops {
        let (tb, tp) = b.create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )?;
        let (_, ns) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], int_f.clone(), sp)?;
        let (_, nd) = b.emit_prim(tb, PrimOp::Add, &[tp[1], ns], int_f.clone(), sp)?;
        let (_, cond) = b.emit_prim(tb, PrimOp::Lt, &[ns, c8], bool_f.clone(), sp)?;
        b.set_region_results(tb, &[cond, ns, nd])?;
        let (_, outs) = b.emit_theta(
            rid,
            tb,
            &[carry_s, carry_d],
            &[int_f.clone(), int_f.clone()],
            sp,
        )?;
        carry_s = outs[0];
        carry_d = outs[1];
    }
    b.set_region_results(rid, &[carry_d])?;
    Ok((b.finish(), interner))
}

fn build_type_dag(n_layers: usize) -> (TypeArena, TypeId, Vec<(TypeId, Span)>) {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let mut cur = arena.int_ty;
    let mut calls = Vec::with_capacity(n_layers);
    for i in 0..n_layers {
        let f_a = interner.intern(&format!("f_a_{i}"));
        let f_b = interner.intern(&format!("f_b_{i}"));
        let arr = arena.intern(TypeNode::Array {
            elem: cur,
            len: None,
        });
        cur = arena.intern(TypeNode::Record(RecordType {
            fields: Box::from([
                RecordField { name: f_a, ty: arr },
                RecordField {
                    name: f_b,
                    ty: arena.bool_ty,
                },
            ]),
            open: false,
        }));
        calls.push((arr, sp));
    }
    (arena, cur, calls)
}

#[test]
fn r7_bta_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) full BTA reachability + Jones's Trick + canonical digest (64 -> 512 funcs).
    let r_reach = check_scaling(
        "bta_reachability_trick_digest_64_to_512",
        64,
        5,
        |n| build_linear_bta_module(n).ok(),
        |prep| {
            assert!(prep.is_some(), "bta module setup failed");
            if let Some((ref module, ref interner, ref seeds)) = *prep {
                let out = analyze_bta(module, seeds, interner, BtaConfig::default());
                assert!(out.is_ok(), "analyze_bta failed: {:?}", out.as_ref().err());
                if let Ok(ref s) = out {
                    assert!(!s.admitted_tricks.is_empty());
                }
                return black_box(Some(out));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_reach)?;

    // 2. O(V + E) Theta fixpoint convergence over chained loops (64 -> 512 Theta loops).
    let r_theta = check_scaling(
        "bta_theta_fixpoint_chain_64_to_512",
        64,
        5,
        |n| build_theta_chain_module(n).ok(),
        |prep| {
            assert!(prep.is_some(), "theta fixture setup failed");
            if let Some((ref module, ref interner)) = *prep {
                let out = analyze_bta(module, &BtaSeeds::default(), interner, BtaConfig::default());
                assert!(out.is_ok(), "theta bta failed: {:?}", out.as_ref().err());
                return black_box(Some(out));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_theta)?;

    // 3. O(N) iterative T::shape regular-subterm check (64 -> 512 layers, zero arena clone!).
    let r_subterm = check_scaling(
        "bta_shape_subterm_check_64_to_512",
        64,
        5,
        build_type_dag,
        |(arena, root_ty, calls)| {
            let out = collect_regular_subterms_readonly(
                arena,
                *root_ty,
                StageLimits::default().work_limit,
            );
            assert!(out.is_ok(), "subterm collection failed");
            if let Ok((ref allowed, _)) = out {
                let matched = calls
                    .iter()
                    .filter(|&&(rec_ty, _)| allowed.contains(&rec_ty))
                    .count();
                assert_eq!(matched, calls.len());
            }
            black_box(out)
        },
    )?;
    assert_linear_report(&r_subterm)?;

    // 4. O(1) ExpectZero summary lookups on 64-func vs 512-func BtaSummary.
    let r_o1 = check_scaling(
        "bta_summary_lookup_o1_zero_alloc_64_to_512",
        64,
        5,
        |n| -> Option<(BtaSummary, ValueId, NodeId, FuncId)> {
            let (m, interner, seeds) = build_linear_bta_module(n).ok()?;
            let s = analyze_bta(&m, &seeds, &interner, BtaConfig::default()).ok()?;
            let v = ValueId(u32::try_from(s.values.len().saturating_sub(1)).ok()?);
            let nid = NodeId(u32::try_from(s.nodes.len().saturating_sub(1)).ok()?);
            let fid = FuncId(u32::try_from(s.funcs.len().saturating_sub(1)).ok()?);
            Some((s, v, nid, fid))
        },
        |prep| {
            assert!(prep.is_some(), "lookup fixture setup failed");
            let mut acc = 0u64;
            if let Some((ref s, v, nid, fid)) = *prep {
                for _ in 0..4_000usize {
                    acc = acc.wrapping_add(u64::from(s.is_static(black_box(v))));
                    acc = acc.wrapping_add(u64::from(s.node_bta(black_box(nid)).is_some()));
                    acc = acc.wrapping_add(u64::from(s.func_summary(black_box(fid)).is_some()));
                    acc =
                        acc.wrapping_add(u64::from(s.trick_for_consumer(black_box(nid)).is_some()));
                    acc = acc.wrapping_add(u64::from(s.digest().as_bytes()[0]));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        r_o1.name,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
        r_o1.metric,
    );
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Negative controls proving work-cap, ExpectZero, and Sublinear guards can fail!
    let quad_err = check_scaling(
        "neg_control_quadratic_bta",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );
    assert!(
        r_reach.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject allocating BTA pass"
    );
    assert!(
        r_reach
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "Sublinear(1.5) must reject O(V+E) BTA pass"
    );
    Ok(())
}
