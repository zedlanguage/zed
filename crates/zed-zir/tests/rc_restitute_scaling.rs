//! Strict `O(P * (V + E))` and `O(V + E)` `1x -> 8x` PMU scaling benchmarks for
//! §2.4.1 outcome restitution and §2.4.2 residual-shell dismantling in `zed-zir`.
//!
//! Proves polynomial scaling (`<= 9.0x` work and bytes) with zero `2^P` subset
//! blowup as parameter width `P` scales directly (`7 -> 56`), and linear-time
//! `RecordWith` chain dismantling with zero `O(n^2)` rescanning.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling_allocating};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirError,
    ZirModule, ZirType, plan_module_rc, verify_rc_balance,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_preferred(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:.2}x ({}->{}) (preferred <= {:.1}x)",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        PREFERRED_RATIO
    );
    assert!(
        !rep.above_preferred,
        "{} exceeded {:.1}x preferred ceiling: work={:.2}x bytes={:?}",
        rep.name, PREFERRED_RATIO, rep.work_ratio, rep.bytes_ratio
    );
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(
        rep.assert_bytes(zed_benchkit::BytesExpectation::MustAllocate)
            .is_ok()
    );
    assert!(rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}

fn build_restitute_dismantle_batch(n: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_cnt = interner.intern("count");
    let oob = interner.intern("outOfBounds");
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let oob_f = EdgeFact::typed(ZirType::Atom(Some(oob)));
    let rec_t = ZirType::Record(vec![(f_cnt, ZirType::Int), (f_xs, arr_t.clone())]);
    let rec_f = EdgeFact::typed(rec_t);
    let set_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(oob))]));

    let mut b = ModuleBuilder::new();
    for i in 0..n {
        let fname = interner.intern(&format!("step_{i}"));
        let (fid, root, ps) = b.begin_function(
            fname,
            &[
                ParamSpec::new(rec_f.clone()),
                ParamSpec::new(int_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
        let (_, xs) = b.emit_prim(eb, PrimOp::RecordGet(f_xs), &[ps[0]], arr_f.clone(), sp)?;
        let (_, res) = b.emit_prim(eb, PrimOp::ArraySet, &[xs, ps[1], ps[2]], set_f.clone(), sp)?;
        b.set_region_results(eb, &[res])?;
        let (ha, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(oob_f.clone())])?;
        let (_, hxs) = b.emit_prim(ha, PrimOp::RecordGet(f_xs), &[ps[0]], arr_f.clone(), sp)?;
        b.set_region_results(ha, &[hxs])?;
        let (_, eh) = b.emit_else_handle(
            root,
            eb,
            &[ElseArm {
                atom: oob,
                handler: ha,
            }],
            None,
            &[],
            std::slice::from_ref(&arr_f),
            sp,
        )?;
        let (_, updated) = b.emit_prim(
            root,
            PrimOp::RecordWith(f_xs),
            &[ps[0], eh[0]],
            rec_f.clone(),
            sp,
        )?;
        b.set_region_results(root, &[updated])?;
    }
    Ok(b.finish())
}

struct ParamWidthFixture {
    module: ZirModule,
    func_count: usize,
    param_count: usize,
    not_found: SymId,
    partial: SymId,
}

/// Builds `func_count` functions each taking `param_count` owned RC array
/// parameters plus a selector `ps[0]`.
/// - Branch 0 returns `#notFound` leaving all `param_count` RC params untouched.
/// - Branch 1 spends only `ps[1]` and returns `#partial` leaving `ps[2..=P]` untouched.
/// - Branch 2 consumes all `param_count` RC params into a single `TupleMake`.
fn build_param_width_fixture(
    func_count: usize,
    param_count: usize,
) -> Result<ParamWidthFixture, ZirError> {
    let mut interner = Interner::new();
    let not_found = interner.intern("notFound");
    let partial = interner.intern("partial");
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(not_found)));
    let part_f = EdgeFact::typed(ZirType::Atom(Some(partial)));
    let tup_t = ZirType::Tuple(vec![arr_t; param_count]);
    let tup_f = EdgeFact::typed(tup_t.clone());
    let ret_f = EdgeFact::typed(ZirType::Union(vec![
        tup_t,
        ZirType::Atom(Some(not_found)),
        ZirType::Atom(Some(partial)),
    ]));

    let mut b = ModuleBuilder::new();
    for i in 0..func_count {
        let fname = interner.intern(&format!("pw_{i}"));
        let mut specs = Vec::with_capacity(param_count + 1);
        specs.push(ParamSpec::new(int_f.clone()));
        for _ in 0..param_count {
            specs.push(ParamSpec::new(arr_f.clone()));
        }
        let (fid, root, ps) = b.begin_function(fname, &specs, i == 0, sp)?;
        if i == 0 {
            b.set_entry(fid);
        }

        // Branch 0: #notFound (all P RC params untouched).
        let (br_nf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_nf) = b.emit_const(br_nf, ConstVal::Atom(not_found), nf_f.clone(), sp)?;
        b.set_region_results(br_nf, &[c_nf])?;

        // Branch 1: #partial (spends ps[1] only; ps[2..=P] remain untouched).
        let (br_part, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, k1) = b.emit_const(br_part, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, _spent) =
            b.emit_prim(br_part, PrimOp::ArrayPush, &[ps[1], k1], arr_f.clone(), sp)?;
        let (_, c_part) = b.emit_const(br_part, ConstVal::Atom(partial), part_f.clone(), sp)?;
        b.set_region_results(br_part, &[c_part])?;

        // Branch 2: consumes all P RC params in one TupleMake.
        let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, tup) = b.emit_prim(br_ok, PrimOp::TupleMake, &ps[1..], tup_f.clone(), sp)?;
        b.set_region_results(br_ok, &[tup])?;

        let (_, g) = b.emit_gamma(
            root,
            ps[0],
            &[],
            &[br_nf, br_part, br_ok],
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b.set_region_results(root, &[g[0]])?;
    }

    Ok(ParamWidthFixture {
        module: b.finish(),
        func_count,
        param_count,
        not_found,
        partial,
    })
}

fn assert_param_width_outcomes(fx: &ParamWidthFixture, plan: &zed_zir::ModuleRcPlan) {
    assert_eq!(plan.outcomes().funcs.len(), fx.func_count);
    for f_idx in 0..fx.func_count {
        let fid = FuncId(f_idx as u32);
        let summary = plan.outcomes().func_summary(fid);
        assert!(summary.is_some(), "missing outcome summary for {fid:?}");
        if let Some(summary) = summary {
            assert!(
                !summary.untouched_by_tag.is_empty(),
                "untouched_by_tag unexpectedly empty for {fid:?}"
            );
            assert_eq!(
                summary
                    .untouched_by_tag
                    .get(&fx.not_found)
                    .map(|bits| bits.count_ones()),
                Some(fx.param_count)
            );
            for p in 1..=fx.param_count {
                assert!(summary.is_param_untouched(p, fx.not_found));
            }
            assert_eq!(
                summary
                    .untouched_by_tag
                    .get(&fx.partial)
                    .map(|bits| bits.count_ones()),
                Some(fx.param_count - 1)
            );
            assert!(
                !summary.is_param_untouched(1, fx.partial),
                "ps[1] was spent on #partial and must not be marked untouched"
            );
            for p in 2..=fx.param_count {
                assert!(summary.is_param_untouched(p, fx.partial));
            }
        }
    }
}

/// Builds a linear chain of `chain_len` consecutive `RecordWith` updates where
/// each hop projects and mutates one field before refilling it (`r = r with { f = r.f.push(c) }`).
fn build_record_with_chain(chain_len: usize) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t)]);
    let rec_f = EdgeFact::typed(rec_t);

    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("rw_chain"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(int_f)],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut cur = ps[0];
    for step in 0..chain_len {
        let field = if step % 2 == 0 { f_xs } else { f_ys };
        let (_, got) = b.emit_prim(root, PrimOp::RecordGet(field), &[cur], arr_f.clone(), sp)?;
        let (_, pushed) = b.emit_prim(root, PrimOp::ArrayPush, &[got, ps[1]], arr_f.clone(), sp)?;
        let (_, next) = b.emit_prim(
            root,
            PrimOp::RecordWith(field),
            &[cur, pushed],
            rec_f.clone(),
            sp,
        )?;
        cur = next;
    }
    b.set_region_results(root, &[cur])?;
    Ok(b.finish())
}

#[test]
fn zir_rc_restitute_and_dismantle_scaling_suite() -> TestRes {
    // 1. O(V + E) scaling of §2.4.1 + §2.4.2 combined planner + independent verifier.
    let rep_pipe = check_scaling_allocating(
        "zir_rc_restitute_dismantle_pipeline",
        80,
        3,
        |n| {
            (
                n,
                build_restitute_dismantle_batch(n).expect("restitute batch fixture failed"),
            )
        },
        |(expected_n, m)| {
            assert_eq!(m.funcs.len(), *expected_n);
            let p = plan_module_rc(m).expect("plan_module_rc failed");
            verify_rc_balance(m, &p).expect("verify_rc_balance failed");
            assert_eq!(p.restitute_count(), *expected_n * 2);
            assert_eq!(p.dismantle_take_count(), *expected_n * 2);
            assert_eq!(p.refill_sites.len(), *expected_n);
            black_box(p.rc_stats());
        },
    )?;
    assert_preferred(&rep_pipe);

    // 2. Direct parameter-width P scaling (P = 7 -> 56, 8x) verifying polynomial O(P * (V + E))
    //    cost and concrete untouched/spent parameter bits per failure tag.
    let rep_pw = check_scaling_allocating(
        "zir_rc_outcomes_param_width",
        7,
        3,
        |p| build_param_width_fixture(8, p).expect("param-width fixture failed"),
        |fx| {
            assert_eq!(fx.module.funcs.len(), fx.func_count);
            let p = plan_module_rc(&fx.module).expect("plan_module_rc failed");
            verify_rc_balance(&fx.module, &p).expect("verify_rc_balance failed");
            assert_param_width_outcomes(fx, &p);
            black_box(p.outcomes().funcs.len());
        },
    )?;
    assert_preferred(&rep_pw);

    // 3. Growing RecordWith chain (150 -> 1200, 8x) verifying O(n log n) value-use indexing
    //    and suffix refill-mask memoization with zero quadratic rescanning.
    let rep_rw = check_scaling_allocating(
        "zir_rc_dismantle_record_with_chain",
        150,
        3,
        |n| {
            (
                n,
                build_record_with_chain(n).expect("record-with chain fixture failed"),
            )
        },
        |(expected_n, m)| {
            let p = plan_module_rc(m).expect("plan_module_rc failed");
            verify_rc_balance(m, &p).expect("verify_rc_balance failed");
            assert_eq!(p.dismantle_take_count(), *expected_n);
            black_box(p.rc_stats());
        },
    )?;
    assert_preferred(&rep_rw);

    // 4. Direct P = 16 sanity check confirming concrete untouched & selectively spent bits.
    let fx16 = build_param_width_fixture(8, 16)?;
    let p16 = plan_module_rc(&fx16.module)?;
    verify_rc_balance(&fx16.module, &p16)?;
    assert_param_width_outcomes(&fx16, &p16);
    Ok(())
}

#[test]
fn record_with_chain_erased_types_pure_chain_and_missing_hop_field() -> TestRes {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_miss = interner.intern("missingField");
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let rec_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_ys, arr_t)]);
    let rec_f = EdgeFact::typed(rec_t);

    // 1. Erased intermediate EdgeFact::unknown() chain with active takes across hops.
    let mut b = ModuleBuilder::new();
    let (fid0, r0, p0) = b.begin_function(
        interner.intern("erased_rw_chain"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid0);
    let (_, g0) = b.emit_prim(r0, PrimOp::RecordGet(f_xs), &[p0[0]], arr_f.clone(), sp)?;
    let (_, u0) = b.emit_prim(r0, PrimOp::ArrayPush, &[g0, p0[1]], arr_f.clone(), sp)?;
    let (_, w0) = b.emit_prim(
        r0,
        PrimOp::RecordWith(f_xs),
        &[p0[0], u0],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, g1) = b.emit_prim(r0, PrimOp::RecordGet(f_ys), &[w0], arr_f.clone(), sp)?;
    let (_, u1) = b.emit_prim(r0, PrimOp::ArrayPush, &[g1, p0[1]], arr_f.clone(), sp)?;
    let (_, w1) = b.emit_prim(
        r0,
        PrimOp::RecordWith(f_ys),
        &[w0, u1],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r0, &[w1])?;

    // 2. Multi-hop RecordWith where a downstream hop updates a field absent from the layout.
    let (_, r1, p1) = b.begin_function(
        interner.intern("missing_hop_rw"),
        &[
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, mg0) = b.emit_prim(r1, PrimOp::RecordGet(f_xs), &[p1[0]], arr_f.clone(), sp)?;
    let (_, mu0) = b.emit_prim(r1, PrimOp::ArrayPush, &[mg0, p1[1]], arr_f.clone(), sp)?;
    let (_, mw0) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_xs),
        &[p1[0], mu0],
        rec_f.clone(),
        sp,
    )?;
    let (_, mw1) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_ys),
        &[mw0, p1[2]],
        rec_f.clone(),
        sp,
    )?;
    let (_, mw2) = b.emit_prim(
        r1,
        PrimOp::RecordWith(f_miss),
        &[mw1, p1[2]],
        rec_f.clone(),
        sp,
    )?;
    b.set_region_results(r1, &[mw2])?;

    // 3. Pure RecordWith chain with zero take candidates (exercises fast empty-take skip).
    let (_, r2, p2) = b.begin_function(
        interner.intern("pure_rw_chain"),
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let mut cur = p2[0];
    for step in 0..16 {
        let field = if step % 2 == 0 { f_xs } else { f_ys };
        let (_, next) = b.emit_prim(
            r2,
            PrimOp::RecordWith(field),
            &[cur, p2[1]],
            rec_f.clone(),
            sp,
        )?;
        cur = next;
    }
    b.set_region_results(r2, &[cur])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(plan.dismantle_take_count(), 2);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
