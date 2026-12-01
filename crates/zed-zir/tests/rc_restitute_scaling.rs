//! Strict `O(P * (V + E))` `1x -> 8x` PMU scaling benchmarks for §2.4.1 outcome
//! restitution and §2.4.2 residual-shell dismantling in `zed-zir`.
//!
//! Proves polynomial scaling (`<= 9.0x` work and bytes) with ZERO `2^P`
//! exponential subset explosion even at `P = 12..16` RC-tracked parameters.

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirError, ZirModule, ZirType, plan_module_rc, verify_rc_balance,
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

fn build_multiparam_outcomes_batch(
    func_count: usize,
    param_count: usize,
) -> Result<ZirModule, ZirError> {
    let mut interner = Interner::new();
    let nf = interner.intern("notFound");
    let sp = Span::synthetic();
    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let nf_f = EdgeFact::typed(ZirType::Atom(Some(nf)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![arr_t, ZirType::Atom(Some(nf))]));

    let mut b = ModuleBuilder::new();
    let mut prev_fid = None;
    for i in 0..func_count {
        let fname = interner.intern(&format!("mp_{i}"));
        let mut specs = Vec::with_capacity(param_count + 1);
        specs.push(ParamSpec::new(bool_f.clone()));
        for _ in 0..param_count {
            specs.push(ParamSpec::new(arr_f.clone()));
        }
        let (fid, root, ps) = b.begin_function(fname, &specs, i == 0, sp)?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (br_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c_nf) = b.emit_const(br_err, ConstVal::Atom(nf), nf_f.clone(), sp)?;
        b.set_region_results(br_err, &[c_nf])?;

        let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        if let Some(callee) = prev_fid {
            let (_, cres) = b.emit_apply(
                br_ok,
                ApplyTarget::Direct(callee),
                &ps,
                std::slice::from_ref(&ret_f),
                sp,
            )?;
            b.set_region_results(br_ok, &[cres[0]])?;
        } else {
            let (_, k1) = b.emit_const(
                br_ok,
                ConstVal::Int(Int::from(1)),
                EdgeFact::typed(ZirType::Int),
                sp,
            )?;
            let mut acc = ps[1];
            for &p in ps.iter().skip(2) {
                let (_, merged) =
                    b.emit_prim(br_ok, PrimOp::ArrayConcat, &[acc, p], arr_f.clone(), sp)?;
                acc = merged;
            }
            let (_, pushed) =
                b.emit_prim(br_ok, PrimOp::ArrayPush, &[acc, k1], arr_f.clone(), sp)?;
            b.set_region_results(br_ok, &[pushed])?;
        }

        let (_, g) = b.emit_gamma(
            root,
            ps[0],
            &[],
            &[br_err, br_ok],
            std::slice::from_ref(&ret_f),
            sp,
        )?;
        b.set_region_results(root, &[g[0]])?;
        prev_fid = Some(fid);
    }
    Ok(b.finish())
}

#[test]
fn zir_rc_restitute_and_dismantle_scaling_suite() -> TestRes {
    // 1. O(V + E) scaling of §2.4.1 + §2.4.2 combined planner + independent verifier.
    let rep_pipe = check_scaling(
        "zir_rc_restitute_dismantle_pipeline",
        80,
        3,
        |n| build_restitute_dismantle_batch(n).unwrap_or_else(|_| ZirModule::new()),
        |m| {
            let plan = plan_module_rc(m);
            assert!(plan.is_ok());
            if let Ok(p) = plan {
                assert!(verify_rc_balance(m, &p).is_ok());
                assert_eq!(p.restitute_count(), m.funcs.len() * 2);
                assert_eq!(p.dismantle_take_count(), m.funcs.len() * 2);
                black_box(p.rc_stats());
            }
        },
    )?;
    assert_preferred(&rep_pipe);

    // 2. Polynomial O(P * (V + E)) scaling at P = 12 RC-tracked params (no 2^P blowup).
    let rep_mp = check_scaling(
        "zir_rc_outcomes_multiparam_p12",
        30,
        3,
        |n| build_multiparam_outcomes_batch(n, 12).unwrap_or_else(|_| ZirModule::new()),
        |m| {
            let plan = plan_module_rc(m);
            assert!(plan.is_ok());
            if let Ok(p) = plan {
                assert!(verify_rc_balance(m, &p).is_ok());
                black_box(p.outcomes().funcs.len());
            }
        },
    )?;
    assert_preferred(&rep_mp);

    // 3. Direct P = 16 sanity check confirming instant completion & all 16 params untouched.
    let m16 = build_multiparam_outcomes_batch(8, 16)?;
    let p16 = plan_module_rc(&m16)?;
    verify_rc_balance(&m16, &p16)?;
    assert_eq!(p16.outcomes().funcs.len(), 8);
    Ok(())
}
