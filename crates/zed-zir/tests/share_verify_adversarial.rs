//! Adversarial negative-verifier tests proving [`verify_share_plan`] rejects
//! every tampered [`SharePlan`] (unpromoted escapes, missing/invalid promotion
//! sites, broken container/closure/control/call propagation, bad summaries,
//! and forged digests).

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ElseArm, FuncId, IntInterval, ModuleBuilder,
    NodeId, ParamSpec, PortOp, PrimOp, PromoteKind, PromoteSite, RegionId, RegionKind, ShareError,
    ShareMode, SharePlan, ShareRoots, ValueId, ZirModule, ZirType, analyze_share,
    verify_share_plan,
};

fn f(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn f_i64() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0i64),
        Int::from(100i64),
    )))
}

fn resign(plan: &mut SharePlan) {
    plan.digest = plan.compute_digest();
}

struct RichFixture {
    module: ZirModule,
    roots: ShareRoots,
    callee_fid: FuncId,
    par_region: RegionId,
    par_node: NodeId,
    tup_elem: ValueId,
    tup_val: ValueId,
    cap_val: ValueId,
    lam_param: ValueId,
    ind_arg: ValueId,
    gamma_out: ValueId,
    theta_next: ValueId,
    direct_arg: ValueId,
    direct_out: ValueId,
    port_read: ValueId,
    port_push_val: ValueId,
    scalar_val: ValueId,
}

fn build_rich_fixture() -> Result<RichFixture, ShareError> {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let tup_ty = ZirType::Tuple(vec![ZirType::Str]);
    let port = interner.intern("ch");
    let err_a = interner.intern("err");
    let st_f = f(ZirType::State(port));

    let (callee_fid, cr, cp) = b
        .begin_function(
            interner.intern("callee"),
            &[ParamSpec::new(f(ZirType::Str))],
            false,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(cr, &[cp[0]])
        .map_err(ShareError::InvalidZir)?;

    let (main_fid, r, p) = b
        .begin_function(
            interner.intern("main"),
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(st_f.clone()),
            ],
            true,
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_entry(main_fid);

    let (_, scalar_val) = b
        .emit_const(r, ConstVal::Int(Int::zero()), f_i64(), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, load_out) = b
        .emit_load_param(r, 0, f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, tup_val) = b
        .emit_prim(r, PrimOp::TupleMake, &[load_out], f(tup_ty), sp)
        .map_err(ShareError::InvalidZir)?;
    let (_, proj_val) = b
        .emit_prim(r, PrimOp::TupleGet(0), &[tup_val], f(ZirType::Str), sp)
        .map_err(ShareError::InvalidZir)?;

    // Lambda capturing `proj_val` and invoked indirectly.
    let (lb, lbp) = b
        .create_region(
            RegionKind::Lambda,
            &[
                ParamSpec::new(f(ZirType::Str)),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(lb, &[lbp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, lam_val) = b
        .emit_lambda(
            r,
            lb,
            1,
            1,
            &[proj_val],
            f(ZirType::Function {
                params: vec![ZirType::Str],
                results: vec![ZirType::Str],
            }),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (par_node, ind_outs) = b
        .emit_apply(
            r,
            ApplyTarget::Indirect,
            &[lam_val, p[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // Gamma forwarding `ind_outs[0]`.
    let (_, pred) = b
        .emit_const(r, ConstVal::Bool(true), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    let (g0, gp0) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g0, &[gp0[0]])
        .map_err(ShareError::InvalidZir)?;
    let (g1, gp1) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(g1, &[gp1[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, g_outs) = b
        .emit_gamma(r, pred, &[ind_outs[0]], &[g0, g1], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;

    // Parallel Theta loop (`tb` in `parallel_regions`).
    let (tb, tbp) = b
        .create_region(RegionKind::ThetaBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    let (_, d_outs) = b
        .emit_apply(
            tb,
            ApplyTarget::Direct(callee_fid),
            &[tbp[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, cont) = b
        .emit_const(tb, ConstVal::Bool(false), f(ZirType::Bool), sp)
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(tb, &[cont, d_outs[0]])
        .map_err(ShareError::InvalidZir)?;
    let (_, t_outs) = b
        .emit_theta(r, tb, &[g_outs[0]], &[f(ZirType::Str)], sp)
        .map_err(ShareError::InvalidZir)?;

    // ElseHandle with arm `#err`.
    let (eb, ebp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(f(ZirType::Str))])
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eb, &[ebp[0]])
        .map_err(ShareError::InvalidZir)?;
    let (eh, ehp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(f(ZirType::Atom(None))),
                ParamSpec::new(f(ZirType::Str)),
            ],
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(eh, &[ehp[1]])
        .map_err(ShareError::InvalidZir)?;
    let (_, eh_outs) = b
        .emit_else_handle(
            r,
            eb,
            &[ElseArm {
                atom: err_a,
                handler: eh,
            }],
            None,
            &[t_outs[0]],
            &[f(ZirType::Str)],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;

    // PortCall::{Read, Push}.
    let (_, r_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Read,
            &[p[1]],
            &[f(ZirType::Str), st_f.clone()],
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    let (_, p_outs) = b
        .emit_port_call(
            r,
            port,
            PortOp::Push,
            &[r_outs[1], eh_outs[0]],
            std::slice::from_ref(&st_f),
            sp,
        )
        .map_err(ShareError::InvalidZir)?;
    b.set_region_results(r, &[r_outs[0], p_outs[0]])
        .map_err(ShareError::InvalidZir)?;

    let module = b.finish();
    let roots = ShareRoots::new()
        .with_parallel_region(tb)
        .with_parallel_node(par_node)
        .with_parallel_func(callee_fid)
        .with_shared_value(p[0]);
    Ok(RichFixture {
        module,
        roots,
        callee_fid,
        par_region: tb,
        par_node,
        tup_elem: load_out,
        tup_val,
        cap_val: proj_val,
        lam_param: lbp[0],
        ind_arg: p[0],
        gamma_out: g_outs[0],
        theta_next: d_outs[0],
        direct_arg: tbp[0],
        direct_out: d_outs[0],
        port_read: r_outs[0],
        port_push_val: eh_outs[0],
        scalar_val,
    })
}

#[test]
fn verifier_rejects_table_size_flag_digest_and_root_tampering() -> Result<(), ShareError> {
    let fx = build_rich_fixture()?;
    let base = analyze_share(&fx.module, &fx.roots)?;
    verify_share_plan(&fx.module, &fx.roots, &base)?;

    // 1. Digest mismatch without re-signing.
    let mut bad_digest = base.clone();
    bad_digest.digest = Digest::ZERO;
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_digest),
        Err(ShareError::DigestMismatch { .. })
    ));

    // 2. Plan size mismatches.
    let mut bad_vals = base.clone();
    bad_vals.value_modes = zed_ds::DenseMap::new();
    resign(&mut bad_vals);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_vals),
        Err(ShareError::PlanSizeMismatch {
            table: "value_modes",
            ..
        })
    ));
    let mut bad_funcs = base.clone();
    bad_funcs.func_summaries = zed_ds::DenseMap::new();
    resign(&mut bad_funcs);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_funcs),
        Err(ShareError::PlanSizeMismatch {
            table: "func_summaries",
            ..
        })
    ));
    let mut bad_regs = base.clone();
    bad_regs.region_parallel = zed_ds::DenseMap::new();
    resign(&mut bad_regs);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_regs),
        Err(ShareError::PlanSizeMismatch {
            table: "region_parallel",
            ..
        })
    ));

    // 3. Flipped `region_parallel` flag.
    let mut bad_rflag = base.clone();
    bad_rflag.region_parallel.insert(fx.par_region, false);
    resign(&mut bad_rflag);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_rflag),
        Err(ShareError::RegionParallelMismatch { .. })
    ));

    // 4. Downgraded root value (`shared_values` / `parallel_nodes`).
    let mut bad_seed = base.clone();
    bad_seed.value_modes.insert(fx.ind_arg, ShareMode::Local);
    resign(&mut bad_seed);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_seed),
        Err(ShareError::UnpromotedEscape { .. })
    ));

    // 5. Downgraded `PortCall::Read` output.
    let mut bad_read = base.clone();
    bad_read.value_modes.insert(fx.port_read, ShareMode::Local);
    resign(&mut bad_read);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_read),
        Err(ShareError::UnpromotedEscape { .. })
    ));

    // 6. Downgraded `PortCall::Push` payload (keeping upstream shared).
    let mut bad_push = base.clone();
    bad_push
        .value_modes
        .insert(fx.port_push_val, ShareMode::Local);
    resign(&mut bad_push);
    assert!(verify_share_plan(&fx.module, &fx.roots, &bad_push).is_err());
    Ok(())
}

#[test]
fn verifier_rejects_container_closure_control_call_summary_and_promote_tampering()
-> Result<(), ShareError> {
    let fx = build_rich_fixture()?;
    let base = analyze_share(&fx.module, &fx.roots)?;

    // 1. Container share mismatch: `tup_val` downgraded to Local while `tup_elem` & `proj_val` stay shared.
    let mut bad_cont = base.clone();
    bad_cont.value_modes.insert(fx.tup_val, ShareMode::Local);
    resign(&mut bad_cont);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_cont),
        Err(ShareError::ContainerShareMismatch { .. })
    ));

    // 2. Closure capture mismatch: `cap_val` downgraded to Local on shared `Lambda`.
    let mut bad_cap = base.clone();
    bad_cap.value_modes.insert(fx.cap_val, ShareMode::Local);
    bad_cap.value_modes.insert(fx.tup_val, ShareMode::Local);
    bad_cap.value_modes.insert(fx.tup_elem, ShareMode::Local);
    resign(&mut bad_cap);
    assert!(verify_share_plan(&fx.module, &fx.roots, &bad_cap).is_err());

    // 3. Closure param/result mismatch on shared `Lambda`.
    let mut bad_lam_p = base.clone();
    bad_lam_p.value_modes.insert(fx.lam_param, ShareMode::Local);
    resign(&mut bad_lam_p);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_lam_p),
        Err(ShareError::ClosureShareMismatch { .. })
    ));

    // 4. Control-flow mismatch on `Gamma` output and `Theta` next value.
    let mut bad_gamma = base.clone();
    bad_gamma.value_modes.insert(fx.gamma_out, ShareMode::Local);
    resign(&mut bad_gamma);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &bad_gamma),
        Err(ShareError::ControlFlowShareMismatch { .. })
    ));
    let mut bad_theta = base.clone();
    bad_theta
        .value_modes
        .insert(fx.theta_next, ShareMode::Local);
    resign(&mut bad_theta);
    assert!(verify_share_plan(&fx.module, &fx.roots, &bad_theta).is_err());

    // 5. Direct-call mismatch on `callee` param/result.
    let mut bad_call = base.clone();
    bad_call.value_modes.insert(fx.direct_arg, ShareMode::Local);
    bad_call.value_modes.insert(fx.direct_out, ShareMode::Local);
    resign(&mut bad_call);
    assert!(verify_share_plan(&fx.module, &fx.roots, &bad_call).is_err());

    // 6. Function summary tampering (`param_modes`, `result_modes`, `may_run_in_parallel`, `call_scc`).
    let orig_sum = base
        .func_summary(fx.callee_fid)
        .expect("callee summary")
        .clone();
    for mut sum in [
        {
            let mut s = orig_sum.clone();
            s.param_modes = vec![ShareMode::Local];
            s
        },
        {
            let mut s = orig_sum.clone();
            s.result_modes = vec![ShareMode::Local];
            s
        },
        {
            let mut s = orig_sum.clone();
            s.may_run_in_parallel = false;
            s
        },
        {
            let mut s = orig_sum.clone();
            s.call_scc = s.call_scc.wrapping_add(1);
            s
        },
    ] {
        let mut bad_sum = base.clone();
        bad_sum.func_summaries.insert(fx.callee_fid, sum.clone());
        resign(&mut bad_sum);
        assert!(matches!(
            verify_share_plan(&fx.module, &fx.roots, &bad_sum),
            Err(ShareError::FuncSummaryMismatch { .. })
        ));
        sum.call_scc = orig_sum.call_scc;
    }

    // 7. Missing required `PromoteSite`: dropping ANY site must fail with `MissingPromoteSite`!
    assert!(base.promote_to_atomic.len() >= 4);
    for drop_idx in 0..base.promote_to_atomic.len() {
        let mut missing = base.clone();
        let removed = missing.promote_to_atomic.remove(drop_idx);
        resign(&mut missing);
        assert_eq!(
            verify_share_plan(&fx.module, &fx.roots, &missing),
            Err(ShareError::MissingPromoteSite { site: removed })
        );
    }

    // 8. Invalid `PromoteSite`: duplicate, unsorted, scalar, out-of-bounds, and spurious extra site.
    let mut dup_site = base.clone();
    dup_site.promote_to_atomic.push(base.promote_to_atomic[0]);
    resign(&mut dup_site);
    assert!(matches!(
        verify_share_plan(&fx.module, &fx.roots, &dup_site),
        Err(ShareError::InvalidPromoteSite { .. })
    ));

    for bad_site in [
        PromoteSite {
            region: RegionId(1),
            node: Some(fx.par_node),
            slot: 99,
            value: fx.scalar_val,
            kind: PromoteKind::ParallelNodeInput,
        },
        PromoteSite {
            region: RegionId(1),
            node: None,
            slot: 99,
            value: ValueId(99_999),
            kind: PromoteKind::ParallelRegionEntry,
        },
        PromoteSite {
            region: RegionId(1),
            node: None,
            slot: 777,
            value: fx.tup_val,
            kind: PromoteKind::ParallelRegionEntry,
        },
    ] {
        let mut tampered = base.clone();
        tampered.promote_to_atomic.push(bad_site);
        tampered.promote_to_atomic.sort_unstable();
        resign(&mut tampered);
        assert!(matches!(
            verify_share_plan(&fx.module, &fx.roots, &tampered),
            Err(ShareError::InvalidPromoteSite { .. })
        ));
    }
    Ok(())
}
