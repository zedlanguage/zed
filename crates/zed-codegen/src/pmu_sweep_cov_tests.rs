//! Targeted unit coverage for `ssa_lower_fuel/cleanup.rs`, `tree_shake_cg.rs`,
//! and `match_plan/range.rs` (`feat/u1-pmu-scaling-sweep`, `0` `unsafe`).

#![forbid(unsafe_code)]

#[path = "pmu_sweep_range_cov_tests.rs"]
mod range_tests;

use std::error::Error;

use cranelift_codegen::ir::{Function, InstBuilder, Type, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_ds::{BitSet, DenseMap};
use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_zir::RegionKind::{GammaBranch, Lambda};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, FuncOutcomeSummary, IntInterval,
    ModuleBuilder, ModuleRcPlan, NodeId, ParamSpec, RegionId, RestitutedCallSite, ShareRoots,
    ValueId, ZirModule, ZirType, analyze_contification, plan_module_rc,
};

use super::{
    emit_apply_early_exit, emit_apply_early_exit_for_atom, emit_cond_dec_rc,
    emit_drop_tail_borrowed_slots, emit_fuel_shadow_drops, emit_fuel_shadow_inc,
    emit_ledger_early_exit, emit_prop_restitute_drops, emit_theta_early_exit, finish_early_exit,
};
use crate::abi_map::{AtomTable, ConstBlobPool, SsaVal, ValRepr, make_sig};
use crate::intrinsics_emit::TierVariantIndex;
use crate::proof_opts::analyze_module_opts;
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_ctrl::ssa_lower_par_bool::ParBoolLowerState;
use crate::ssa_ctrl_branch::FuncValMap;
use crate::ssa_lower::{FuncLowerCtx, LowerModuleCtx};
use crate::ssa_lower_ext::LowerExtState;
use crate::ssa_lower_fuel::ledger::FuelRcLedger;
use crate::ssa_lower_fuel::{ActiveFuelCtx, FuelLimits};
use crate::ssa_share::ShareLowerIndex;
use crate::ssa_slp::ModuleSlpState;
use crate::ssa_vec_backends::BackendKernelBundle;
use crate::tail_call::FuncTailPlan;
use crate::tail_call::tail_borrow::TailBorrowPlan;
use crate::tail_call::tree_shake_cg::{
    PreparedModule, build_param_expectations, compute_func_stack_guards_and_leaves,
    count_contified_per_func, defensive_shake_if_needed, invert_func_remap, plan_apply_verify_rc,
    prepare_module_with_overrides, region_has_non_tail_calls, region_has_non_tail_calls_unopt,
    region_has_non_tail_calls_with_leaves, remap_backend_bundle_opt, remap_jit_overrides,
    remap_share_roots, run_prepare_module, share_roots_has_raw_ids,
};
use crate::tail_lower::{BorrowedLoopSlot, TailLoopState};
use crate::{OptLevel, host_isa};

type TestRes = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bint(lo: i64, hi: i64) -> EdgeFact {
    let iv = IntInterval::closed(Int::from(lo), Int::from(hi));
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(iv))
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_fn1() -> EdgeFact {
    let (params, results) = (vec![ZirType::Int], vec![ZirType::Int]);
    EdgeFact::typed(ZirType::Function { params, results })
}
fn ci(b: &mut ModuleBuilder, r: RegionId, v: i64) -> Result<ValueId, Box<dyn Error>> {
    Ok(b.emit_const(r, ConstVal::Int(Int::from(v)), f_int(), SP)?.1)
}

fn with_cleanup_fl<M: Module>(
    clif: &mut M,
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    rets: &[Type],
    run: impl FnOnce(&mut FuncLowerCtx<'_, '_, M>, Value),
) -> TestRes {
    let opt = analyze_module_opts(zir, rc, false);
    let rt = declare_rt_symbols(clif)?;
    let share = ShareLowerIndex::build(zir, None, false)?;
    let sig = make_sig(clif, &[], rets);
    let mut mctx = LowerModuleCtx {
        zir,
        rc,
        opt: &opt,
        share,
        clif,
        rt,
        atoms: AtomTable::default(),
        atoms_ptr: 0,
        atoms_data: None,
        funcs: DenseMap::new(),
        rest_funcs: FastHashMap::default(),
        lambdas: FastHashMap::default(),
        blobs: ConstBlobPool::default(),
        names: None,
        record_debug: false,
        span_table: vec![],
        debug_funcs: vec![],
        val_uses: crate::proof_opts::count_value_uses(zir),
        clif_dump: None,
        inspect_capture: None,
        tail_calls_lowered: 0,
        loop_gen_thetas_lowered: 0,
        linalg_kernels_lowered: 0,
        val_map_scratch: FuncValMap::with_len(zir.values.len()),
        ext: LowerExtState::default(),
        par_bool: ParBoolLowerState::default(),
        slp: ModuleSlpState::new(zir, false, None),
        wavefront_2d_families: FastHashMap::default(),
        ct_rc_scopes: crate::ssa_flat_mut::CtRcScopeIndex::default(),
    };
    let (mut func, mut fb_ctx) = (Function::new(), FunctionBuilderContext::new());
    func.signature = sig;
    let mut builder = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ctx_val = builder.ins().iconst(types::I64, 0);
    let cond = builder.ins().iconst(types::I8, 1);
    let mut fl = FuncLowerCtx {
        mctx: &mut mctx,
        builder,
        ctx_val,
        val_map: FuncValMap::with_len(zir.values.len()),
        tail_loop: None,
        restitute_mask: None,
        rc_ledger: FuelRcLedger::new(true),
    };
    run(&mut fl, cond);
    fl.builder.finalize(fl.mctx.clif.target_config());
    Ok(())
}

fn br_term<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    c: Value,
    f: impl FnOnce(&mut FuncLowerCtx<'_, '_, M>),
) {
    let (r_blk, n_blk) = (fl.builder.create_block(), fl.builder.create_block());
    fl.builder.ins().brif(c, r_blk, &[], n_blk, &[]);
    fl.builder.switch_to_block(r_blk);
    fl.builder.seal_block(r_blk);
    f(fl);
    fl.builder.switch_to_block(n_blk);
    fl.builder.seal_block(n_blk);
}

struct FuelFix {
    fid: FuncId,
    cfid: FuncId,
    fbody: RegionId,
    nid: NodeId,
    ps: Vec<ValueId>,
    tag: SymId,
}

fn exercise_cleanup<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, c: Value, fx: &FuelFix) {
    let v64 = fl.builder.ins().iconst(types::I64, 9);
    let pmask = fl.builder.ins().iconst(types::I64, 3);
    let flag = fl.builder.ins().iconst(types::I8, 1);
    let (w, iv) = (SsaVal::Word(v64, v64), SsaVal::I64(v64));
    fl.set_val(fx.ps[0], w);
    fl.set_val(fx.ps[1], iv);
    fl.restitute_mask = Some(pmask);
    fl.rc_ledger.track_owned_word(w);
    let mk_slot = |param_idx, param_vid| BorrowedLoopSlot {
        param_idx,
        param_vid,
        owned_flag: flag,
    };
    fl.tail_loop = Some(TailLoopState {
        body_rid: fx.fbody,
        header_blk: None,
        param_reprs: vec![ValRepr::BoxedWord; 3],
        carried_indices: vec![],
        borrowed_slots: vec![mk_slot(0, fx.ps[0]), mk_slot(2, fx.ps[2])],
        needs_stack_guard: true,
        lambda_clo: None,
        plan: FuncTailPlan::default(),
        cleanup_stack: vec![],
    });
    emit_fuel_shadow_inc(fl, &fx.ps, pmask, 0b011);
    emit_fuel_shadow_drops(fl, fx.fbody, pmask, 0b111);
    emit_fuel_shadow_drops(fl, RegionId(99_999), pmask, 1);
    emit_cond_dec_rc(fl, flag, fx.ps[0], w);
    emit_drop_tail_borrowed_slots(fl);
    emit_prop_restitute_drops(fl, fx.nid, pmask, 0, 1);
    emit_ledger_early_exit(fl, None);
    let mk_af = |func_id, needs_stack_guard, fuel_shadow_mask| ActiveFuelCtx {
        func_id,
        fuel_ptr: v64,
        needs_stack_guard,
        fuel_shadow_mask,
    };
    fl.mctx.ext.active_fuel = Some(mk_af(FuncId(999), false, 0));
    emit_ledger_early_exit(fl, None);
    fl.mctx.ext.active_fuel = Some(mk_af(fx.fid, true, 1));
    br_term(fl, c, |fl| {
        emit_theta_early_exit(fl, fx.fbody, &[fx.ps[0], fx.ps[1]], &[w, iv]);
    });
    br_term(fl, c, |fl| emit_apply_early_exit(fl, fx.nid, false, None));
    br_term(fl, c, |fl| emit_apply_early_exit(fl, fx.nid, true, None));
    br_term(fl, c, |fl| {
        emit_apply_early_exit(fl, fx.nid, true, Some(fx.cfid));
    });
    br_term(fl, c, |fl| {
        emit_apply_early_exit_for_atom(fl, fx.nid, fx.cfid, fx.tag);
    });
    br_term(fl, c, |fl| {
        emit_apply_early_exit_for_atom(fl, NodeId(999), FuncId(999), fx.tag);
    });
    let drops = [(fx.ps[0], 2), (fx.ps[2], 1)];
    let skip = [(fx.ps[0], 0), (fx.ps[0], 64), (fx.ps[2], 0)];
    br_term(fl, c, |fl| {
        finish_early_exit(fl, fx.fbody, false, &drops, &skip, Some((fx.nid, 0, 1)));
    });
    fl.builder.ins().return_(&[v64, v64]);
}

#[test]
fn fuel_cleanup_direct_early_exit_extra_words_guarded_and_prop_drops() -> TestRes {
    let mut b = ModuleBuilder::new();
    let cp_sp = [ParamSpec::new(f_arr()), ParamSpec::new(f_int())];
    let (cfid, cbody, cps) = b.begin_function(SymId(20), &cp_sp, false, SP)?;
    b.set_region_results(cbody, &[cps[0]])?;
    let fp_sp = [
        ParamSpec::new(f_arr()),
        ParamSpec::new(f_int()),
        ParamSpec::new(f_arr()),
    ];
    let (fid, fbody, ps) = b.begin_function(SymId(21), &fp_sp, true, SP)?;
    b.set_entry(fid);
    let (nid, outs) = b.emit_apply(
        fbody,
        ApplyTarget::Direct(cfid),
        &[ps[0], ps[1]],
        &[f_arr()],
        SP,
    )?;
    b.set_region_results(fbody, &[outs[0]])?;
    let zir = b.finish();
    let mut rc = plan_module_rc(&zir)?;
    let tag = SymId(AtomTable::default().fuel_exhausted);
    let mut bs = BitSet::with_capacity(2);
    bs.insert(0);
    let mut sum = FuncOutcomeSummary::default();
    sum.possible_atoms.insert(tag);
    sum.untouched_by_tag.insert(tag, bs);
    rc.outcomes.funcs.insert(cfid, sum);
    let site = RestitutedCallSite {
        slot_mask: 1,
        tags: vec![tag],
        unhandled_drops: vec![],
    };
    rc.restituted_calls.insert(nid, site);
    rc.callee_restitute.guarded_drops.insert((fbody, ps[0]), 0);
    rc.callee_restitute.propagated_calls.insert((nid, 0), 0);
    rc.callee_restitute.propagated_calls.insert((nid, 1), 1);
    let fx = FuelFix {
        fid,
        cfid,
        fbody,
        nid,
        ps,
        tag,
    };

    let ob = ObjectBuilder::new(
        host_isa(OptLevel::Fast)?,
        "pmu_cln",
        default_libcall_names(),
    )?;
    let (mut obj, r2) = (ObjectModule::new(ob), [types::I64, types::I64]);
    with_cleanup_fl(&mut obj, &zir, &rc, &r2, |fl, c| {
        exercise_cleanup(fl, c, &fx);
    })?;
    with_cleanup_fl(&mut obj, &zir, &rc, &[], |fl, _| {
        finish_early_exit(fl, RegionId(99_999), false, &[], &[], None);
    })?;
    let mut jit = JITModule::new(JITBuilder::with_isa(
        host_isa(OptLevel::Fast)?,
        default_libcall_names(),
    ));
    with_cleanup_fl(&mut jit, &zir, &rc, &r2, |fl, c| {
        exercise_cleanup(fl, c, &fx);
    })
}

#[test]
fn tree_shake_cg_overrides_contify_prepared_and_call_scan_closure() -> TestRes {
    let mut b = ModuleBuilder::new();
    let (_, dr, _) = b.begin_function(SymId(30), &[], false, SP)?;
    let dc = ci(&mut b, dr, 0)?;
    b.set_region_results(dr, &[dc])?;
    let (bi, ep_sp) = (
        f_bint(0, 10),
        [ParamSpec::new(f_bint(0, 10)), ParamSpec::new(f_arr())],
    );
    let (ef, er, eps) = b.begin_function(SymId(31), &ep_sp, true, SP)?;
    b.set_entry(ef);
    let (lam_r, lps) = b.create_region(Lambda, &[ParamSpec::new(bi.clone())])?;
    b.set_region_results(lam_r, &[lps[0]])?;
    let (_, clo) = b.emit_lambda(er, lam_r, 1, 1, &[], f_fn1(), SP)?;
    let (_, out) = b.emit_apply(er, ApplyTarget::Indirect, &[clo, eps[0]], &[bi], SP)?;
    b.set_region_results(er, &[out[0]])?;
    let z = b.finish();
    let (rc, cp) = (plan_module_rc(&z)?, analyze_contification(&z)?);
    assert_eq!(count_contified_per_func(&z, &cp), vec![0, 1]);

    let pm = run_prepare_module(&z, &rc, false)?;
    assert!(matches!(pm, PreparedModule::Owned { .. }) && pm.shake_remap().is_none());
    let (cs, c_ef, c_oob) = (
        pm.contify_stats().lambdas_contified,
        pm.contified_for_func(ef),
        pm.contified_for_func(FuncId(99)),
    );
    assert_eq!((cs, c_ef, c_oob), (1, 1, 0));

    let (f_ne, f_em) = (FuelLimits::new().with_limit(ef, 7), FuelLimits::new());
    let mut sr_f = ShareRoots::new();
    sr_f.parallel_funcs.extend([FuncId(0), ef]);
    let pc = prepare_module_with_overrides(&z, &rc, Some(&sr_f), Some(&f_ne), 1)?;
    assert_eq!(
        (pc.zir().funcs.len(), pc.rc().func_param_modes.len()),
        (1, 1)
    );
    let lim0 = pc.fuel(Some(&f_ne)).and_then(|f| f.limit_of(FuncId(0)));
    assert_eq!(lim0, Some(7));
    assert!(
        pc.share(Some(&sr_f))
            .is_some_and(|s| s.parallel_funcs.contains(&FuncId(0)))
    );

    let remap = [None, Some(FuncId(0))];
    let r_none = remap_jit_overrides(None, Some(&f_ne), Some(&sr_f));
    let r_emp = remap_jit_overrides(Some(&remap), Some(&f_em), None);
    assert_eq!((r_none, r_emp), ((None, None), (None, None)));
    assert!(
        remap_share_roots(&sr_f, &remap)
            .parallel_funcs
            .contains(&FuncId(0))
    );
    let inv = invert_func_remap(&[None, Some(FuncId(0)), Some(FuncId(9))], 1);
    assert_eq!(inv, vec![FuncId(1)]);

    let (mut sr_r, mut sr_n, mut sr_v) = (ShareRoots::new(), ShareRoots::new(), ShareRoots::new());
    sr_r.parallel_regions.insert(er);
    sr_n.parallel_nodes.insert(NodeId(0));
    sr_v.shared_values.insert(eps[0]);
    assert!(share_roots_has_raw_ids(&sr_r) && share_roots_has_raw_ids(&sr_n));
    assert!(share_roots_has_raw_ids(&sr_v) && !share_roots_has_raw_ids(&sr_f));
    assert!(remap_backend_bundle_opt(None, None).is_none());
    assert!(remap_backend_bundle_opt(Some(&remap), None).is_none());
    let mut bkb = BackendKernelBundle::default();
    bkb.polymorphic_funcs.extend([FuncId(0), ef]);
    let rem_bkb = remap_backend_bundle_opt(Some(&remap), Some(&bkb));
    assert_eq!(rem_bkb.map(|x| x.polymorphic_funcs.len()), Some(1));
    let opt = analyze_module_opts(&z, &rc, true);
    assert_eq!(build_param_expectations(&z, &opt, er).len(), 2);
    assert!(build_param_expectations(&z, &opt, RegionId(999)).is_empty());
    exercise_borrowed_shaken_and_call_scan(&sr_r, &f_em)
}

fn exercise_borrowed_shaken_and_call_scan(sr_r: &ShareRoots, f_em: &FuelLimits) -> TestRes {
    let mut b2 = ModuleBuilder::new();
    let (f_esc, r_esc, _) = b2.begin_function(SymId(40), &[], true, SP)?;
    let (lr2, lp2) = b2.create_region(Lambda, &[ParamSpec::new(f_int())])?;
    b2.set_region_results(lr2, &[lp2[0]])?;
    let (_, esc_clo) = b2.emit_lambda(r_esc, lr2, 1, 1, &[], f_fn1(), SP)?;
    b2.set_region_results(r_esc, &[esc_clo])?;
    let mut m_esc = b2.finish();
    let rc_esc = plan_apply_verify_rc(&mut m_esc)?;
    assert!(defensive_shake_if_needed(&m_esc)?.is_none());
    let pm_b = run_prepare_module(&m_esc, &rc_esc, true)?;
    assert!(matches!(pm_b, PreparedModule::Borrowed { .. }) && !pm_b.rc().regions.is_empty());
    assert_eq!(
        (pm_b.contified_for_func(f_esc), pm_b.zir().funcs.len()),
        (0, 1)
    );
    let pc_b = prepare_module_with_overrides(&m_esc, &rc_esc, Some(sr_r), Some(f_em), 0)?;
    assert!(pc_b.zir().funcs.len() == 1 && pc_b.fuel(None).is_none() && pc_b.share(None).is_none());

    let mut m_nr = m_esc.clone();
    if let Some(fd) = m_nr.funcs.get_mut(f_esc) {
        fd.exported = false;
    }
    assert!(defensive_shake_if_needed(&m_nr)?.is_none());

    let mut b3 = ModuleBuilder::new();
    let (_, d3, _) = b3.begin_function(SymId(41), &[], false, SP)?;
    let cd3 = ci(&mut b3, d3, 1)?;
    b3.set_region_results(d3, &[cd3])?;
    let (e3, r3, _) = b3.begin_function(SymId(42), &[], true, SP)?;
    b3.set_entry(e3);
    let (_, bt3) = b3.emit_const(r3, ConstVal::Bool(true), f_bool(), SP)?;
    let (gb3a, _) = b3.create_region(GammaBranch, &[])?;
    let cg3a = ci(&mut b3, gb3a, 2)?;
    b3.set_region_results(gb3a, &[cg3a])?;
    let (gb3b, _) = b3.create_region(GammaBranch, &[])?;
    let cg3b = ci(&mut b3, gb3b, 3)?;
    b3.set_region_results(gb3b, &[cg3b])?;
    let (_, g3) = b3.emit_gamma(r3, bt3, &[], &[gb3a, gb3b], &[f_int()], SP)?;
    b3.set_region_results(r3, &[g3[0]])?;
    let m3 = b3.finish();
    let rc3 = plan_module_rc(&m3)?;
    assert!(run_prepare_module(&m3, &rc3, true)?.shake_remap().is_some());

    let mut m3_dup = m3.clone();
    for rid_slot in &mut m3_dup.region_lists {
        if *rid_slot == gb3b {
            *rid_slot = gb3a;
        }
    }
    let tb = TailBorrowPlan::default();
    let gl = compute_func_stack_guards_and_leaves(&m3_dup, &rc3, &tb, Some(&[]));
    assert_eq!(gl, (vec![false; 2], vec![true; 2]));
    let (opt3, isa) = (
        analyze_module_opts(&m3_dup, &rc3, false),
        host_isa(OptLevel::Fast)?,
    );
    let (ti, tp) = (TierVariantIndex::default(), FuncTailPlan::default());
    let nctx = (&opt3, &*isa, &ti, Some(e3));
    assert!(!region_has_non_tail_calls(&m3_dup, nctx, r3, &tp));
    assert!(!region_has_non_tail_calls_with_leaves(
        &m3_dup, nctx, r3, &tp, &[true; 2]
    ));
    assert!(!region_has_non_tail_calls_unopt(&m3_dup, r3, &tp));
    Ok(())
}
