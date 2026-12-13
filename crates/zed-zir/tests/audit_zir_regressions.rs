//! Regression tests for confirmed `zed-zir` audit findings covering:
//! Perceus RC planning & verification, share analysis, port `mustConsume`
//! linearity, TRMC single-pass value-hole verification, text codec wide-int
//! round-trip, and `ParFork`/`DagSchedule` validation.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::rc_verify::verify_rc_balance;
use zed_zir::validate::{MustConsumeSpec, validate_must_consume};
use zed_zir::{
    ApplyTarget, ConstVal, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, DdgEdgeRank,
    EdgeFact, EmptyLevelPolicy, ForkMode, JoinMode, LineageTransform, ModuleBuilder, NodeRemapInfo,
    OwnershipMode, ParForkEmitSpec, ParamSpec, PrimOp, RcOp, RegionId, RegionKind, RemapMoveKind,
    RestitutedCallSite, ReuseLayout, ReuseLoopPlan, ReuseLoopStats, ShareMode, ShareRoots,
    TrmcHoleOp, TrmcLoweredFunc, ValueDdgRank, VersionRank, WorkQuantum,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, analyze_share, compute_reuse_loop_digest, decode_text,
    encode_text, plan_module_rc, plan_reuse_loop, validate_module, verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

/// Bug Z1: `RegionUseIndex::build` omits `NodeKind::LoadParam { index }` implicit
/// uses, causing `plan_module_rc` to emit a UAF (`Dup` after move/free) when
/// `LoadParam` reads `x` between `ArrayPop(x)` and `Gamma(is_empty)`.
#[test]
fn rc_planner_load_param_between_source_and_gamma_no_uaf() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("pop_with_load_param");
    let empty_sym = interner.intern("empty");
    let syn = Span::synthetic();

    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_ty.clone());
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let pop_ty = ZirType::Union(vec![
        ZirType::Tuple(vec![arr_ty, ZirType::Int]),
        ZirType::Atom(Some(empty_sym)),
    ]);
    let pop_f = EdgeFact::typed(pop_ty);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f_sym, &[ParamSpec::new(arr_f.clone())], true, syn)?;
    b.set_entry(fid);
    let x = p0[0];

    let (_, res) = b.emit_prim(r0, PrimOp::ArrayPop, &[x], pop_f, syn)?;
    let (_, y) = b.emit_load_param(r0, 0, arr_f.clone(), syn)?;
    let (_, is_empty) = b.emit_prim(r0, PrimOp::AtomIs(empty_sym), &[res], bool_f, syn)?;

    let (br_false, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_false, &[y])?;
    let (br_true, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br_true, &[x])?;

    let (_, g_out) = b.emit_gamma(
        r0,
        is_empty,
        &[],
        &[br_false, br_true],
        std::slice::from_ref(&arr_f),
        syn,
    )?;
    b.set_region_results(r0, &[g_out[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    let plan = plan_module_rc(&module)?;
    verify_rc_balance(&module, &plan)?;
    Ok(())
}

/// Bug Z2: `rc_verify` must reject multi-slot forwarded `Gamma(is_empty, x, x)`
/// restitution where `other_br` reads the second alias slot `params[1]` (UAF).
#[test]
fn rc_verify_rejects_multi_slot_forwarded_gamma_restitute() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("multi_slot_restitute");
    let empty_sym = interner.intern("empty");
    let syn = Span::synthetic();

    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_ty.clone());
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let pop_ty = ZirType::Union(vec![
        ZirType::Tuple(vec![arr_ty, ZirType::Int]),
        ZirType::Atom(Some(empty_sym)),
    ]);
    let pop_f = EdgeFact::typed(pop_ty);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f_sym, &[ParamSpec::new(arr_f.clone())], true, syn)?;
    b.set_entry(fid);
    let x = p0[0];

    let (n_pop, res) = b.emit_prim(r0, PrimOp::ArrayPop, &[x], pop_f, syn)?;
    let (n_tag, is_empty) = b.emit_prim(r0, PrimOp::AtomIs(empty_sym), &[res], bool_f, syn)?;

    let (br_false, bf_p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(br_false, &[bf_p[1]])?;

    let (br_true, bt_p) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    b.set_region_results(br_true, &[bt_p[0]])?;

    let (n_gamma, g_out) = b.emit_gamma(
        r0,
        is_empty,
        &[x, x],
        &[br_false, br_true],
        std::slice::from_ref(&arr_f),
        syn,
    )?;
    b.set_region_results(r0, &[g_out[0]])?;

    let module = b.finish();
    validate_module(&module)?;

    // Start from a valid plan and corrupt it into the multi-slot UAF restitution.
    let mut plan = plan_module_rc(&module)?;
    if let Some(op) = plan.node_ops.get_mut(n_pop) {
        op.pre.clear();
        op.post.clear();
        op.input_modes = vec![OwnershipMode::Owned];
    }
    if let Some(op) = plan.node_ops.get_mut(n_tag) {
        op.pre.clear();
        op.post = vec![RcOp::Drop(res)];
        op.input_modes = vec![OwnershipMode::Borrowed];
    }
    if let Some(op) = plan.node_ops.get_mut(n_gamma) {
        op.pre.clear();
        op.post.clear();
        op.input_modes = vec![
            OwnershipMode::Borrowed,
            OwnershipMode::Borrowed,
            OwnershipMode::Borrowed,
        ];
    }
    if let Some(rp) = plan.regions.get_mut(r0) {
        rp.node_order = vec![n_pop, n_tag, n_gamma];
        rp.param_modes = vec![OwnershipMode::Owned];
        rp.entry_ops.clear();
        rp.exit_ops.clear();
    }
    if let Some(rp) = plan.regions.get_mut(br_false) {
        rp.param_modes = vec![OwnershipMode::Borrowed, OwnershipMode::Borrowed];
        rp.entry_ops.clear();
        rp.exit_ops = vec![RcOp::Dup(bf_p[1])];
    }
    if let Some(rp) = plan.regions.get_mut(br_true) {
        rp.param_modes = vec![OwnershipMode::Borrowed, OwnershipMode::Borrowed];
        rp.entry_ops = vec![RcOp::Restitute {
            value: bt_p[0],
            source_node: n_pop,
            tag: empty_sym,
        }];
        rp.exit_ops.clear();
    }
    if let Some(fm) = plan.func_param_modes.get_mut(fid) {
        *fm = vec![OwnershipMode::Owned];
    }
    plan.moved_outer.clear();
    plan.restituted_calls.clear();
    plan.restituted_calls.insert(
        n_pop,
        RestitutedCallSite {
            slot_mask: 1,
            tags: vec![empty_sym],
            unhandled_drops: vec![],
        },
    );

    assert!(
        verify_rc_balance(&module, &plan).is_err(),
        "rc_verify must reject multi-slot forwarded Gamma restitution UAF"
    );
    Ok(())
}

/// Bug Z3: `rc_verify` must reject two separate `Gamma` nodes in the same region
/// both restituting the exact same `(source_node, slot)`.
#[test]
fn rc_verify_rejects_duplicate_gamma_restitution_of_same_source_slot() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("double_gamma_restitute");
    let empty_sym = interner.intern("empty");
    let syn = Span::synthetic();

    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_ty.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let pop_ty = ZirType::Union(vec![
        ZirType::Tuple(vec![arr_ty, ZirType::Int]),
        ZirType::Atom(Some(empty_sym)),
    ]);
    let pop_f = EdgeFact::typed(pop_ty);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f_sym, &[ParamSpec::new(arr_f.clone())], true, syn)?;
    b.set_entry(fid);
    let x = p0[0];

    let (n_pop, res) = b.emit_prim(r0, PrimOp::ArrayPop, &[x], pop_f, syn)?;
    let (n_tag, is_empty) = b.emit_prim(r0, PrimOp::AtomIs(empty_sym), &[res], bool_f, syn)?;

    let (g1_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_const(g1_f, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    b.set_region_results(g1_f, &[c0])?;
    let (g1_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(g1_t, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    b.set_region_results(g1_t, &[c1])?;
    let (n_g1, g1_out) = b.emit_gamma(
        r0,
        is_empty,
        &[],
        &[g1_f, g1_t],
        std::slice::from_ref(&int_f),
        syn,
    )?;

    let (g2_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, fresh) = b.emit_prim(g2_f, PrimOp::ArrayMake, &[], arr_f.clone(), syn)?;
    b.set_region_results(g2_f, &[fresh])?;
    let (g2_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2_t, &[x])?;
    let (n_g2, g2_out) = b.emit_gamma(
        r0,
        is_empty,
        &[],
        &[g2_f, g2_t],
        std::slice::from_ref(&arr_f),
        syn,
    )?;
    b.set_region_results(r0, &[g2_out[0]])?;

    let module = b.finish();
    validate_module(&module)?;

    let mut plan = plan_module_rc(&module)?;
    if let Some(op) = plan.node_ops.get_mut(n_pop) {
        op.pre.clear();
        op.post.clear();
        op.input_modes = vec![OwnershipMode::Owned];
    }
    if let Some(op) = plan.node_ops.get_mut(n_tag) {
        op.pre.clear();
        op.post = vec![RcOp::Drop(res)];
        op.input_modes = vec![OwnershipMode::Borrowed];
    }
    if let Some(op) = plan.node_ops.get_mut(n_g1) {
        op.pre.clear();
        op.post = vec![RcOp::Drop(g1_out[0])];
        op.input_modes = vec![OwnershipMode::Borrowed];
    }
    if let Some(op) = plan.node_ops.get_mut(n_g2) {
        op.pre.clear();
        op.post.clear();
        op.input_modes = vec![OwnershipMode::Borrowed];
    }
    if let Some(rp) = plan.regions.get_mut(r0) {
        rp.node_order = vec![n_pop, n_tag, n_g1, n_g2];
        rp.param_modes = vec![OwnershipMode::Owned];
        rp.entry_ops.clear();
        rp.exit_ops.clear();
    }
    for rid in [g1_f, g2_f] {
        if let Some(rp) = plan.regions.get_mut(rid) {
            rp.entry_ops.clear();
            rp.exit_ops.clear();
        }
    }
    if let Some(rp) = plan.regions.get_mut(g1_t) {
        rp.entry_ops = vec![
            RcOp::Restitute {
                value: x,
                source_node: n_pop,
                tag: empty_sym,
            },
            RcOp::Drop(x),
        ];
        rp.exit_ops.clear();
    }
    if let Some(rp) = plan.regions.get_mut(g2_t) {
        rp.entry_ops = vec![RcOp::Restitute {
            value: x,
            source_node: n_pop,
            tag: empty_sym,
        }];
        rp.exit_ops.clear();
    }
    if let Some(fm) = plan.func_param_modes.get_mut(fid) {
        *fm = vec![OwnershipMode::Owned];
    }
    plan.moved_outer.clear();
    plan.restituted_calls.clear();
    plan.restituted_calls.insert(
        n_pop,
        RestitutedCallSite {
            slot_mask: 1,
            tags: vec![empty_sym],
            unhandled_drops: vec![],
        },
    );

    let vres = verify_rc_balance(&module, &plan);
    assert!(
        vres.is_err(),
        "rc_verify must reject two Gamma nodes restituting the same (source_node, slot): got {vres:?}"
    );
    Ok(())
}

/// Bug Z4: `ParFork(JoinMode::SpeculativeSelect)` condition branch result
/// (`cond_br.results[0]`) carrying a payload atom must be `MaybeShared` when
/// the fork is parallel.
#[test]
fn share_speculative_select_cond_branch_payload_atom_is_maybe_shared() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("spec_select_share");
    let err_sym = interner.intern("err");
    let syn = Span::synthetic();

    let int_f = EdgeFact::typed(ZirType::Int);
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int]));
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(f_sym, &[], true, syn)?;
    b.set_entry(fid);

    let (cond_br, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c1) = b.emit_const(cond_br, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, payload) = b.emit_prim(cond_br, PrimOp::TupleMake, &[c1], tup_f, syn)?;
    let (_, err_val) = b.emit_prim(cond_br, PrimOp::AtomWrap(err_sym), &[payload], atom_f, syn)?;
    b.set_region_results(cond_br, &[err_val])?;

    let (arm0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, a0) = b.emit_const(arm0, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    b.set_region_results(arm0, &[a0])?;

    let (arm1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, a1) = b.emit_const(arm1, ConstVal::Int(Int::from(20)), int_f, syn)?;
    b.set_region_results(arm1, &[a1])?;

    let (_, out) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::SpeculativeSelect,
            fork_mode: ForkMode::Always,
            spec_arm_mask: 0b01,
            guard: None,
            forwarded_inputs: &[],
            branches: &[cond_br, arm0, arm1],
            out_facts: std::slice::from_ref(&unk_f),
            branch_quanta: vec![WorkQuantum::ZERO; 3],
            spec_mem_headroom_pct: 50,
            cryptosafe: false,
        },
        syn,
    )?;
    b.set_region_results(r0, &[out[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    let facts = analyze_share(&module, &ShareRoots::default())?;
    assert_eq!(facts.value_mode(err_val), ShareMode::MaybeShared);
    assert_eq!(facts.value_mode(payload), ShareMode::MaybeShared);
    Ok(())
}

/// Bug Z5: `ShareRoots::parallel_nodes` containing a `NodeKind::Lambda` must
/// propagate parallel-region status into `body` so direct callees inside `body`
/// have `may_run_in_parallel == true`.
#[test]
fn share_parallel_lambda_root_marks_direct_callee_parallel() -> TestRes {
    let mut interner = Interner::new();
    let helper_sym = interner.intern("helper");
    let main_sym = interner.intern("main");
    let syn = Span::synthetic();

    let tup_ty = ZirType::Tuple(vec![ZirType::Int]);
    let tup_f = EdgeFact::typed(tup_ty.clone());
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![tup_ty.clone()],
        results: vec![tup_ty],
    });

    let mut b = ModuleBuilder::new();
    let (f_helper, r_helper, p_helper) =
        b.begin_function(helper_sym, &[ParamSpec::new(tup_f.clone())], false, syn)?;
    b.set_region_results(r_helper, &[p_helper[0]])?;

    let (f_main, r_main, _) = b.begin_function(main_sym, &[], true, syn)?;
    b.set_entry(f_main);

    let (lam_body, lam_p) =
        b.create_region(RegionKind::Lambda, &[ParamSpec::new(tup_f.clone())])?;
    let (_, call_out) = b.emit_apply(
        lam_body,
        ApplyTarget::Direct(f_helper),
        &[lam_p[0]],
        std::slice::from_ref(&tup_f),
        syn,
    )?;
    b.set_region_results(lam_body, &[call_out[0]])?;
    let (lam_nid, lam_val) = b.emit_lambda(r_main, lam_body, 1, 1, &[], fn_f, syn)?;
    b.set_region_results(r_main, &[lam_val])?;

    let module = b.finish();
    validate_module(&module)?;
    let roots = ShareRoots {
        parallel_nodes: BTreeSet::from([lam_nid]),
        ..ShareRoots::default()
    };
    let facts = analyze_share(&module, &roots)?;
    assert!(
        facts
            .func_summary(f_helper)
            .is_some_and(|s| s.may_run_in_parallel),
        "direct callee inside parallel Lambda root must be marked may_run_in_parallel"
    );
    Ok(())
}

/// Bug Z6: `atom_bubble_guarded_val` must reject negated predicates (`Not(IsAnyAtom(tok))`)
/// and multi-output `brs[1]` (`results.len() > 1`) in `validate_must_consume`.
#[test]
fn must_consume_rejects_negated_atom_guard_and_multi_output_br1() -> TestRes {
    let mut interner = Interner::new();
    let res_tag = interner.intern("TxToken");
    let cons_sym = interner.intern("commit_tx");
    let main_sym = interner.intern("main");
    let syn = Span::synthetic();

    let tok_f = EdgeFact::typed(ZirType::State(res_tag));
    let unit_f = EdgeFact::typed(ZirType::Unit);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    // Case A: cond = Not(IsAnyAtom(tok)), br0 consumes tok, br1 returns [tok], out dropped.
    let mut b = ModuleBuilder::new();
    let (f_cons, r_cons, _) =
        b.begin_function(cons_sym, &[ParamSpec::new(unk_f.clone())], false, syn)?;
    let (_, u_cons) = b.emit_const(r_cons, ConstVal::Unit, unit_f.clone(), syn)?;
    b.set_region_results(r_cons, &[u_cons])?;

    let (f_main, r_main, p_main) =
        b.begin_function(main_sym, &[ParamSpec::new(tok_f.clone())], true, syn)?;
    b.set_entry(f_main);
    let tok = p_main[0];
    let (_, is_a) = b.emit_prim(r_main, PrimOp::IsAnyAtom, &[tok], bool_f.clone(), syn)?;
    let (_, neg_cond) = b.emit_prim(r_main, PrimOp::Not, &[is_a], bool_f.clone(), syn)?;

    let (br0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_out) = b.emit_apply(
        br0,
        ApplyTarget::Direct(f_cons),
        &[tok],
        std::slice::from_ref(&unit_f),
        syn,
    )?;
    b.set_region_results(br0, &[c_out[0]])?;

    let (br1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(br1, &[tok])?;

    let (_, _g_out) = b.emit_gamma(
        r_main,
        neg_cond,
        &[],
        &[br0, br1],
        std::slice::from_ref(&unk_f),
        syn,
    )?;
    let (_, u_end) = b.emit_const(r_main, ConstVal::Unit, unit_f.clone(), syn)?;
    b.set_region_results(r_main, &[u_end])?;

    let m_neg = b.finish();
    let spec = MustConsumeSpec {
        resource_tag: res_tag,
        consumers: vec![cons_sym],
        else_msg: "uncommitted tx".to_owned(),
        on_abort: None,
    };
    assert!(
        validate_must_consume(&m_neg, std::slice::from_ref(&spec)).is_err(),
        "Not(IsAnyAtom(tok)) must not bypass validate_must_consume"
    );

    // Case B: 2-output Gamma with positive IsAnyAtom(err_val), br0=[tok, ()], br1=[err_val, tok].
    let mut b2 = ModuleBuilder::new();
    let (f_cons2, r_cons2, _) =
        b2.begin_function(cons_sym, &[ParamSpec::new(unk_f.clone())], false, syn)?;
    let (_, uc2) = b2.emit_const(r_cons2, ConstVal::Unit, unit_f.clone(), syn)?;
    b2.set_region_results(r_cons2, &[uc2])?;

    let (f_main2, r_main2, p_main2) = b2.begin_function(
        main_sym,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(tok_f)],
        true,
        syn,
    )?;
    b2.set_entry(f_main2);
    let err_val = p_main2[0];
    let tok2 = p_main2[1];
    let (_, is_err) = b2.emit_prim(r_main2, PrimOp::IsAnyAtom, &[err_val], bool_f, syn)?;

    let (b2_0, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, u_b0) = b2.emit_const(b2_0, ConstVal::Unit, unit_f.clone(), syn)?;
    b2.set_region_results(b2_0, &[tok2, u_b0])?;

    let (b2_1, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(b2_1, &[err_val, tok2])?;

    let (_, g2_out) = b2.emit_gamma(
        r_main2,
        is_err,
        &[],
        &[b2_0, b2_1],
        &[unk_f.clone(), unk_f],
        syn,
    )?;
    let (_, end2) = b2.emit_apply(
        r_main2,
        ApplyTarget::Direct(f_cons2),
        &[g2_out[0]],
        std::slice::from_ref(&unit_f),
        syn,
    )?;
    b2.set_region_results(r_main2, &[end2[0]])?;

    let m_multi = b2.finish();
    assert!(
        validate_must_consume(&m_multi, &[spec]).is_err(),
        "multi-output Gamma br1 must not bypass slot agreement"
    );
    Ok(())
}

/// Bug Z7: `check_theta` in `validate_must_consume` must reject a `mustConsume`
/// token leaked into `breg.results[0]` (the loop continuation condition slot).
#[test]
fn must_consume_rejects_token_leaked_in_theta_condition_result() -> TestRes {
    let mut interner = Interner::new();
    let res_tag = interner.intern("TxToken");
    let prod_sym = interner.intern("begin_tx");
    let cons_sym = interner.intern("commit_tx");
    let main_sym = interner.intern("main");
    let syn = Span::synthetic();

    let tok_f = EdgeFact::typed(ZirType::State(res_tag));
    let unit_f = EdgeFact::typed(ZirType::Unit);

    let mut b = ModuleBuilder::new();
    let (f_prod, r_prod, _) = b.begin_function(prod_sym, &[], false, syn)?;
    let (_, dt) = b.emit_const(r_prod, ConstVal::Unit, tok_f.clone(), syn)?;
    b.set_region_results(r_prod, &[dt])?;

    let (f_main, r_main, _) = b.begin_function(main_sym, &[], true, syn)?;
    b.set_entry(f_main);

    let (th_body, _) = b.create_region(RegionKind::ThetaBody, &[])?;
    let (_, prod_out) = b.emit_apply(
        th_body,
        ApplyTarget::Direct(f_prod),
        &[],
        std::slice::from_ref(&tok_f),
        syn,
    )?;
    b.set_region_results(th_body, &[prod_out[0]])?;

    let (_, _th_out) = b.emit_theta(r_main, th_body, &[], &[], syn)?;
    let (_, u_end) = b.emit_const(r_main, ConstVal::Unit, unit_f, syn)?;
    b.set_region_results(r_main, &[u_end])?;

    let module = b.finish();
    let spec = MustConsumeSpec {
        resource_tag: res_tag,
        consumers: vec![cons_sym],
        else_msg: "uncommitted tx".to_owned(),
        on_abort: None,
    };
    assert!(
        validate_must_consume(&module, &[spec]).is_err(),
        "Theta returning a mustConsume token in results[0] must be rejected"
    );
    Ok(())
}

/// Bug Z8: `validate_must_consume` must return `Err` instead of panicking on a
/// malformed `ZirModule` with an out-of-bounds `FuncDef.body`.
#[test]
fn must_consume_rejects_malformed_module_without_panicking() -> TestRes {
    let mut interner = Interner::new();
    let res_tag = interner.intern("TxToken");
    let cons_sym = interner.intern("commit_tx");
    let main_sym = interner.intern("main");
    let syn = Span::synthetic();

    let mut b = ModuleBuilder::new();
    let (f_main, r_main, _) = b.begin_function(main_sym, &[], true, syn)?;
    let (_, u) = b.emit_const(r_main, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), syn)?;
    b.set_region_results(r_main, &[u])?;
    let mut module = b.finish();
    if let Some(fdef) = module.funcs.get_mut(f_main) {
        fdef.body = RegionId(99);
    }

    let spec = MustConsumeSpec {
        resource_tag: res_tag,
        consumers: vec![cons_sym],
        else_msg: "leaked".to_owned(),
        on_abort: None,
    };
    assert!(
        validate_must_consume(&module, &[spec]).is_err(),
        "malformed module must return Err rather than panicking"
    );
    Ok(())
}

/// Bug Z9: Text codec must round-trip `ZirWitnessDetail` containing wide `Int`
/// values (> 4096 decimal digits) via `#x<hex>` encoding instead of failing
/// `decode_text` with `MAX_DECIMAL_DIGITS` exceeded.
#[test]
fn remap_text_roundtrips_wide_int_witness_detail() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("wide_remap");
    let syn = Span::synthetic();

    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(
        f_sym,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (reindex_nid, out) = b.emit_prim(r0, PrimOp::Reindex, &[p0[0], p0[1]], int_f, syn)?;
    b.set_region_results(r0, &[out])?;

    // 2^14000 has 4215 decimal digits (> MAX_DECIMAL_DIGITS = 4096).
    let mut big = Int::from(1i64);
    let two_1000 = Int::from(2i64).pow(1000);
    for _ in 0..14 {
        big = big.mul(&two_1000);
    }
    let cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(1i64),
            offset: big,
        },
        sub_witnesses: vec![],
    };
    b.attach_remap(NodeRemapInfo {
        node: reindex_nid,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::DropExplicit,
        may_collide: false,
    })?;

    let module = b.finish();
    validate_module(&module)?;
    let text = encode_text(&module, &interner)?;
    let decoded = decode_text(&text, &mut interner)?;
    assert_eq!(decoded.remaps, module.remaps);
    Ok(())
}

/// Bug Z10: `validate_module` must reject (a) `ParForkPlan.guard` pointing to a
/// value other than `inputs[0]` of `plan.node`, and (b) `DagSchedule`
/// `DagInputSource::OuterInput` with an inverted `VersionRank`.
#[test]
fn validate_rejects_mismatched_par_fork_guard_and_dag_outer_rank_inversion() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);

    // Part A: ParForkPlan.guard points to an Int value in another function.
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) =
        b.begin_function(interner.intern("f0"), &[ParamSpec::new(bool_f)], true, syn)?;
    b.set_entry(f0);
    let (br0, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c1) = b.emit_const(br0, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    b.set_region_results(br0, &[c1])?;
    let (br1, _) = b.create_region(RegionKind::ParForkBranch, &[])?;
    let (_, c2) = b.emit_const(br1, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    b.set_region_results(br1, &[c2])?;
    let (_, pf_outs) = b.emit_par_fork(
        r0,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Guarded,
            spec_arm_mask: 0,
            guard: Some(p0[0]),
            forwarded_inputs: &[],
            branches: &[br0, br1],
            out_facts: &[int_f.clone(), int_f.clone()],
            branch_quanta: vec![WorkQuantum::ZERO; 2],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        syn,
    )?;
    b.set_region_results(r0, &[pf_outs[0]])?;

    let (_, r1, p1) = b.begin_function(
        interner.intern("f1"),
        &[ParamSpec::new(int_f.clone())],
        false,
        syn,
    )?;
    b.set_region_results(r1, &[p1[0]])?;

    let mut m_guard = b.finish();
    m_guard.par_fork_plans[0].guard = Some(p1[0]);
    assert!(
        validate_module(&m_guard).is_err(),
        "ParForkPlan.guard != inputs[0] must be rejected"
    );

    // Part B: DagSchedule OuterInput(0) with inverted VersionRank (v_in: 10 > dst_param: 5).
    let mut b2 = ModuleBuilder::new();
    let (fd, rd, pd) = b2.begin_function(
        interner.intern("dag_fn"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b2.set_entry(fd);
    let (ch0, ch0_p) =
        b2.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(ch0, &[ch0_p[0]])?;
    let (_, dag_outs) = b2.emit_dag_schedule(
        rd,
        DagScheduleEmitSpec {
            fork_mode: ForkMode::Inline,
            guard: None,
            outer_inputs: &[pd[0]],
            chunks: vec![DagChunkMeta {
                region: ch0,
                quantum: WorkQuantum::ZERO,
                heft_rank: 0,
                lpt_rank: 0,
                heft_lane: 0,
                input_sources: vec![DagInputSource::OuterInput(0)],
                result_count: 1,
            }],
            edges: vec![],
            output_sources: vec![(0, 0)],
            out_facts: std::slice::from_ref(&int_f),
        },
        syn,
    )?;
    b2.set_region_results(rd, &[dag_outs[0]])?;

    let mut m_dag = b2.finish();
    m_dag.ddg_ranks.push(ValueDdgRank::new(
        pd[0],
        None,
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
        VersionRank::new(0, 10),
    ));
    m_dag.ddg_ranks.push(ValueDdgRank::new(
        ch0_p[0],
        Some(pd[0]),
        DdgEdgeRank::Tier2VersionedRead { ver_epoch: 0 },
        VersionRank::new(0, 5),
    ));
    assert!(
        validate_module(&m_dag).is_err(),
        "DagSchedule OuterInput rank inversion must be rejected"
    );
    Ok(())
}

/// Bug Z11: `verify_reuse_loop_plan` must reject a TRMC plan whose `BoxAllocZeroed`
/// does not initialize `hole_field_index` to `Unit` and whose `WriteHoleSlot`
/// creates a direct self-cycle `WriteHoleSlot(cell, 0, cell)` on the wrong slot.
#[test]
fn trmc_verify_rejects_self_cycle_hole_write_and_uninitialized_hole() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("bad_trmc");
    let syn = Span::synthetic();

    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p0) = b.begin_function(f_sym, &[ParamSpec::new(unk_f.clone())], true, syn)?;
    b.set_entry(fid);

    let (th_body, _) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk_f.clone())])?;
    let (_, c0) = b.emit_const(th_body, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, c1) = b.emit_const(th_body, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, c2) = b.emit_const(th_body, ConstVal::Int(Int::from(2)), int_f, syn)?;
    // BoxAllocZeroed with Tuple(2) layout, but slot 1 is Int(2), NOT Unit!
    let (_, cell) = b.emit_prim(
        th_body,
        PrimOp::BoxAllocZeroed,
        &[c0, c1, c2],
        unk_f.clone(),
        syn,
    )?;
    // Direct self-cycle WriteHoleSlot(cell, 0, cell) on wrong slot 0!
    let (_, _w) = b.emit_prim(
        th_body,
        PrimOp::WriteHoleSlot,
        &[cell, c0, cell],
        unk_f.clone(),
        syn,
    )?;
    // Dead IsAnyAtom unrelated to cell
    let (_, _dead_atom) = b.emit_prim(th_body, PrimOp::IsAnyAtom, &[c0], bool_f.clone(), syn)?;
    let (_, c_false) = b.emit_const(th_body, ConstVal::Bool(false), bool_f, syn)?;
    b.set_region_results(th_body, &[c_false, cell])?;

    let (theta_nid, th_out) =
        b.emit_theta(r0, th_body, &[p0[0]], std::slice::from_ref(&unk_f), syn)?;
    b.set_region_results(r0, &[th_out[0]])?;

    let module = b.finish();
    validate_module(&module)?;
    let (base_plan, rc_plan) = plan_reuse_loop(&module, &interner)?;
    let mut plan = ReuseLoopPlan {
        reuse_sites: base_plan.reuse_sites,
        trmc_funcs: vec![TrmcLoweredFunc {
            func: fid,
            theta_node: theta_nid,
            constructor_layout: ReuseLayout::Tuple(2),
            hole_field_index: 1,
            zero_init_op: TrmcHoleOp::BoxAllocZeroed,
            write_hole_op: TrmcHoleOp::WriteHoleSlot,
            abort_drop_safe: true,
        }],
        func_escapes: base_plan.func_escapes,
        closure_sites: base_plan.closure_sites,
        stats: ReuseLoopStats {
            trmc_lowered_funcs: 1,
            ..base_plan.stats
        },
        digest: Digest::ZERO,
    };
    plan.digest = compute_reuse_loop_digest(&plan, &module, &interner)?;

    assert!(
        verify_reuse_loop_plan(&module, &rc_plan, &plan, &interner).is_err(),
        "verify_reuse_loop_plan must reject uninitialized hole and self-cycle WriteHoleSlot"
    );
    Ok(())
}
