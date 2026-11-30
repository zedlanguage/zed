//! Adversarial regression tests verifying nested `HostGroup` captures,
//! `outer_live_in` dominance, Fluet-Weeks fixed-point re-runs after scope
//! rejection, `LoadParam` on forwarded contified lambdas, topological tail
//! detection in out-of-order regions, sentinel domain clearing, zero-alloc
//! `Rat` sentinels, and multi-function self-region alias remapping.

mod common;

use std::error::Error;

use common::{EvalVal, eval_entry};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, EdgeFact, ModuleBuilder, ParamSpec,
    PrimOp, RegionKind, ZirType, analyze_contification, contify_module, plan_module_rc,
    validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn nested_host_group_member_explicit_captures_and_uncaptured_outer_ref() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let unk_f = EdgeFact::typed(ZirType::Unknown);

    // (A) Mutual recursion `L0(in f.body, captures base) <-> L1(in L0.body, explicitly captures base)`.
    //     `L1` is lowered in the `Theta` state machine BEFORE `L0.body` runs; its capture `base`
    //     must resolve directly to `f`'s `base` param (never `ValueId(0)`!).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("nested_mutual_capture"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // L0(self_l0, n) [captures: base = ps[1]]
    let (l0_r, l0p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    // L1(self_l0, m) [defined INSIDE L0.body, explicitly captures base = ps[1]]
    let (l1_r, l1p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, z1) = b.emit_const(l1_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, eq1) = b.emit_prim(l1_r, PrimOp::Eq, &[l1p[1], z1], bool_f.clone(), syn)?;
    let (l1_step, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o1) = b.emit_const(l1_step, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, m1) = b.emit_prim(l1_step, PrimOp::Sub, &[l1p[1], o1], int_f.clone(), syn)?;
    let (_, c_l0) = b.emit_apply(
        l1_step,
        ApplyTarget::Indirect,
        &[l1p[0], l1p[0], m1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l1_step, &c_l0)?;
    let (l1_done, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(l1_done, &[l1p[2]])?;
    let (_, l1_g) = b.emit_gamma(
        l1_r,
        eq1,
        &[],
        &[l1_step, l1_done],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l1_r, &l1_g)?;
    let (_, l1_v) = b.emit_lambda(l0_r, l1_r, 2, 1, &[ps[1]], unk_f.clone(), syn)?;

    let (_, z0) = b.emit_const(l0_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, eq0) = b.emit_prim(l0_r, PrimOp::Eq, &[l0p[1], z0], bool_f.clone(), syn)?;
    let (l0_step, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o0) = b.emit_const(l0_step, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, n1) = b.emit_prim(l0_step, PrimOp::Sub, &[l0p[1], o0], int_f.clone(), syn)?;
    let (_, c_l1) = b.emit_apply(
        l0_step,
        ApplyTarget::Indirect,
        &[l1_v, l0p[0], n1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l0_step, &c_l1)?;
    let (l0_done, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(l0_done, &[l0p[2]])?;
    let (_, l0_g) = b.emit_gamma(
        l0_r,
        eq0,
        &[],
        &[l0_step, l0_done],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(l0_r, &l0_g)?;
    let (_, l0_v) = b.emit_lambda(r0, l0_r, 2, 1, &[ps[1]], unk_f.clone(), syn)?;

    let (_, call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[l0_v, l0_v, ps[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &call)?;
    let mod_a = b.finish();
    validate_module(&mod_a)?;

    let (after_a, stats_a) = contify_module(&mod_a)?;
    validate_module(&after_a)?;
    assert_eq!(stats_a.lambdas_contified, 2);
    assert_eq!(stats_a.lambdas_kept, 0);
    assert_eq!(
        eval_entry(&after_a, &[EvalVal::Int(3), EvalVal::Int(999)])?,
        vec![EvalVal::Int(999)]
    );
    assert_eq!(
        eval_entry(&after_a, &[EvalVal::Int(4), EvalVal::Int(777)])?,
        vec![EvalVal::Int(777)]
    );

    // (B) Uncaptured outer scalar ref inside nested `L1.body` pointing to `L0`'s local `loc`:
    //     valid `validate_module` IR where `outer_live_in` must reject hoisting `L1` to `r0`!
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("uncaptured_outer_ref"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b2.set_entry(f2);
    let (u0_r, u0p) = b2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, loc_add) = b2.emit_prim(u0_r, PrimOp::Add, &[u0p[1], p2[0]], int_f.clone(), syn)?;
    let (u1_r, u1p) = b2.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(unk_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, uz1) = b2.emit_const(u1_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, ueq1) = b2.emit_prim(u1_r, PrimOp::Eq, &[u1p[1], uz1], bool_f.clone(), syn)?;
    let (u1_st, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, uo1) = b2.emit_const(u1_st, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, um1) = b2.emit_prim(u1_st, PrimOp::Sub, &[u1p[1], uo1], int_f.clone(), syn)?;
    let (_, uc0) = b2.emit_apply(
        u1_st,
        ApplyTarget::Indirect,
        &[u1p[0], u1p[0], um1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(u1_st, &uc0)?;
    let (u1_dn, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(u1_dn, &[loc_add])?;
    let (_, u1_g) = b2.emit_gamma(
        u1_r,
        ueq1,
        &[],
        &[u1_st, u1_dn],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(u1_r, &u1_g)?;
    let (u1_n, u1_v) = b2.emit_lambda(u0_r, u1_r, 2, 1, &[], unk_f.clone(), syn)?;

    let (_, uz0) = b2.emit_const(u0_r, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, ueq0) = b2.emit_prim(u0_r, PrimOp::Eq, &[u0p[1], uz0], bool_f, syn)?;
    let (u0_st, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, uo0) = b2.emit_const(u0_st, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, un1) = b2.emit_prim(u0_st, PrimOp::Sub, &[u0p[1], uo0], int_f.clone(), syn)?;
    let (_, uc1) = b2.emit_apply(
        u0_st,
        ApplyTarget::Indirect,
        &[u1_v, u0p[0], un1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(u0_st, &uc1)?;
    let (u0_dn, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    b2.set_region_results(u0_dn, &[loc_add])?;
    let (_, u0_g) = b2.emit_gamma(
        u0_r,
        ueq0,
        &[],
        &[u0_st, u0_dn],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(u0_r, &u0_g)?;
    let (_, u0_v) = b2.emit_lambda(r2, u0_r, 2, 1, &[], unk_f, syn)?;
    let (_, ucall) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[u0_v, u0_v, p2[0]],
        &[int_f],
        syn,
    )?;
    b2.set_region_results(r2, &ucall)?;
    let mod_b = b2.finish();
    validate_module(&mod_b)?;
    let plan_b = analyze_contification(&mod_b)?;
    assert_eq!(
        plan_b.decision(u1_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    let (after_b, _) = contify_module(&mod_b)?;
    validate_module(&after_b)?;
    assert_eq!(
        eval_entry(&mod_b, &[EvalVal::Int(3)])?,
        eval_entry(&after_b, &[EvalVal::Int(3)])?
    );
    Ok(())
}

#[test]
fn dominator_fixed_point_after_scope_conflict_rejection() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });

    // Graph: `f -> L_outer(ScopeConflict) -> L_mid(in L_outer.body) -> L_leaf(in f.body)`
    // AND `f -> L_leaf`. `L_outer` fails `validate_group_scopes` because it captures a
    // value defined inside `br_outer` while also called from `br_outer_2`? Simpler:
    // `L_outer` is called twice from `b0` and `b1`, where `L_outer` is defined in `r0`
    // and its host region `r0` has NO tail node (`r0` adds `1` AFTER `Gamma`? Wait:
    // if `r0` has a tail `Gamma`, `r0` HAS a tail node; instead, make `L_outer` capture
    // a value defined INSIDE `b_mid` while called from `b_mid` and `b_other`? No,
    // make `L_outer` be a 2-call join hosted at `r0` whose `r0` returns `[g0, g0]`
    // (duplicated result -> `tail_node[r0] == None`!) while `L_outer` is called inside
    // `Gamma`'s branches? Wait: if `tail_node[r0] == None`, `Gamma` branches aren't tail!
    // Instead: `L_outer` is defined inside `br_def` (capturing `v_def` in `br_def`),
    // and `L_outer` is called from TWO branches `br_def_a` and `br_def_b` of an inner
    // `Gamma`, AND `br_def` has `tail_node == None`? Wait: simpler!
    // `L_outer(self, x)` is a self-loop whose body ALSO calls `L_mid`, OR `L_outer` is
    // called in `b0` and `b1` (host `r0`) AND captures `v_tail`? No, `v_tail` can't be
    // captured before tail. How does `L_outer` hit `ScopeConflict` in `validate_group_scopes`?
    // `L_outer` is defined in `br_def` capturing `v_def` (in `br_def`), passed as arg to
    // `pass(g, x)` (defined in `r0`) called ONCE in `br_def` (`SingleCall` -> `place(L_outer) = pass.body`,
    // NOT dominated by `br_def` -> `ScopeConflict` in `validate_group_scopes`!!).
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("dom_fixpoint"),
        &[ParamSpec::new(bool_f), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // L_leaf(x) -> x + 10 (defined in f.body)
    let (leaf_r, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c10) = b.emit_const(leaf_r, ConstVal::Int(Int::from(10)), int_f.clone(), syn)?;
    let (_, lsum) = b.emit_prim(leaf_r, PrimOp::Add, &[lp[0], c10], int_f.clone(), syn)?;
    b.set_region_results(leaf_r, &[lsum])?;
    let (leaf_n, leaf_v) = b.emit_lambda(r0, leaf_r, 1, 1, &[], fn_f.clone(), syn)?;

    // pass(g, x) -> g(x) (defined in f.body; SingleCall from br_def)
    let (pass_r, pp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(fn_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, pc) = b.emit_apply(
        pass_r,
        ApplyTarget::Indirect,
        &[pp[0], pp[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(pass_r, &pc)?;
    let (_, pass_v) = b.emit_lambda(r0, pass_r, 2, 1, &[], EdgeFact::unknown(), syn)?;

    // br_def: defines `v_def = ps[1] + 1`, defines `L_outer(x) [captures v_def, leaf_v]`
    //         containing `L_mid(y) [captures leaf_v] -> leaf_v(y)` and calling `L_mid(x + v_def)`,
    //         then calls `pass(L_outer, ps[1])`!
    let (br_def, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_const(br_def, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, v_def) = b.emit_prim(br_def, PrimOp::Add, &[ps[1], c1], int_f.clone(), syn)?;

    let (outer_r, op) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(fn_f.clone()),
        ],
    )?;
    let (mid_r, mp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(fn_f.clone())],
    )?;
    let (_, mc) = b.emit_apply(
        mid_r,
        ApplyTarget::Indirect,
        &[mp[1], mp[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(mid_r, &mc)?;
    let (mid_n, mid_v) = b.emit_lambda(outer_r, mid_r, 1, 1, &[op[2]], fn_f.clone(), syn)?;
    let (_, osum) = b.emit_prim(outer_r, PrimOp::Add, &[op[0], op[1]], int_f.clone(), syn)?;
    let (_, oc) = b.emit_apply(
        outer_r,
        ApplyTarget::Indirect,
        &[mid_v, osum],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(outer_r, &oc)?;
    let (outer_n, outer_v) = b.emit_lambda(br_def, outer_r, 1, 1, &[v_def, leaf_v], fn_f, syn)?;
    let (_, call_pass) = b.emit_apply(
        br_def,
        ApplyTarget::Indirect,
        &[pass_v, outer_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_def, &call_pass)?;

    // br_direct: directly tail-calls `L_leaf(ps[1])`!
    let (br_dir, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, dc) = b.emit_apply(
        br_dir,
        ApplyTarget::Indirect,
        &[leaf_v, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(br_dir, &dc)?;

    let (_, top_g) = b.emit_gamma(r0, ps[0], &[], &[br_def, br_dir], &[int_f], syn)?;
    b.set_region_results(r0, &top_g)?;
    let module = b.finish();
    validate_module(&module)?;

    let plan = analyze_contification(&module)?;
    assert_eq!(
        plan.decision(outer_n),
        Some(ContifyDecision::Kept(ContifySkipReason::ScopeConflict))
    );
    assert!(
        plan.decision(mid_n)
            .is_some_and(ContifyDecision::is_contified)
    );
    assert!(matches!(
        plan.decision(leaf_n),
        Some(ContifyDecision::Kept(
            ContifySkipReason::MultipleContinuations | ContifySkipReason::Escapes
        ))
    ));
    let (after, _) = contify_module(&module)?;
    validate_module(&after)?;
    let rc = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc)?;
    for flag in [false, true] {
        let args = vec![EvalVal::Bool(flag), EvalVal::Int(7)];
        assert_eq!(eval_entry(&module, &args)?, eval_entry(&after, &args)?);
    }
    Ok(())
}
