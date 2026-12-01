//! Negative fault tests verifying that `verify_rc_balance` rejects forged or
//! stale published §2.4.1 restitution tables (`outcomes`, `callee_restitute`,
//! and `restituted_calls`) independently of op-level RC balance.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp,
    RcPlanError, RegionId, RegionKind, RestitutedCallSite, ValueId, ZirModule, ZirType,
    plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

struct PublishedFixture {
    module: ZirModule,
    leaf_fid: FuncId,
    err1: SymId,
    err2: SymId,
    extra_tag: SymId,
    leaf_body: RegionId,
    mid_call_leaf: NodeId,
    else_call_leaf: NodeId,
    else_arm_err1: RegionId,
    else_def_call: NodeId,
    else_def_region: RegionId,
    else_nonrest_call: NodeId,
    gamma_pop: NodeId,
    plain_push: NodeId,
    leaf_xs: ValueId,
}

#[expect(
    clippy::too_many_lines,
    reason = "builds one self-contained ZIR module exercising every published restitution table"
)]
fn build_published_tables_fixture() -> Result<PublishedFixture, Box<dyn Error>> {
    let mut interner = Interner::new();
    let err1 = interner.intern("err1");
    let err2 = interner.intern("err2");
    let extra_tag = interner.intern("extraTag");
    let empty = interner.intern("empty");
    let sp = Span::synthetic();

    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let err1_f = EdgeFact::typed(ZirType::Atom(Some(err1)));
    let err2_f = EdgeFact::typed(ZirType::Atom(Some(err2)));
    let empty_f = EdgeFact::typed(ZirType::Atom(Some(empty)));
    let pair_ret_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err1)),
        ZirType::Atom(Some(err2)),
    ]));
    let pop_ret_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Tuple(vec![arr_t.clone(), ZirType::Int]),
        ZirType::Atom(Some(empty)),
    ]));
    let rec_xs = interner.intern("xs");
    let rec_t = ZirType::Record(vec![
        (rec_xs, arr_t.clone()),
        (interner.intern("pad"), arr_t.clone()),
    ]);
    let rec_f = EdgeFact::typed(rec_t);
    let mut b = ModuleBuilder::new();

    // 1. leaf(sel: Int, xs: Array(Int)) -> Array(Int) | #err1 | #err2
    //    Leaves xs untouched on both #err1 and #err2 (populates guarded_drops, restitutable_values, outcomes).
    let (leaf_fid, leaf_body, lps) = b.begin_function(
        interner.intern("leaf"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
        false,
        sp,
    )?;
    let (l_e1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_e1) = b.emit_const(l_e1, ConstVal::Atom(err1), err1_f.clone(), sp)?;
    b.set_region_results(l_e1, &[c_e1])?;
    let (l_e2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_e2) = b.emit_const(l_e2, ConstVal::Atom(err2), err2_f.clone(), sp)?;
    b.set_region_results(l_e2, &[c_e2])?;
    let (l_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, lk1) = b.emit_const(l_ok, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let (plain_push, l_pushed) =
        b.emit_prim(l_ok, PrimOp::ArrayPush, &[lps[1], lk1], arr_f.clone(), sp)?;
    b.set_region_results(l_ok, &[l_pushed])?;
    let (_, lg) = b.emit_gamma(
        leaf_body,
        lps[0],
        &[],
        &[l_e1, l_e2, l_ok],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(leaf_body, &[lg[0]])?;

    // 2. mid(flag: Bool, sel: Int, xs: Array(Int)) -> Array(Int) | #err1 | #err2
    //    Branch 1 calls leaf(sel, xs); Branch 0 spends xs then returns #err2.
    //    Untouched tags of mid = {#err1}, so leaf's #err2 populates extra_callee_tag_drops & propagated_calls!
    let (_, mid_body, mps) = b.begin_function(
        interner.intern("mid"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
        false,
        sp,
    )?;
    let (m_spend, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, mk2) = b.emit_const(m_spend, ConstVal::Int(Int::from(2)), int_f.clone(), sp)?;
    let (_, _spent) = b.emit_prim(
        m_spend,
        PrimOp::ArrayPush,
        &[mps[2], mk2],
        arr_f.clone(),
        sp,
    )?;
    let (_, mc_e2) = b.emit_const(m_spend, ConstVal::Atom(err2), err2_f.clone(), sp)?;
    b.set_region_results(m_spend, &[mc_e2])?;
    let (m_prop, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (mid_call_leaf, m_res) = b.emit_apply(
        m_prop,
        ApplyTarget::Direct(leaf_fid),
        &[mps[1], mps[2]],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(m_prop, &[m_res[0]])?;
    let (_, mg) = b.emit_gamma(
        mid_body,
        mps[0],
        &[],
        &[m_spend, m_prop],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(mid_body, &[mg[0]])?;

    // 3. outer_unhandled(sel: Int, xs: Array(Int)) -> Array(Int) | #err2
    //    ElseHandle catches #err1 (returns xs) and lets #err2 fall through -> populates
    //    guarded_unhandled_drops AND restituted_calls.unhandled_drops!
    let (outer_fid, outer_body, ops) = b.begin_function(
        interner.intern("outer_unhandled"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(arr_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(outer_fid);
    let (o_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (else_call_leaf, o_call_res) = b.emit_apply(
        o_eb,
        ApplyTarget::Direct(leaf_fid),
        &[ops[0], ops[1]],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(o_eb, &[o_call_res[0]])?;
    let (else_arm_err1, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err1_f.clone())])?;
    let (_, ok3) = b.emit_const(
        else_arm_err1,
        ConstVal::Int(Int::from(3)),
        int_f.clone(),
        sp,
    )?;
    let (_, o_h1) = b.emit_prim(
        else_arm_err1,
        PrimOp::ArrayPush,
        &[ops[1], ok3],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(else_arm_err1, &[o_h1])?;
    let (_, o_eh) = b.emit_else_handle(
        outer_body,
        o_eb,
        &[ElseArm {
            atom: err1,
            handler: else_arm_err1,
        }],
        None,
        &[],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(outer_body, &[o_eh[0]])?;

    // 4. gamma_and_default(sel: Int, xs: Array(Int), rec_a: Array(Int), rec_b: Array(Int)) -> Array(Int)
    //    Exercises Shape 2 Gamma restitution, default_arm shell restitution, and a non-restituted ElseBody call.
    let (_, gd_body, gps) = b.begin_function(
        interner.intern("gamma_and_default"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
        ],
        false,
        sp,
    )?;
    let (_, owned_rec) = b.emit_prim(gd_body, PrimOp::RecordMake, &[gps[2], gps[3]], rec_f, sp)?;
    // Shape 2 Gamma restitution on ArrayPop.
    let (gamma_pop, pop_v) = b.emit_prim(gd_body, PrimOp::ArrayPop, &[gps[1]], pop_ret_f, sp)?;
    let (_, is_emp) = b.emit_prim(gd_body, PrimOp::AtomIs(empty), &[pop_v], bool_f.clone(), sp)?;
    let (g_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g_k0) = b.emit_const(g_ok, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, g_arr) = b.emit_prim(g_ok, PrimOp::ArrayMake, &[g_k0], arr_f.clone(), sp)?;
    b.set_region_results(g_ok, &[g_arr])?;
    let (g_emp, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g_emp, &[gps[1]])?;
    let (_, g_res) = b.emit_gamma(
        gd_body,
        is_emp,
        &[],
        &[g_ok, g_emp],
        std::slice::from_ref(&arr_f),
        sp,
    )?;

    // ElseHandle with default_arm dismantling owned_rec.xs into leaf(sel, owned_rec.xs).
    let (def_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, d_xs) = b.emit_prim(
        def_eb,
        PrimOp::RecordGet(rec_xs),
        &[owned_rec],
        arr_f.clone(),
        sp,
    )?;
    let (else_def_call, d_call_res) = b.emit_apply(
        def_eb,
        ApplyTarget::Direct(leaf_fid),
        &[gps[0], d_xs],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(def_eb, &[d_call_res[0]])?;
    let (d_arm1, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err1_f)])?;
    let (_, d_a1_xs) = b.emit_prim(
        d_arm1,
        PrimOp::RecordGet(rec_xs),
        &[owned_rec],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(d_arm1, &[d_a1_xs])?;
    let (else_def_region, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err2_f)])?;
    let (_, d_def_xs) = b.emit_prim(
        else_def_region,
        PrimOp::RecordGet(rec_xs),
        &[owned_rec],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(else_def_region, &[d_def_xs])?;
    let (_, d_eh) = b.emit_else_handle(
        gd_body,
        def_eb,
        &[ElseArm {
            atom: err1,
            handler: d_arm1,
        }],
        Some(else_def_region),
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, d_cat) = b.emit_prim(
        gd_body,
        PrimOp::ArrayConcat,
        &[g_res[0], d_eh[0]],
        arr_f.clone(),
        sp,
    )?;

    // ElseHandle whose body creates a fresh local array passed to leaf (not restituted).
    let (nr_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, nr_k) = b.emit_const(nr_eb, ConstVal::Int(Int::from(7)), int_f, sp)?;
    let (_, nr_arr) = b.emit_prim(nr_eb, PrimOp::ArrayMake, &[nr_k], arr_f.clone(), sp)?;
    let (else_nonrest_call, nr_res) = b.emit_apply(
        nr_eb,
        ApplyTarget::Direct(leaf_fid),
        &[gps[0], nr_arr],
        std::slice::from_ref(&pair_ret_f),
        sp,
    )?;
    b.set_region_results(nr_eb, &[nr_res[0]])?;
    let (nr_def, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(empty_f)])?;
    b.set_region_results(nr_def, &[d_cat])?;
    let (_, nr_eh) = b.emit_else_handle(
        gd_body,
        nr_eb,
        &[],
        Some(nr_def),
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    b.set_region_results(gd_body, &[nr_eh[0]])?;

    Ok(PublishedFixture {
        module: b.finish(),
        leaf_fid,
        err1,
        err2,
        extra_tag,
        leaf_body,
        mid_call_leaf,
        else_call_leaf,
        else_arm_err1,
        else_def_call,
        else_def_region,
        else_nonrest_call,
        gamma_pop,
        plain_push,
        leaf_xs: lps[1],
    })
}

fn reject_restitution(
    module: &ZirModule,
    base: &zed_zir::ModuleRcPlan,
    label: &str,
    mutate: impl FnOnce(&mut zed_zir::ModuleRcPlan),
) {
    let mut bad = base.clone();
    mutate(&mut bad);
    let res = verify_rc_balance(module, &bad);
    assert!(
        matches!(res, Err(RcPlanError::InvalidRestitution { .. })),
        "expected InvalidRestitution for {label}, got {res:?}"
    );
}

fn site(slot_mask: u64, tags: Vec<SymId>) -> RestitutedCallSite {
    RestitutedCallSite {
        slot_mask,
        tags,
        unhandled_drops: Vec::new(),
    }
}

#[test]
fn verify_rejects_every_corrupted_published_callee_and_outcome_table() -> TestRes {
    let fx = build_published_tables_fixture()?;
    let base = plan_module_rc(&fx.module)?;
    verify_rc_balance(&fx.module, &base)?;

    // Confirm every published table field is genuinely populated before mutating it.
    let cr = &base.callee_restitute;
    assert!(!base.outcomes.funcs.is_empty() && !base.restituted_calls.is_empty());
    assert!(!cr.guarded_drops.is_empty() && !cr.guarded_unhandled_drops.is_empty());
    assert!(!cr.propagated_calls.is_empty() && !cr.extra_callee_tag_drops.is_empty());
    assert!(!cr.restitutable_values.is_empty());

    // 1. Mutate published `plan.outcomes`.
    reject_restitution(&fx.module, &base, "cleared outcomes", |p| {
        if let Some(s) = p.outcomes.funcs.get_mut(fx.leaf_fid) {
            s.untouched_by_tag.clear();
        }
    });
    reject_restitution(&fx.module, &base, "missing outcomes entry", |p| {
        p.outcomes.funcs.remove(fx.leaf_fid);
    });
    // 2. Mutate `callee_restitute.guarded_drops`.
    reject_restitution(&fx.module, &base, "cleared guarded_drops", |p| {
        p.callee_restitute.guarded_drops.clear();
    });
    reject_restitution(&fx.module, &base, "corrupted guarded_drops", |p| {
        p.callee_restitute
            .guarded_drops
            .insert((fx.leaf_body, fx.leaf_xs), 7);
    });
    // 3. Mutate `callee_restitute.guarded_unhandled_drops`.
    reject_restitution(&fx.module, &base, "cleared unhandled_drops", |p| {
        p.callee_restitute.guarded_unhandled_drops.clear();
    });
    reject_restitution(&fx.module, &base, "corrupted unhandled_drops", |p| {
        p.callee_restitute
            .guarded_unhandled_drops
            .insert((fx.leaf_body, fx.leaf_xs, fx.extra_tag), 1);
    });
    // 4. Mutate `callee_restitute.propagated_calls`.
    reject_restitution(&fx.module, &base, "cleared propagated_calls", |p| {
        p.callee_restitute.propagated_calls.clear();
    });
    reject_restitution(&fx.module, &base, "corrupted propagated_calls", |p| {
        p.callee_restitute
            .propagated_calls
            .insert((fx.mid_call_leaf, 1), 9);
    });
    // 5. Mutate `callee_restitute.extra_callee_tag_drops`.
    reject_restitution(&fx.module, &base, "cleared extra_tag_drops", |p| {
        p.callee_restitute.extra_callee_tag_drops.clear();
    });
    reject_restitution(&fx.module, &base, "corrupted extra_tag_drops", |p| {
        p.callee_restitute
            .extra_callee_tag_drops
            .insert((fx.mid_call_leaf, 1, fx.extra_tag), 2);
    });

    // 6. Mutate `callee_restitute.restitutable_values`.
    reject_restitution(&fx.module, &base, "cleared restitutable_values", |p| {
        p.callee_restitute.restitutable_values.clear();
    });
    reject_restitution(&fx.module, &base, "bogus restitutable_values", |p| {
        p.callee_restitute
            .restitutable_values
            .insert((RegionId(99_999), ValueId(0)));
    });
    Ok(())
}

#[test]
fn verify_rejects_every_corrupted_published_restituted_call_site() -> TestRes {
    let fx = build_published_tables_fixture()?;
    let base = plan_module_rc(&fx.module)?;
    verify_rc_balance(&fx.module, &base)?;

    // 1. Omitting an actively restituted call slot (Gamma or ElseHandle).
    reject_restitution(&fx.module, &base, "omitted gamma_pop", |p| {
        p.restituted_calls.remove(&fx.gamma_pop);
    });
    reject_restitution(&fx.module, &base, "omitted else_call_leaf", |p| {
        p.restituted_calls.remove(&fx.else_call_leaf);
    });

    // 2. Empty slot_mask or unknown NodeId in restituted_calls.
    reject_restitution(&fx.module, &base, "unknown NodeId", |p| {
        p.restituted_calls
            .insert(NodeId(99_999), site(1, vec![fx.err1]));
    });
    reject_restitution(&fx.module, &base, "empty slot_mask", |p| {
        p.restituted_calls
            .insert(fx.else_nonrest_call, site(0, Vec::new()));
    });

    // 3. Out-of-arity slot bit, scalar slot bit, and unproven-tag slot bit.
    reject_restitution(&fx.module, &base, "out-of-arity slot bit", |p| {
        if let Some(s) = p.restituted_calls.get_mut(&fx.else_call_leaf) {
            s.slot_mask |= 1u64 << 5;
        }
    });
    reject_restitution(&fx.module, &base, "scalar slot bit", |p| {
        if let Some(s) = p.restituted_calls.get_mut(&fx.else_call_leaf) {
            s.slot_mask |= 1u64 << 0;
        }
    });
    reject_restitution(&fx.module, &base, "slot with no untouched tags", |p| {
        p.restituted_calls
            .insert(fx.plain_push, site(1, vec![fx.err1]));
    });

    // 4. Valid untouched call slot with no matching Gamma or ElseHandle consumer.
    reject_restitution(&fx.module, &base, "unmatched call consumer", |p| {
        p.restituted_calls
            .insert(fx.mid_call_leaf, site(1u64 << 1, vec![fx.err1, fx.err2]));
    });

    // 5. ElseBody call slot targeting a non-restitutable local value.
    reject_restitution(&fx.module, &base, "non-restitutable local", |p| {
        p.restituted_calls.insert(
            fx.else_nonrest_call,
            site(1u64 << 1, vec![fx.err1, fx.err2]),
        );
    });

    // 6. Corrupted `tags` and `unhandled_drops` on a valid restituted call site.
    reject_restitution(&fx.module, &base, "extra tag", |p| {
        if let Some(s) = p.restituted_calls.get_mut(&fx.else_call_leaf) {
            s.tags.push(fx.extra_tag);
        }
    });
    reject_restitution(&fx.module, &base, "cleared unhandled_drops", |p| {
        if let Some(s) = p.restituted_calls.get_mut(&fx.else_call_leaf) {
            s.unhandled_drops.clear();
        }
    });

    // 7. Missing Restitute on an explicit ElseHandle arm or default_arm while slot stays set.
    assert!(base.restituted_calls.contains_key(&fx.else_def_call));
    for rid in [fx.else_arm_err1, fx.else_def_region] {
        let mut bad = base.clone();
        bad.regions.get_mut(rid).expect("handler").entry_ops.clear();
        assert!(verify_rc_balance(&fx.module, &bad).is_err());
    }
    Ok(())
}
