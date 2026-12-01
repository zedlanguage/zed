//! Positive and negative verification tests for `ElseHandle` nodes that
//! dismantle multiple independent outer aggregates (`a.xs` and `b.ys`) into
//! distinct owned call slots with per-aggregate residual shells and refills.

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParamSpec, PrimOp,
    RcOp, RcPlanError, RegionId, RegionKind, ShellRefill, ValueId, ZirModule, ZirType,
    plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

struct MultiShellIds {
    module: ZirModule,
    f_xs: SymId,
    f_ys: SymId,
    eb_drop: RegionId,
    call_drop: NodeId,
    ha_drop: RegionId,
    def_mix: RegionId,
    mb_ys: ValueId,
    get_a_drop: NodeId,
    get_b_drop: NodeId,
    a_drop: ValueId,
    b_drop: ValueId,
    v_a_xs_drop: ValueId,
    eh_refill: NodeId,
    ha_refill: RegionId,
    b_refill: ValueId,
    c_unrelated: ValueId,
    call_refill: NodeId,
}

fn emit_two_arg_fallible_callee(
    b: &mut ModuleBuilder,
    interner: &mut Interner,
    err_sym: SymId,
    arr_f: &EdgeFact,
    bool_f: &EdgeFact,
    ret_f: &EdgeFact,
    sp: Span,
) -> Result<FuncId, Box<dyn Error>> {
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));
    let (fid, body, ps) = b.begin_function(
        interner.intern("combine_two"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        false,
        sp,
    )?;
    let (br_err, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_err) = b.emit_const(br_err, ConstVal::Atom(err_sym), err_f, sp)?;
    b.set_region_results(br_err, &[c_err])?;

    let (br_ok, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cat) = b.emit_prim(
        br_ok,
        PrimOp::ArrayConcat,
        &[ps[0], ps[1]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(br_ok, &[cat])?;

    let (_, g) = b.emit_gamma(
        body,
        ps[2],
        &[],
        &[br_err, br_ok],
        std::slice::from_ref(ret_f),
        sp,
    )?;
    b.set_region_results(body, &[g[0]])?;
    Ok(fid)
}

#[expect(
    clippy::too_many_lines,
    reason = "constructs planner-produced multi-shell ElseHandle fixtures for drop, refill, mixed, and default-arm cases"
)]
fn build_multi_shell_module() -> Result<MultiShellIds, Box<dyn Error>> {
    let mut interner = Interner::new();
    let f_xs = interner.intern("xs");
    let f_ys = interner.intern("ys");
    let f_pad = interner.intern("pad");
    let err_sym = interner.intern("err");
    let sp = Span::synthetic();

    let arr_t = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_t.clone());
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let int_f = EdgeFact::typed(ZirType::Int);
    let err_f = EdgeFact::typed(ZirType::Atom(Some(err_sym)));
    let ret_f = EdgeFact::typed(ZirType::Union(vec![
        arr_t.clone(),
        ZirType::Atom(Some(err_sym)),
    ]));
    let rec_a_t = ZirType::Record(vec![(f_xs, arr_t.clone()), (f_pad, arr_t.clone())]);
    let rec_b_t = ZirType::Record(vec![(f_ys, arr_t.clone()), (f_pad, arr_t.clone())]);
    let rec_a_f = EdgeFact::typed(rec_a_t.clone());
    let rec_b_f = EdgeFact::typed(rec_b_t.clone());
    let pair_rec_f = EdgeFact::typed(ZirType::Tuple(vec![rec_a_t, rec_b_t]));

    let mut b = ModuleBuilder::new();
    let callee =
        emit_two_arg_fallible_callee(&mut b, &mut interner, err_sym, &arr_f, &bool_f, &ret_f, sp)?;

    // 1. Two distinct owned records `a` and `b`, taking `a.xs` and `b.ys` into distinct owned call
    //    slots with a constant handler and ordinary terminal drops on both parent records.
    let (entry_fid, r_drop, p_drop) = b.begin_function(
        interner.intern("two_shell_terminal_drop"),
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(entry_fid);
    let (_, a_drop) = b.emit_prim(
        r_drop,
        PrimOp::RecordMake,
        &[p_drop[0], p_drop[1]],
        rec_a_f.clone(),
        sp,
    )?;
    let (_, b_drop) = b.emit_prim(
        r_drop,
        PrimOp::RecordMake,
        &[p_drop[2], p_drop[3]],
        rec_b_f.clone(),
        sp,
    )?;
    let (eb_drop, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (get_a_drop, v_a_xs_drop) = b.emit_prim(
        eb_drop,
        PrimOp::RecordGet(f_xs),
        &[a_drop],
        arr_f.clone(),
        sp,
    )?;
    let (get_b_drop, v_b_ys_drop) = b.emit_prim(
        eb_drop,
        PrimOp::RecordGet(f_ys),
        &[b_drop],
        arr_f.clone(),
        sp,
    )?;
    let (call_drop, call_drop_res) = b.emit_apply(
        eb_drop,
        ApplyTarget::Direct(callee),
        &[v_a_xs_drop, v_b_ys_drop, p_drop[4]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb_drop, &[call_drop_res[0]])?;
    let (ha_drop, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_f.clone())])?;
    let (_, k0) = b.emit_const(ha_drop, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
    let (_, empty_arr) = b.emit_prim(ha_drop, PrimOp::ArrayMake, &[k0], arr_f.clone(), sp)?;
    b.set_region_results(ha_drop, &[empty_arr])?;
    let (_, eh_drop_out) = b.emit_else_handle(
        r_drop,
        eb_drop,
        &[ElseArm {
            atom: err_sym,
            handler: ha_drop,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, drop_len) = b.emit_prim(r_drop, PrimOp::ArrayLen, &[eh_drop_out[0]], int_f, sp)?;
    b.set_region_results(r_drop, &[drop_len])?;

    // 2. Two distinct owned records BOTH refilled in the handler (ShellRefill + RecordWith).
    let (_, r_refill, p_refill) = b.begin_function(
        interner.intern("two_shell_both_refill"),
        &[
            ParamSpec::new(rec_a_f.clone()),
            ParamSpec::new(rec_b_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(rec_a_f.clone()),
        ],
        false,
        sp,
    )?;
    let (eb_refill, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ra_xs) = b.emit_prim(
        eb_refill,
        PrimOp::RecordGet(f_xs),
        &[p_refill[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, rb_ys) = b.emit_prim(
        eb_refill,
        PrimOp::RecordGet(f_ys),
        &[p_refill[1]],
        arr_f.clone(),
        sp,
    )?;
    let (call_refill, rc_res) = b.emit_apply(
        eb_refill,
        ApplyTarget::Direct(callee),
        &[ra_xs, rb_ys, p_refill[2]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb_refill, &[rc_res[0]])?;
    let (ha_refill, _) =
        b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_f.clone())])?;
    let (_, ha_xs) = b.emit_prim(
        ha_refill,
        PrimOp::RecordGet(f_xs),
        &[p_refill[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, ha_ys) = b.emit_prim(
        ha_refill,
        PrimOp::RecordGet(f_ys),
        &[p_refill[1]],
        arr_f.clone(),
        sp,
    )?;
    let (_, ha_cat) = b.emit_prim(
        ha_refill,
        PrimOp::ArrayConcat,
        &[ha_xs, ha_ys],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(ha_refill, &[ha_cat])?;
    let (eh_refill, eh_ref_out) = b.emit_else_handle(
        r_refill,
        eb_refill,
        &[ElseArm {
            atom: err_sym,
            handler: ha_refill,
        }],
        None,
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, a_up) = b.emit_prim(
        r_refill,
        PrimOp::RecordWith(f_xs),
        &[p_refill[0], eh_ref_out[0]],
        rec_a_f.clone(),
        sp,
    )?;
    let (_, b_up) = b.emit_prim(
        r_refill,
        PrimOp::RecordWith(f_ys),
        &[p_refill[1], eh_ref_out[0]],
        rec_b_f.clone(),
        sp,
    )?;
    let (_, pair_up) = b.emit_prim(r_refill, PrimOp::TupleMake, &[a_up, b_up], pair_rec_f, sp)?;
    b.set_region_results(r_refill, &[pair_up])?;

    // 3. Mixed two-shell with `default_arm`: handler reads only `a.xs` (ShellRefill on `a`,
    //    plain Restitute+Drop on `b`), parent refills `a` with RecordWith and drops `b` via DropResidual.
    let (_, r_mix, p_mix) = b.begin_function(
        interner.intern("two_shell_mixed_default"),
        &[
            ParamSpec::new(rec_a_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(bool_f),
        ],
        false,
        sp,
    )?;
    let (_, b_mix) = b.emit_prim(
        r_mix,
        PrimOp::RecordMake,
        &[p_mix[1], p_mix[2]],
        rec_b_f,
        sp,
    )?;
    let (eb_mix, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, ma_xs) = b.emit_prim(
        eb_mix,
        PrimOp::RecordGet(f_xs),
        &[p_mix[0]],
        arr_f.clone(),
        sp,
    )?;
    let (_, mb_ys) = b.emit_prim(eb_mix, PrimOp::RecordGet(f_ys), &[b_mix], arr_f.clone(), sp)?;
    let (_, mc_res) = b.emit_apply(
        eb_mix,
        ApplyTarget::Direct(callee),
        &[ma_xs, mb_ys, p_mix[3]],
        std::slice::from_ref(&ret_f),
        sp,
    )?;
    b.set_region_results(eb_mix, &[mc_res[0]])?;
    let (def_mix, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(err_f)])?;
    let (_, def_xs) = b.emit_prim(
        def_mix,
        PrimOp::RecordGet(f_xs),
        &[p_mix[0]],
        arr_f.clone(),
        sp,
    )?;
    b.set_region_results(def_mix, &[def_xs])?;
    let (_, eh_mix_out) = b.emit_else_handle(
        r_mix,
        eb_mix,
        &[],
        Some(def_mix),
        &[],
        std::slice::from_ref(&arr_f),
        sp,
    )?;
    let (_, mix_up) = b.emit_prim(
        r_mix,
        PrimOp::RecordWith(f_xs),
        &[p_mix[0], eh_mix_out[0]],
        rec_a_f,
        sp,
    )?;
    b.set_region_results(r_mix, &[mix_up])?;

    Ok(MultiShellIds {
        module: b.finish(),
        f_xs,
        f_ys,
        eb_drop,
        call_drop,
        ha_drop,
        def_mix,
        mb_ys,
        get_a_drop,
        get_b_drop,
        a_drop,
        b_drop,
        v_a_xs_drop,
        eh_refill,
        ha_refill,
        b_refill: p_refill[1],
        c_unrelated: p_refill[3],
        call_refill,
    })
}

#[test]
fn planner_emits_and_verifier_accepts_two_independent_outer_else_shells() -> TestRes {
    let ids = build_multi_shell_module()?;
    let plan = plan_module_rc(&ids.module)?;
    verify_rc_balance(&ids.module, &plan)?;

    // Confirm both outer records were dismantled inside `eb_drop` into distinct call slots.
    let a_takes = plan
        .node(ids.get_a_drop)
        .expect("get_a_drop")
        .pre
        .iter()
        .filter(|op| matches!(op, RcOp::DismantleTake { agg, .. } if *agg == ids.a_drop))
        .count();
    let b_takes = plan
        .node(ids.get_b_drop)
        .expect("get_b_drop")
        .pre
        .iter()
        .filter(|op| matches!(op, RcOp::DismantleTake { agg, .. } if *agg == ids.b_drop))
        .count();
    assert_eq!(a_takes, 1);
    assert_eq!(b_takes, 1);
    assert_eq!(
        plan.restituted_call(ids.call_drop)
            .expect("call_drop restituted")
            .slot_mask,
        0b11
    );
    assert_eq!(
        plan.restituted_call(ids.call_refill)
            .expect("call_refill restituted")
            .slot_mask,
        0b11
    );
    assert_eq!(plan.region_refills(ids.ha_refill).len(), 2);
    assert!(plan.rc_stats().drop_residuals >= 3);
    Ok(())
}

#[test]
fn verifier_rejects_duplicate_slot_take_and_multi_shell_forgeries() -> TestRes {
    let ids = build_multi_shell_module()?;
    let base = plan_module_rc(&ids.module)?;
    verify_rc_balance(&ids.module, &base)?;

    // 1. Taking the same aggregate slot twice inside ElseBody must be rejected.
    let mut bad = base.clone();
    bad.node_ops
        .get_mut(ids.get_a_drop)
        .expect("get_a_drop")
        .pre
        .push(RcOp::DismantleTake {
            agg: ids.a_drop,
            field_index: 0,
            slot_mask: 1,
            dst: ids.v_a_xs_drop,
        });
    assert!(matches!(
        verify_rc_balance(&ids.module, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 2. ShellRefill targeting an unrelated third aggregate `c` not dismantled in ElseBody.
    let mut bad = base.clone();
    bad.refill_sites.get_mut(&ids.ha_refill).expect("ha_refill")[1] = ShellRefill {
        agg: ids.c_unrelated,
        value: ids.v_a_xs_drop,
        field_name: Some(ids.f_xs),
        field_index: 0,
        slot_mask: 1,
    };
    assert!(matches!(
        verify_rc_balance(&ids.module, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 3. Parent loses uniqueness on second outer shell (`b_refill`) before ElseHandle.
    let mut bad = base.clone();
    bad.node_ops
        .get_mut(ids.eh_refill)
        .expect("eh_refill")
        .pre
        .push(RcOp::Dup(ids.b_refill));
    assert!(matches!(
        verify_rc_balance(&ids.module, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 4. Handler refills both `a` and `b` but omits the re-take on `b` (inconsistent shell exit).
    let mut bad = base.clone();
    for nid in bad
        .regions
        .get(ids.ha_refill)
        .expect("ha_refill")
        .node_order
        .clone()
    {
        bad.node_ops
            .get_mut(nid)
            .expect("node")
            .pre
            .retain(|op| !matches!(op, RcOp::DismantleTake { agg, .. } if *agg == ids.b_refill));
    }
    assert!(matches!(
        verify_rc_balance(&ids.module, &bad),
        Err(RcPlanError::InvalidDismantle { .. })
    ));

    // 5. Explicit arm and default arm omitting Restitute+Drop while restituted_calls keeps the bit.
    for (rid, val) in [(ids.ha_drop, ids.v_a_xs_drop), (ids.def_mix, ids.mb_ys)] {
        let mut bad = base.clone();
        bad.regions
            .get_mut(rid)
            .expect("handler")
            .entry_ops
            .retain(|op| {
                !matches!(op, RcOp::Restitute { value, .. } if *value == val)
                    && *op != RcOp::Drop(val)
            });
        assert!(matches!(
            verify_rc_balance(&ids.module, &bad),
            Err(RcPlanError::InvalidRestitution { .. })
        ));
    }

    let _ = (ids.eb_drop, ids.f_ys);
    Ok(())
}
