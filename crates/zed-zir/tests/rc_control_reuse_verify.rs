//! Tests for `Gamma`/`Theta`/`ElseHandle`/`PortCall` RC reconciliation, Perceus
//! in-place `TryReuse` pairing, and `apply_alias_facts` alias refinement.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder,
    OwnershipMode, ParamSpec, PortOp, PrimOp, RcOp, RegionKind, ReuseLayout, ZirType,
    apply_alias_facts, plan_module_rc, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn bounded_int_fact(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

#[test]
fn gamma_asymmetric_branch_drops_and_borrowed_fast_path() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("gamma_rc");
    let syn = Span::synthetic();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let u64_f = bounded_int_fact(0, i64::MAX);

    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()), // p[1]: returned in br0, unused in br1 -> Owned + Drop in br1!
            ParamSpec::new(arr_f.clone()), // p[2]: only ArrayLen in both arms -> Borrowed (0 RC)!
        ],
        true,
        syn,
    )?;

    let (br0, bp0) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, l0) = b.emit_prim(br0, PrimOp::ArrayLen, &[bp0[1]], u64_f.clone(), syn)?;
    b.set_region_results(br0, &[bp0[0], l0])?;

    let (br1, bp1) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(arr_f.clone())],
    )?;
    let (_, fresh) = b.emit_const(br1, ConstVal::Str("alt".to_owned()), str_f.clone(), syn)?;
    let (_, l1) = b.emit_prim(br1, PrimOp::ArrayLen, &[bp1[1]], u64_f.clone(), syn)?;
    b.set_region_results(br1, &[fresh, l1])?;

    let (_, gam) = b.emit_gamma(
        r0,
        p[0],
        &[p[1], p[2]],
        &[br0, br1],
        &[str_f.clone(), u64_f.clone()],
        syn,
    )?;
    b.set_region_results(r0, &[gam[0], gam[1]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(
        plan.func_params(fid),
        &[
            OwnershipMode::Borrowed,
            OwnershipMode::Owned,
            OwnershipMode::Borrowed,
        ]
    );
    assert!(plan.region(br0).is_some_and(|r| r.entry_ops.is_empty()));
    assert_eq!(
        plan.region(br1).map(|r| &r.entry_ops[..]),
        Some(&[RcOp::Drop(bp1[0])][..])
    );
    Ok(())
}

#[test]
fn theta_loop_carried_invariance_drop_and_in_place_reuse() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("theta_rc");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let pair_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (_, r0, p) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(pair_f.clone()), // swapped in-place every iteration via TryReuse!
            ParamSpec::new(str_f.clone()),  // loop-invariant passthrough (0 Dup, 0 Drop!)
            ParamSpec::new(str_f.clone()),  // replaced every iteration -> entry_ops Drop!
        ],
        true,
        syn,
    )?;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(pair_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, cont) = b.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), syn)?;
    let (_, fst) = b.emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], str_f.clone(), syn)?;
    let (_, snd) = b.emit_prim(tb, PrimOp::TupleGet(1), &[tp[0]], str_f.clone(), syn)?;
    let (n_swap, swapped) = b.emit_prim(tb, PrimOp::TupleMake, &[snd, fst], pair_f.clone(), syn)?;
    let (_, _eq) = b.emit_prim(tb, PrimOp::Eq, &[tp[1], tp[1]], bool_f.clone(), syn)?;
    let (_, next_s) = b.emit_const(tb, ConstVal::Str("next".to_owned()), str_f.clone(), syn)?;
    b.set_region_results(tb, &[cont, swapped, tp[1], next_s])?;

    let (_, th) = b.emit_theta(
        r0,
        tb,
        &[p[0], p[1], p[2]],
        &[pair_f.clone(), str_f.clone(), str_f.clone()],
        syn,
    )?;
    b.set_region_results(r0, &[th[0], th[1], th[2]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    assert_eq!(
        plan.node(n_swap).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: tp[0],
                target_node: n_swap,
            }][..]
        )
    );
    assert_eq!(
        plan.region(tb).map(|r| &r.entry_ops[..]),
        Some(&[RcOp::Drop(tp[2])][..])
    );
    Ok(())
}

#[test]
fn else_handle_and_port_calls_balance_across_all_arms() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("else_ports");
    let a_div = interner.intern("divByZero");
    let a_wrap = interner.intern("wrapped");
    let p_in = interner.intern("stdin");
    let p_out = interner.intern("stdout");
    let p_sync = interner.intern("rpc");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let atom_any = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (_, r0, p) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(str_f.clone()),
            ParamSpec::typed(None, ZirType::State(p_in)),
            ParamSpec::typed(None, ZirType::State(p_out)),
            ParamSpec::typed(None, ZirType::State(p_sync)),
        ],
        true,
        syn,
    )?;

    // ElseHandle: body returns forwarded Str; arm1 drops unused atom & Str; default reuses atom payload!
    let (eb, ep) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(eb, &[ep[0]])?;

    let (eh1, ehp1) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, fb) = b.emit_const(
        eh1,
        ConstVal::Str("fallback".to_owned()),
        str_f.clone(),
        syn,
    )?;
    b.set_region_results(eh1, &[fb])?;

    let (eh_def, ehpd) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(atom_any.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    let (_, pay) = b.emit_prim(eh_def, PrimOp::AtomPayload, &[ehpd[0]], str_f.clone(), syn)?;
    let (_, _rewrap) = b.emit_prim(
        eh_def,
        PrimOp::AtomWrap(a_wrap),
        &[pay],
        atom_any.clone(),
        syn,
    )?;
    b.set_region_results(eh_def, &[ehpd[1]])?;

    let (_, eh_out) = b.emit_else_handle(
        r0,
        eb,
        &[ElseArm {
            atom: a_div,
            handler: eh1,
        }],
        Some(eh_def),
        &[p[0]],
        std::slice::from_ref(&str_f),
        syn,
    )?;

    // PortCall Read -> Push (last-use move, 0 Dup) -> Sync (State tokens emit 0 RC).
    let (_, rd) = b.emit_port_call(
        r0,
        p_in,
        PortOp::Read,
        &[p[1]],
        &[str_f.clone(), EdgeFact::typed(ZirType::State(p_in))],
        syn,
    )?;
    let (n_push, ps) = b.emit_port_call(
        r0,
        p_out,
        PortOp::Push,
        &[p[2], rd[0]],
        &[EdgeFact::typed(ZirType::State(p_out))],
        syn,
    )?;
    let (_, sy) = b.emit_port_call(
        r0,
        p_sync,
        PortOp::Sync,
        &[p[3], eh_out[0]],
        &[EdgeFact::typed(ZirType::State(p_sync)), str_f.clone()],
        syn,
    )?;
    b.set_region_results(r0, &[sy[1], rd[1], ps[0], sy[0]])?;

    let m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    // ElseHandle forwarded params stay Borrowed (only caught atom ehp1[0] is dropped in eh1).
    assert_eq!(
        plan.region(eh1).map(|r| &r.entry_ops[..]),
        Some(&[RcOp::Drop(ehp1[0])][..])
    );
    assert_eq!(
        plan.region(eb).map(|r| &r.exit_ops[..]),
        Some(&[RcOp::Dup(ep[0])][..])
    );
    assert_eq!(
        plan.region(eh_def).map(|r| &r.exit_ops[..]),
        Some(&[RcOp::Dup(ehpd[1])][..])
    );
    assert!(plan.node(n_push).is_some_and(|n| n.pre.is_empty()));
    Ok(())
}

#[test]
fn reuse_pairs_tuple_array_atom_closure_and_respects_barriers_and_shared() -> TestRes {
    let mut interner = Interner::new();
    let f_main = interner.intern("reuse_matrix");
    let a_tag = interner.intern("err");
    let p_out = interner.intern("stdout");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let tup1_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str]));
    let arr2_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let atom_any = EdgeFact::typed(ZirType::Atom(None));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Str],
    });

    // ReuseLayout compatibility checks.
    assert!(ReuseLayout::Tuple(1).is_compatible(ReuseLayout::AtomPayload));
    assert!(ReuseLayout::Tuple(2).is_compatible(ReuseLayout::Array(2)));
    assert!(!ReuseLayout::Tuple(2).is_compatible(ReuseLayout::Closure(2)));
    assert!(ReuseLayout::Closure(1).is_compatible(ReuseLayout::Closure(1)));

    let mut b = ModuleBuilder::new();
    let (_, r0, p) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::typed(None, ZirType::State(p_out)),
        ],
        true,
        syn,
    )?;

    // 1. Cross-kind Tuple(1) -> AtomWrap(1) reuse + pure intervening PrimOp.
    let (_, s0) = b.emit_const(r0, ConstVal::Str("v0".to_owned()), str_f.clone(), syn)?;
    let (_, t1) = b.emit_prim(r0, PrimOp::TupleMake, &[s0], tup1_f.clone(), syn)?;
    let (_, x0) = b.emit_prim(r0, PrimOp::TupleGet(0), &[t1], str_f.clone(), syn)?;
    let (_, _pure_not) = b.emit_prim(r0, PrimOp::Not, &[p[0]], bool_f.clone(), syn)?;
    let (n_aw, v_aw) = b.emit_prim(r0, PrimOp::AtomWrap(a_tag), &[x0], atom_any.clone(), syn)?;

    // 2. Array(2) propagated into Gamma branch and reused in-place.
    let (_, s1) = b.emit_const(r0, ConstVal::Str("a1".to_owned()), str_f.clone(), syn)?;
    let (_, s2) = b.emit_const(r0, ConstVal::Str("a2".to_owned()), str_f.clone(), syn)?;
    let (_, a_init) = b.emit_prim(r0, PrimOp::ArrayMake, &[s1, s2], arr2_f.clone(), syn)?;
    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr2_f.clone())])?;
    let (_, u0) = b.emit_const(
        br0,
        ConstVal::Int(Int::from(0)),
        bounded_int_fact(0, 1),
        syn,
    )?;
    let (_, e0) = b.emit_prim(br0, PrimOp::ArrayGet, &[bp0[0], u0], str_f.clone(), syn)?;
    let (_, e1) = b.emit_const(br0, ConstVal::Str("new".to_owned()), str_f.clone(), syn)?;
    let (n_arr_reuse, a_new) =
        b.emit_prim(br0, PrimOp::ArrayMake, &[e0, e1], arr2_f.clone(), syn)?;
    b.set_region_results(br0, &[a_new])?;
    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(arr2_f.clone())])?;
    b.set_region_results(br1, &[bp1[0]])?;
    let (_, g_arr) = b.emit_gamma(
        r0,
        p[0],
        &[a_init],
        &[br0, br1],
        std::slice::from_ref(&arr2_f),
        syn,
    )?;

    // 3. Closure(1) -> Closure(1) reuse.
    let (_, cap1) = b.emit_const(r0, ConstVal::Str("c1".to_owned()), str_f.clone(), syn)?;
    let (rl1, pl1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(rl1, &[pl1[0]])?;
    let (_, cl1) = b.emit_lambda(r0, rl1, 0, 1, &[cap1], fn_f.clone(), syn)?;
    let (_, cap2) = b.emit_const(r0, ConstVal::Str("c2".to_owned()), str_f.clone(), syn)?;
    let (rl2, pl2) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(rl2, &[pl2[0]])?;
    let (n_cl2, cl2) = b.emit_lambda(r0, rl2, 0, 1, &[cap2], fn_f.clone(), syn)?;

    // 4. Barrier (PortCall) flushes reuse pool so drop stays prompt before PortCall!
    let (_, sb) = b.emit_const(r0, ConstVal::Str("sb".to_owned()), str_f.clone(), syn)?;
    let (n_tb, tb_v) = b.emit_prim(r0, PrimOp::TupleMake, &[sb], tup1_f.clone(), syn)?;
    let (_, pmsg) = b.emit_const(r0, ConstVal::Str("io".to_owned()), str_f.clone(), syn)?;
    let (_, st_out) = b.emit_port_call(
        r0,
        p_out,
        PortOp::Push,
        &[p[1], pmsg],
        &[EdgeFact::typed(ZirType::State(p_out))],
        syn,
    )?;
    let (_, sc) = b.emit_const(r0, ConstVal::Str("sc".to_owned()), str_f.clone(), syn)?;
    let (n_tc, tc_v) = b.emit_prim(r0, PrimOp::TupleMake, &[sc], tup1_f.clone(), syn)?;

    // 5. Duplicated (Shared) tuple must NOT emit TryReuse; Theta ArrayMake(2) propagates layout & reuses!
    let (_, sd) = b.emit_const(r0, ConstVal::Str("sd".to_owned()), str_f.clone(), syn)?;
    let (_, t_dup) = b.emit_prim(r0, PrimOp::TupleMake, &[sd], tup1_f.clone(), syn)?;
    let (_, t_hold) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[t_dup],
        EdgeFact::typed(ZirType::Tuple(vec![ZirType::Tuple(vec![ZirType::Str])])),
        syn,
    )?;
    let (n_rd_sh, s_from_sh) =
        b.emit_prim(r0, PrimOp::TupleGet(0), &[t_dup], str_f.clone(), syn)?;
    let (n_after_sh, t_after_sh) =
        b.emit_prim(r0, PrimOp::TupleMake, &[s_from_sh], tup1_f.clone(), syn)?;

    let (_, ta0) = b.emit_const(r0, ConstVal::Str("ta0".to_owned()), str_f.clone(), syn)?;
    let (_, ta1) = b.emit_const(r0, ConstVal::Str("ta1".to_owned()), str_f.clone(), syn)?;
    let (_, t_arr_init) = b.emit_prim(r0, PrimOp::ArrayMake, &[ta0, ta1], arr2_f.clone(), syn)?;
    let (r_ta, p_ta) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr2_f.clone())])?;
    let (_, ta_done) = b.emit_const(r_ta, ConstVal::Bool(false), bool_f.clone(), syn)?;
    let (_, ta_u0) = b.emit_const(
        r_ta,
        ConstVal::Int(Int::from(0)),
        bounded_int_fact(0, 1),
        syn,
    )?;
    let (_, ta_e0) = b.emit_prim(
        r_ta,
        PrimOp::ArrayGet,
        &[p_ta[0], ta_u0],
        str_f.clone(),
        syn,
    )?;
    let (_, ta_e1) = b.emit_const(r_ta, ConstVal::Str("next".to_owned()), str_f.clone(), syn)?;
    let (n_ta_reuse, ta_next) = b.emit_prim(
        r_ta,
        PrimOp::ArrayMake,
        &[ta_e0, ta_e1],
        arr2_f.clone(),
        syn,
    )?;
    b.set_region_results(r_ta, &[ta_done, ta_next])?;
    let (_, ta_out) = b.emit_theta(r0, r_ta, &[t_arr_init], std::slice::from_ref(&arr2_f), syn)?;

    b.set_region_results(
        r0,
        &[
            v_aw, g_arr[0], cl2, tc_v, t_hold, t_after_sh, ta_out[0], st_out[0],
        ],
    )?;

    let mut m = b.finish();
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;

    assert_eq!(
        plan.node(n_aw).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: t1,
                target_node: n_aw,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_arr_reuse).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: bp0[0],
                target_node: n_arr_reuse,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_cl2).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: cl1,
                target_node: n_cl2,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_ta_reuse).map(|n| &n.pre[..]),
        Some(
            &[RcOp::TryReuse {
                from: p_ta[0],
                target_node: n_ta_reuse,
            }][..]
        )
    );
    assert_eq!(
        plan.node(n_tb).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(tb_v)][..])
    );
    assert!(plan.node(n_tc).is_some_and(|n| n.pre.is_empty()));
    assert_eq!(
        plan.node(n_rd_sh).map(|n| &n.post[..]),
        Some(&[RcOp::Drop(t_dup)][..])
    );
    assert!(plan.node(n_after_sh).is_some_and(|n| n.pre.is_empty()));
    apply_alias_facts(&mut m, &plan);
    assert_eq!(m.edge_fact(v_aw).map(|f| f.alias), Some(AliasClass::Unique));
    assert_eq!(
        m.edge_fact(g_arr[0]).map(|f| f.alias),
        Some(AliasClass::Unique)
    );
    assert_eq!(
        m.edge_fact(t_dup).map(|f| f.alias),
        Some(AliasClass::Shared)
    );
    Ok(())
}
