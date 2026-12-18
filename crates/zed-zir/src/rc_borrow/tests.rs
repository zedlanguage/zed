//! Unit tests covering projected-field borrow demand and all RVSDG node kinds
//! in [`super::infer_borrows`].

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::builder::ModuleBuilder;
use crate::facts::{DomainSummary, EdgeFact, IntInterval};
use crate::ir::{
    ApplyTarget, ConstVal, ElseArm, ForkMode, IdSpan, JoinMode, NodeKind, PortOp, PrimOp,
    RegionKind,
};
use crate::rc_borrow::infer_borrows;
use crate::rc_plan::OwnershipMode;
use crate::{ParamSpec, ZirType};

type TestRes = Result<(), Box<dyn Error>>;

fn scalar_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0),
        Int::from(1000),
    )))
}

fn arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn rec_arr_fact() -> EdgeFact {
    EdgeFact::typed(ZirType::Record(vec![(
        zed_intern::SymId(0),
        ZirType::Array(Box::new(ZirType::Int)),
    )]))
}

#[test]
fn proj_theta_mut_promotes_and_readonly_stays_borrowed() -> TestRes {
    let mut interner = Interner::new();
    let f_mut = interner.intern("theta_mut");
    let f_ro = interner.intern("theta_ro");
    let syn = Span::synthetic();
    let int_f = scalar_int();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = arr_fact();
    let rec_f = rec_arr_fact();

    let mut b = ModuleBuilder::new();

    // Mutated projected field through Theta (both param->inp and out->res).
    let (fid_mut, r_mut, p_mut) =
        b.begin_function(f_mut, &[ParamSpec::new(rec_f.clone())], false, syn)?;
    let (_, xs) = b.emit_prim(
        r_mut,
        PrimOp::RecordGet(zed_intern::SymId(0)),
        &[p_mut[0]],
        arr_f.clone(),
        syn,
    )?;
    let (_, init_s) = b.emit_const(r_mut, ConstVal::Int(Int::from(3)), int_f.clone(), syn)?;
    let (r_body, bp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, c0) = b.emit_const(r_body, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, c1) = b.emit_const(r_body, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, c_false) = b.emit_const(r_body, ConstVal::Bool(false), bool_f.clone(), syn)?;
    let (_, xs_m) = b.emit_prim(
        r_body,
        PrimOp::ArraySet,
        &[bp[0], c0, c1],
        arr_f.clone(),
        syn,
    )?;
    b.set_region_results(r_body, &[c_false, xs_m, bp[1]])?;
    let (n_theta, t_outs) = b.emit_theta(
        r_mut,
        r_body,
        &[xs, init_s],
        &[arr_f.clone(), int_f.clone()],
        syn,
    )?;
    let (_, o0) = b.emit_const(r_mut, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, o2) = b.emit_const(r_mut, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, xs_final) = b.emit_prim(
        r_mut,
        PrimOp::ArraySet,
        &[t_outs[0], o0, o2],
        arr_f.clone(),
        syn,
    )?;
    b.set_region_results(r_mut, &[xs_final])?;

    // Read-only projected field through Theta must stay Borrowed.
    let (fid_ro, r_ro, p_ro) = b.begin_function(f_ro, &[ParamSpec::new(rec_f)], false, syn)?;
    let (_, xs_ro) = b.emit_prim(
        r_ro,
        PrimOp::RecordGet(zed_intern::SymId(0)),
        &[p_ro[0]],
        arr_f.clone(),
        syn,
    )?;
    let (r_ro_body, rbp) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(arr_f.clone())])?;
    let (_, _len) = b.emit_prim(r_ro_body, PrimOp::ArrayLen, &[rbp[0]], int_f.clone(), syn)?;
    let (_, c_false2) = b.emit_const(r_ro_body, ConstVal::Bool(false), bool_f, syn)?;
    b.set_region_results(r_ro_body, &[c_false2, rbp[0]])?;
    let (_, ro_outs) = b.emit_theta(r_ro, r_ro_body, &[xs_ro], &[arr_f], syn)?;
    let (_, out_len) = b.emit_prim(r_ro, PrimOp::ArrayLen, &[ro_outs[0]], int_f, syn)?;
    b.set_region_results(r_ro, &[out_len])?;

    let m = b.finish();
    let plan = infer_borrows(&m)?;
    assert_eq!(plan.func_params(fid_mut), &[OwnershipMode::Owned]);
    assert_eq!(plan.func_params(fid_ro), &[OwnershipMode::Borrowed]);
    assert_eq!(
        plan.region_params(r_body),
        &[OwnershipMode::Owned, OwnershipMode::Borrowed]
    );
    assert_eq!(
        plan.node_inputs(n_theta),
        &[OwnershipMode::Owned, OwnershipMode::Borrowed]
    );
    Ok(())
}

#[test]
fn proj_gamma_and_else_handle_demand_and_siblings() -> TestRes {
    let mut interner = Interner::new();
    let f_gam = interner.intern("gamma_proj");
    let f_els = interner.intern("else_proj");
    let sym_err = interner.intern("err");
    let syn = Span::synthetic();
    let int_f = scalar_int();
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);
    let atom_f = EdgeFact::typed(ZirType::Atom(Some(sym_err)));
    let arr_f = arr_fact();
    let rec_f = rec_arr_fact();

    let mut b = ModuleBuilder::new();

    // Gamma with 2 branches forwarding RC array, RC string, and scalar int.
    let (fid_g, r_g, p_g) = b.begin_function(
        f_gam,
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(rec_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        false,
        syn,
    )?;
    let (_, xs_g) = b.emit_prim(
        r_g,
        PrimOp::RecordGet(zed_intern::SymId(0)),
        &[p_g[1]],
        arr_f.clone(),
        syn,
    )?;
    let br_specs = [
        ParamSpec::new(arr_f.clone()),
        ParamSpec::new(str_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &br_specs)?;
    let (_, i0) = b.emit_const(br0, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, i1) = b.emit_const(br0, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, mut0) = b.emit_prim(br0, PrimOp::ArraySet, &[bp0[0], i0, i1], arr_f.clone(), syn)?;
    b.set_region_results(br0, &[mut0, bp0[1]])?;

    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &br_specs)?;
    b.set_region_results(br1, &[bp1[0], bp1[1]])?;

    let (n_gam, g_outs) = b.emit_gamma(
        r_g,
        p_g[0],
        &[xs_g, p_g[2], p_g[3]],
        &[br0, br1],
        &[arr_f.clone(), str_f],
        syn,
    )?;
    let (_, o0) = b.emit_const(r_g, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, o9) = b.emit_const(r_g, ConstVal::Int(Int::from(9)), int_f.clone(), syn)?;
    let (_, g_fin) = b.emit_prim(
        r_g,
        PrimOp::ArraySet,
        &[g_outs[0], o0, o9],
        arr_f.clone(),
        syn,
    )?;
    b.set_region_results(r_g, &[g_fin, g_outs[1]])?;

    // ElseHandle with body + 1 arm + default arm forwarding two projected arrays.
    let (fid_e, r_e, p_e) = b.begin_function(
        f_els,
        &[ParamSpec::new(rec_f.clone()), ParamSpec::new(rec_f)],
        false,
        syn,
    )?;
    let (_, a1) = b.emit_prim(
        r_e,
        PrimOp::RecordGet(zed_intern::SymId(0)),
        &[p_e[0]],
        arr_f.clone(),
        syn,
    )?;
    let (_, a2) = b.emit_prim(
        r_e,
        PrimOp::RecordGet(zed_intern::SymId(0)),
        &[p_e[1]],
        arr_f.clone(),
        syn,
    )?;
    let (_, sc_e) = b.emit_const(r_e, ConstVal::Int(Int::from(5)), int_f.clone(), syn)?;
    let (r_eb, ebp) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(arr_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, e0) = b.emit_const(r_eb, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, e1) = b.emit_const(r_eb, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, eb_mut) = b.emit_prim(
        r_eb,
        PrimOp::ArraySet,
        &[ebp[0], e0, e1],
        arr_f.clone(),
        syn,
    )?;
    b.set_region_results(r_eb, &[eb_mut, ebp[2]])?;

    let h_specs = [
        ParamSpec::new(atom_f),
        ParamSpec::new(arr_f.clone()),
        ParamSpec::new(arr_f.clone()),
        ParamSpec::new(int_f.clone()),
    ];
    let (r_arm, ap) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    b.set_region_results(r_arm, &[ap[1], ap[3]])?;

    let (r_def, dp) = b.create_region(RegionKind::ElseHandler, &h_specs)?;
    let (_, d0) = b.emit_const(r_def, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, d2) = b.emit_const(r_def, ConstVal::Int(Int::from(2)), int_f.clone(), syn)?;
    let (_, def_mut) = b.emit_prim(
        r_def,
        PrimOp::ArraySet,
        &[dp[2], d0, d2],
        arr_f.clone(),
        syn,
    )?;
    b.set_region_results(r_def, &[def_mut, dp[3]])?;

    let arm = ElseArm {
        atom: sym_err,
        handler: r_arm,
    };
    let (n_els, e_outs) = b.emit_else_handle(
        r_e,
        r_eb,
        &[arm],
        Some(r_def),
        &[a1, a2, sc_e],
        &[arr_f.clone(), int_f.clone()],
        syn,
    )?;
    let (_, f0) = b.emit_const(r_e, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, f7) = b.emit_const(r_e, ConstVal::Int(Int::from(7)), int_f, syn)?;
    let (_, e_fin) = b.emit_prim(r_e, PrimOp::ArraySet, &[e_outs[0], f0, f7], arr_f, syn)?;
    b.set_region_results(r_e, &[e_fin])?;

    let m = b.finish();
    let plan = infer_borrows(&m)?;
    assert_eq!(
        plan.func_params(fid_g),
        &[
            OwnershipMode::Borrowed,
            OwnershipMode::Owned,
            OwnershipMode::Owned,
            OwnershipMode::Borrowed,
        ]
    );
    assert_eq!(plan.node_inputs(n_gam)[2], OwnershipMode::Owned);
    assert_eq!(
        plan.func_params(fid_e),
        &[OwnershipMode::Owned, OwnershipMode::Owned]
    );
    assert_eq!(
        plan.node_inputs(n_els),
        &[
            OwnershipMode::Borrowed,
            OwnershipMode::Borrowed,
            OwnershipMode::Borrowed,
        ]
    );
    Ok(())
}

#[test]
fn lambda_indirect_port_parfork_and_nested_tuple_direct_call() -> TestRes {
    let mut interner = Interner::new();
    let f_callee = interner.intern("callee_mut");
    let f_caller = interner.intern("caller_tup");
    let f_misc = interner.intern("misc_ops");
    let port_sym = interner.intern("io");
    let syn = Span::synthetic();
    let int_f = scalar_int();
    let str_f = EdgeFact::typed(ZirType::Str);
    let arr_f = arr_fact();
    let inner_tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]));
    let outer_tup_f = EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Tuple(vec![ZirType::Array(Box::new(ZirType::Int)), ZirType::Int]),
        ZirType::Int,
    ]));

    let mut b = ModuleBuilder::new();

    // Direct call chain through nested TupleGet.
    let (fid_c, r_c, p_c) =
        b.begin_function(f_callee, &[ParamSpec::new(arr_f.clone())], false, syn)?;
    let (_, c0) = b.emit_const(r_c, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, c1) = b.emit_const(r_c, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
    let (_, cm) = b.emit_prim(r_c, PrimOp::ArraySet, &[p_c[0], c0, c1], arr_f.clone(), syn)?;
    b.set_region_results(r_c, &[cm])?;

    let (fid_caller, r_caller, p_caller) =
        b.begin_function(f_caller, &[ParamSpec::new(outer_tup_f)], false, syn)?;
    let (_, inner) = b.emit_prim(
        r_caller,
        PrimOp::TupleGet(0),
        &[p_caller[0]],
        inner_tup_f,
        syn,
    )?;
    let (_, arr) = b.emit_prim(r_caller, PrimOp::TupleGet(0), &[inner], arr_f.clone(), syn)?;
    let (_, call_outs) =
        b.emit_apply(r_caller, ApplyTarget::Direct(fid_c), &[arr], &[arr_f], syn)?;
    b.set_region_results(r_caller, &[call_outs[0]])?;

    // Lambda, Apply::Indirect, PortCall(Push), PortCall(Read), ParFork.
    let (fid_m, r_m, p_m) = b.begin_function(
        f_misc,
        &[
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        false,
        syn,
    )?;
    let (r_lam, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(str_f.clone()), ParamSpec::new(str_f.clone())],
    )?;
    b.set_region_results(r_lam, &[lp[0]])?;
    let (n_lam, lam_v) = b.emit_lambda(r_m, r_lam, 1, 1, &[p_m[1]], str_f.clone(), syn)?;
    let (n_ind, ind_outs) = b.emit_apply(
        r_m,
        ApplyTarget::Indirect,
        &[lam_v, p_m[2]],
        std::slice::from_ref(&str_f),
        syn,
    )?;
    let (n_push, _) = b.emit_port_call(
        r_m,
        port_sym,
        PortOp::Push,
        &[p_m[3], p_m[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    let (n_read, _) = b.emit_port_call(r_m, port_sym, PortOp::Read, &[p_m[4]], &[int_f], syn)?;
    let (r_pf, pf_p) =
        b.create_region(RegionKind::ParForkBranch, &[ParamSpec::new(str_f.clone())])?;
    b.set_region_results(r_pf, &[pf_p[0]])?;
    let (n_pf, _) = b.emit_node(
        r_m,
        NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: IdSpan::EMPTY,
        },
        &[p_m[4]],
        &[str_f],
        syn,
    )?;
    b.set_region_results(r_m, &[ind_outs[0]])?;

    let mut m = b.finish();
    let start = m.region_pool.len() as u32;
    m.region_pool.push(r_pf);
    if let Some(pf_node) = m.nodes.get_mut(n_pf) {
        pf_node.kind = NodeKind::ParFork {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            branches: IdSpan::new(start, 1),
        };
    }

    let plan = infer_borrows(&m)?;
    assert_eq!(plan.func_params(fid_caller), &[OwnershipMode::Owned]);
    assert_eq!(
        plan.func_params(fid_m),
        &[
            OwnershipMode::Owned,
            OwnershipMode::Owned,
            OwnershipMode::Owned,
            OwnershipMode::Borrowed,
            OwnershipMode::Borrowed,
        ]
    );
    assert_eq!(
        plan.region_params(r_lam),
        &[OwnershipMode::Owned, OwnershipMode::Borrowed]
    );
    assert_eq!(plan.node_inputs(n_lam), &[OwnershipMode::Owned]);
    assert_eq!(
        plan.node_inputs(n_ind),
        &[OwnershipMode::Borrowed, OwnershipMode::Owned]
    );
    assert_eq!(
        plan.node_inputs(n_push),
        &[OwnershipMode::Borrowed, OwnershipMode::Owned]
    );
    assert_eq!(plan.node_inputs(n_read), &[OwnershipMode::Borrowed]);
    assert_eq!(plan.node_inputs(n_pf), &[OwnershipMode::Borrowed]);
    assert_eq!(plan.region_params(r_pf), &[OwnershipMode::Borrowed]);
    Ok(())
}

#[test]
fn theta_mixed_input_with_refined_scalar_body_param_stays_owned_and_balanced() -> TestRes {
    let mut interner = Interner::new();
    let f_sym = interner.intern("theta_mixed_scalar");
    let none_sym = interner.intern("none");
    let syn = Span::synthetic();
    let p = |fact| ParamSpec { name: None, fact };
    let mut b = ModuleBuilder::new();
    let (_, r_fn, params) = b.begin_function(f_sym, &[p(EdgeFact::unknown())], true, syn)?;
    let scalar_union = EdgeFact::typed(ZirType::Union(vec![
        ZirType::F64,
        ZirType::Atom(Some(none_sym)),
    ]));
    let (r_body, bp) = b.create_region(RegionKind::ThetaBody, &[p(scalar_union.clone())])?;
    let (_, cond) = b.emit_const(
        r_body,
        ConstVal::Bool(false),
        EdgeFact::typed(ZirType::Bool),
        syn,
    )?;
    b.set_region_results(r_body, &[cond, bp[0]])?;
    let (n_th, outs) = b.emit_theta(r_fn, r_body, &[params[0]], &[scalar_union], syn)?;
    b.set_region_results(r_fn, &[outs[0]])?;
    let m = b.finish();
    let borrow = infer_borrows(&m)?;
    assert_eq!(borrow.node_inputs(n_th), &[OwnershipMode::Owned]);
    assert_eq!(borrow.region_params(r_body), &[OwnershipMode::Borrowed]);
    let plan = crate::plan_module_rc(&m)?;
    crate::verify_rc_balance(&m, &plan)?;
    Ok(())
}
