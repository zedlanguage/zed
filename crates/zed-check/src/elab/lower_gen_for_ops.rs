//! Canonical `Range`, `Array`, `Set`, and `Map` `for`-generator lowering,
//! key-value element binding, nested stop/error propagation, and lazy guard
//! `Gamma` emission backing [`crate::elab::lower_gen_for`].

#![forbid(unsafe_code)]

use zed_num::Int;
use zed_syntax::ast::{BindTarget, ExprId, StmtId};
use zed_zir::{ConstVal, EdgeFact, PrimOp, RegionId, RegionKind, ValueId, ZirType};

use crate::elab::block_elab::stdio_push::{
    collect_region_ports, emit_if_gamma_with_ports, ensure_zir_port_state,
    inherit_parent_port_states, seed_region_ports,
};
use crate::elab::lower_expr_step::{ZirLowerer, pop_val};
pub(crate) use crate::elab::lower_gen::for_theta::{
    emit_for_step_lt, finish_for_theta, for_acc_fact,
};
pub(crate) use crate::elab::lower_gen_break::for_carried_specs;
use crate::elab::lower_gen_for::{ForGuardGamma, ForLowerState};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ForIterKind {
    Range,
    Array,
    Set,
    Map,
}

#[derive(Clone, Copy, Debug)]
pub(crate) enum ForBodyItem {
    Stmt(StmtId),
    BareBreak,
    BreakExpr(ExprId),
}

pub(crate) fn classify_for_iter_fact(
    raw_fact: &EdgeFact,
) -> (ForIterKind, EdgeFact, EdgeFact, EdgeFact, bool) {
    let (core_ty, can_atom) = strip_union_atoms(&raw_fact.ty);
    match core_ty {
        ZirType::Range(ref inner) => {
            let elem = EdgeFact::typed((**inner).clone());
            (
                ForIterKind::Range,
                EdgeFact::typed(ZirType::Int),
                elem,
                EdgeFact::typed(core_ty),
                can_atom,
            )
        }
        ZirType::Set(inner) => {
            let elem_ty = (*inner).clone();
            let elem = EdgeFact::typed(elem_ty.clone());
            let arr = EdgeFact::typed(ZirType::Array(Box::new(elem_ty)));
            (ForIterKind::Set, elem.clone(), elem, arr, can_atom)
        }
        ZirType::Map(k, v) => {
            let kt = (*k).clone();
            let vt = (*v).clone();
            let pair = EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Array(Box::new(kt.clone())),
                ZirType::Array(Box::new(vt.clone())),
            ]));
            (
                ForIterKind::Map,
                EdgeFact::typed(kt),
                EdgeFact::typed(vt),
                pair,
                can_atom,
            )
        }
        ZirType::Array(ref inner) => {
            let elem = EdgeFact::typed((**inner).clone());
            (
                ForIterKind::Array,
                EdgeFact::typed(ZirType::Int),
                elem,
                EdgeFact::typed(core_ty),
                can_atom,
            )
        }
        _ => (
            ForIterKind::Array,
            EdgeFact::typed(ZirType::Int),
            EdgeFact::unknown(),
            EdgeFact::unknown(),
            can_atom,
        ),
    }
}

pub(crate) fn strip_union_atoms(ty: &ZirType) -> (ZirType, bool) {
    match ty {
        ZirType::Atom(_) => (ZirType::Unknown, true),
        ZirType::Union(arms) => {
            let mut non_atoms = Vec::new();
            let mut saw_atom = false;
            for arm in arms {
                if matches!(arm, ZirType::Atom(_)) {
                    saw_atom = true;
                } else {
                    non_atoms.push(arm.clone());
                }
            }
            let pure = if non_atoms.len() == 1 {
                non_atoms.pop().unwrap_or(ZirType::Unknown)
            } else {
                ZirType::Unknown
            };
            let is_unk = pure == ZirType::Unknown;
            (pure, saw_atom || is_unk)
        }
        ZirType::Unknown => (ZirType::Unknown, true),
        other => (other.clone(), false),
    }
}

pub(crate) fn setup_for_theta_entry(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    raw_iter_val: ValueId,
) -> bool {
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    for &p in &st.port_syms {
        ensure_zir_port_state(ctx, st.parent, p, st.span);
    }
    if st.iter_can_atom {
        open_for_iter_atom_guard(ctx, st, raw_iter_val);
    }
    let parent = st.parent;
    let (iter_src, len_val) = prepare_iter_src_and_len(ctx, st, parent, raw_iter_val);
    let zero = ctx.emit_const(parent, ConstVal::Int(Int::from(0)), int_f, st.span);
    let init_acc = st.inherited_acc.unwrap_or_else(|| {
        if st.is_empty_body {
            ctx.emit_const(
                parent,
                ConstVal::Unit,
                EdgeFact::typed(ZirType::Unit),
                st.span,
            )
        } else {
            let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ctx.expr_fact(st.body_expr).ty)));
            ctx.emit_prim(parent, PrimOp::ArrayMake, &[], arr_f, st.span)
        }
    });
    let init_stopped = ctx.emit_const(parent, ConstVal::Bool(false), bool_f.clone(), st.span);
    let init_err = ctx.emit_const(parent, ConstVal::Unit, EdgeFact::unknown(), st.span);
    st.enter_pred = ctx.emit_prim(parent, PrimOp::Lt, &[zero, len_val], bool_f, st.span);
    st.outer_fwd = vec![zero, len_val, iter_src, init_acc, init_stopped, init_err];
    collect_region_ports(ctx, parent, &st.port_syms, &mut st.outer_fwd);
    let specs = for_carried_specs(st);
    let (br_zero, pz) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let mut zres = vec![pz[3], pz[4], pz[5]];
    zres.extend_from_slice(&pz[6..]);
    ctx.set_region_results(br_zero, &zres);
    let (br_run, _) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let (theta_body, tp) = ctx.create_region(RegionKind::ThetaBody, &specs);
    st.br_zero = br_zero;
    st.br_run = br_run;
    st.theta_body = theta_body;
    st.cur_reg = theta_body;
    st.cur_params = [tp[0], tp[1], tp[2], tp[3], tp[4], tp[5]];
    seed_region_ports(ctx, theta_body, &st.port_syms, &tp, 6);

    ctx.cur_region = theta_body;
    st.scope_mark = ctx.mark_scope();
    bind_for_elem(ctx, st);
    crate::elab::lower_mut_method::gen_wire::bind_zir_for_mut_wave_var(ctx, st);
    true
}

fn open_for_iter_atom_guard(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    raw_iter_val: ValueId,
) {
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let owner = st.parent;
    let is_atom = ctx.emit_prim(
        owner,
        PrimOp::IsAnyAtom,
        &[raw_iter_val],
        bool_f.clone(),
        st.span,
    );
    let (br_ok, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    let (br_err, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
    inherit_parent_port_states(ctx, owner, br_ok);
    inherit_parent_port_states(ctx, owner, br_err);
    if st.inherited_acc.is_some() {
        let dummy_acc = st.inherited_acc.unwrap_or(raw_iter_val);
        let tv = ctx.emit_const(br_err, ConstVal::Bool(true), bool_f, st.span);
        let tup = ctx.emit_prim(
            br_err,
            PrimOp::TupleMake,
            &[dummy_acc, tv, raw_iter_val],
            EdgeFact::unknown(),
            st.span,
        );
        ctx.set_region_results(br_err, &[tup]);
    } else {
        ctx.set_region_results(br_err, &[raw_iter_val]);
    }
    st.iter_guard = Some((owner, is_atom, br_ok, br_err));
    st.parent = br_ok;
    ctx.cur_region = br_ok;
}

fn prepare_iter_src_and_len(
    ctx: &mut ZirLowerer<'_>,
    st: &ForLowerState,
    reg: RegionId,
    raw_iter: ValueId,
) -> (ValueId, ValueId) {
    let int_f = EdgeFact::typed(ZirType::Int);
    match st.iter_kind {
        ForIterKind::Range => {
            let len = ctx.emit_prim(reg, PrimOp::RangeLen, &[raw_iter], int_f, st.span);
            (raw_iter, len)
        }
        ForIterKind::Array => {
            let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[raw_iter], int_f, st.span);
            (raw_iter, len)
        }
        ForIterKind::Set => {
            let arr = ctx.emit_prim(
                reg,
                PrimOp::SeqOrderedValues,
                &[raw_iter],
                st.iter_src_fact.clone(),
                st.span,
            );
            let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[arr], int_f, st.span);
            (arr, len)
        }
        ForIterKind::Map => {
            let kf = EdgeFact::typed(ZirType::Array(Box::new(st.key_fact.ty.clone())));
            let vf = EdgeFact::typed(ZirType::Array(Box::new(st.elem_fact.ty.clone())));
            let keys = ctx.emit_prim(reg, PrimOp::MapKeys, &[raw_iter], kf, st.span);
            let vals = ctx.emit_prim(reg, PrimOp::MapValues, &[raw_iter], vf, st.span);
            let len = ctx.emit_prim(reg, PrimOp::ArrayLen, &[keys], int_f, st.span);
            let pair = ctx.emit_prim(
                reg,
                PrimOp::TupleMake,
                &[keys, vals],
                st.iter_src_fact.clone(),
                st.span,
            );
            (pair, len)
        }
    }
}

pub(crate) fn close_for_iter_atom_guard(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    vals: &mut Vec<ValueId>,
) {
    if let Some((owner, is_atom, br_ok, br_err)) = st.iter_guard.take() {
        let ok_v = pop_val(vals);
        ctx.set_region_results(br_ok, &[ok_v]);
        ctx.cur_region = owner;
        let out_f = EdgeFact::unknown();
        let merged = emit_if_gamma_with_ports(ctx, owner, is_atom, br_ok, br_err, &out_f, st.span);
        vals.push(merged);
    }
}

pub(crate) fn handle_after_nested_gen(
    ctx: &mut ZirLowerer<'_>,
    mut st: ForLowerState,
    vals: &mut Vec<ValueId>,
) {
    let triple = pop_val(vals);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let acc_f = for_acc_fact(&st);
    st.next_acc = ctx.emit_prim(st.cur_reg, PrimOp::TupleGet(0), &[triple], acc_f, st.span);
    let inner_stopped = ctx.emit_prim(
        st.cur_reg,
        PrimOp::TupleGet(1),
        &[triple],
        bool_f.clone(),
        st.span,
    );
    st.next_err = ctx.emit_prim(
        st.cur_reg,
        PrimOp::TupleGet(2),
        &[triple],
        EdgeFact::unknown(),
        st.span,
    );
    st.next_stopped = inner_stopped;
    let not_stopped = ctx.emit_prim(
        st.cur_reg,
        PrimOp::Not,
        &[inner_stopped],
        bool_f.clone(),
        st.span,
    );
    let in_len = emit_for_step_lt(ctx, st.cur_reg, st.cur_params[0], st.cur_params[1], st.span);
    let cont = ctx.emit_prim(
        st.cur_reg,
        PrimOp::And,
        &[not_stopped, in_len],
        bool_f,
        st.span,
    );
    finish_for_theta(ctx, st, cont, vals);
}

/// Binds `for` generator variables: for `Map`, `k -> v` binds canonical key &
/// value (`v` alone binds value); for `Set`, `k -> v` binds `(elem, elem)`; for
/// `Range`/`Array`, `i -> v` binds `(idx, elem)`.
pub(crate) fn bind_for_elem(ctx: &mut ZirLowerer<'_>, st: &ForLowerState) {
    let (key_val, elem_val) = extract_for_kv(ctx, st);
    match st.gen_clause.binders.as_slice() {
        [key_b, val_b, ..] => {
            if let BindTarget::Name(sym) = *key_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), key_val);
            }
            if let BindTarget::Name(sym) = *val_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), elem_val);
            }
        }
        [val_b] => {
            if let BindTarget::Name(sym) = *val_b
                && let Some(&def_id) = ctx.binder_defs.get(&(sym, st.gen_clause.span))
            {
                ctx.bind_local(def_id, Some(sym), elem_val);
            }
        }
        [] => {}
    }
}

fn extract_for_kv(ctx: &mut ZirLowerer<'_>, st: &ForLowerState) -> (ValueId, ValueId) {
    match st.iter_kind {
        ForIterKind::Range => {
            let elem = ctx.emit_prim(
                st.cur_reg,
                PrimOp::RangeGet,
                &[st.cur_params[2], st.cur_params[0]],
                st.elem_fact.clone(),
                st.span,
            );
            (st.cur_params[0], elem)
        }
        ForIterKind::Array => {
            let elem = ctx.emit_prim(
                st.cur_reg,
                PrimOp::ArrayGet,
                &[st.cur_params[2], st.cur_params[0]],
                st.elem_fact.clone(),
                st.span,
            );
            (st.cur_params[0], elem)
        }
        ForIterKind::Set => {
            let elem = ctx.emit_prim(
                st.cur_reg,
                PrimOp::ArrayGet,
                &[st.cur_params[2], st.cur_params[0]],
                st.elem_fact.clone(),
                st.span,
            );
            (elem, elem)
        }
        ForIterKind::Map => {
            let kf = EdgeFact::typed(ZirType::Array(Box::new(st.key_fact.ty.clone())));
            let vf = EdgeFact::typed(ZirType::Array(Box::new(st.elem_fact.ty.clone())));
            let keys = ctx.emit_prim(
                st.cur_reg,
                PrimOp::TupleGet(0),
                &[st.cur_params[2]],
                kf,
                st.span,
            );
            let vals = ctx.emit_prim(
                st.cur_reg,
                PrimOp::TupleGet(1),
                &[st.cur_params[2]],
                vf,
                st.span,
            );
            let k = ctx.emit_prim(
                st.cur_reg,
                PrimOp::ArrayGet,
                &[keys, st.cur_params[0]],
                st.key_fact.clone(),
                st.span,
            );
            let v = ctx.emit_prim(
                st.cur_reg,
                PrimOp::ArrayGet,
                &[vals, st.cur_params[0]],
                st.elem_fact.clone(),
                st.span,
            );
            (k, v)
        }
    }
}

pub(crate) fn open_for_guard_step(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    cond_expr: ExprId,
    g_val: ValueId,
    continue_on_skip: bool,
    skip_is_true_branch: bool,
) {
    if ctx.expr_fact(cond_expr).ty != ZirType::Bool {
        let is_atom = ctx.emit_prim(
            st.cur_reg,
            PrimOp::IsAnyAtom,
            &[g_val],
            EdgeFact::typed(ZirType::Bool),
            st.span,
        );
        open_for_gamma(ctx, st, is_atom, false, true, Some(g_val));
    }
    open_for_gamma(ctx, st, g_val, continue_on_skip, skip_is_true_branch, None);
}

pub(crate) fn open_for_gamma(
    ctx: &mut ZirLowerer<'_>,
    st: &mut ForLowerState,
    pred: ValueId,
    continue_on_skip: bool,
    skip_is_true_branch: bool,
    err_override: Option<ValueId>,
) {
    let specs = for_carried_specs(st);
    let (skip_br, ps) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one = ctx.emit_const(skip_br, ConstVal::Int(Int::from(1)), int_f.clone(), st.span);
    let next_i = ctx.emit_prim(skip_br, PrimOp::Add, &[ps[0], one], int_f, st.span);
    let (cont, stopped) = if continue_on_skip {
        let c = ctx.emit_prim(
            skip_br,
            PrimOp::Lt,
            &[next_i, ps[1]],
            bool_f.clone(),
            st.span,
        );
        let s = ctx.emit_const(skip_br, ConstVal::Bool(false), bool_f, st.span);
        (c, s)
    } else {
        let c = ctx.emit_const(skip_br, ConstVal::Bool(false), bool_f.clone(), st.span);
        let s = ctx.emit_const(skip_br, ConstVal::Bool(true), bool_f, st.span);
        (c, s)
    };
    let err_v = err_override.unwrap_or(ps[5]);
    let mut sres = vec![cont, next_i, ps[1], ps[2], ps[3], stopped, err_v];
    sres.extend_from_slice(&ps[6..]);
    ctx.set_region_results(skip_br, &sres);

    let (run_br, pr) = ctx.create_region(RegionKind::GammaBranch, &specs);
    let (false_br, true_br) = if skip_is_true_branch {
        (run_br, skip_br)
    } else {
        (skip_br, run_br)
    };
    let mut fwd = st.cur_params.to_vec();
    collect_region_ports(ctx, st.cur_reg, &st.port_syms, &mut fwd);
    st.gammas.push(ForGuardGamma {
        parent: st.cur_reg,
        pred,
        fwd,
        false_br,
        true_br,
    });
    st.cur_reg = run_br;
    ctx.cur_region = run_br;
    st.cur_params = [pr[0], pr[1], pr[2], pr[3], pr[4], pr[5]];
    seed_region_ports(ctx, run_br, &st.port_syms, &pr, 6);
}
