//! Primitive ZIR operation & predicate emitters backing [`crate::theta_lower_body`].

use zed_intern::{Interner, SymId};
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::facts::{CostHint, EdgeFact, Purity, ZirType};
use crate::ir::{ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId};
use crate::theta::{ThetaGenVarSpec, ThetaLoopPlan, ThetaStepLocalSpec};
use crate::theta_lower::{ZirAppender, atom_fact, pure_bool_fact, pure_int_fact};
use crate::theta_lower_body::ThetaFacts;

pub(crate) fn pure_fact(ty: ZirType, cost: CostHint) -> EdgeFact {
    EdgeFact::typed(ty)
        .with_purity(Purity::Pure)
        .with_cost(cost)
}

/// Emits the optional Law-15 key-only parallel `fam` helper `fam_step(t: Int) -> Tuple`.
pub(crate) fn build_key_only_fam_fn(
    a: &mut ZirAppender<'_>,
    plan: &ThetaLoopPlan,
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let fn_name = interner.intern("__zed_theta_key_only_fam");
    let t_name = interner.intern("t");
    let (fid, body, pvals) = a.begin_function(
        fn_name,
        &[ParamSpec::named(t_name, pure_int_fact())],
        false,
        span,
    );
    let t = pvals[0];
    let mut items = Vec::with_capacity(plan.key_only_split.key_only_slots.len());
    for &slot in &plan.key_only_split.key_only_slots {
        items.push(emit_key_only_expr(a, body, t, slot, span));
    }
    let out_f = pure_fact(ZirType::Array(Box::new(ZirType::Int)), CostHint::Linear);
    let out = a.emit_prim(body, PrimOp::ArrayMake, &items, out_f, span);
    a.set_region_results(body, &[out]);
    fid
}

pub(crate) fn emit_filled_locals(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    count: usize,
    sentinel: SymId,
    facts: &ThetaFacts,
    span: Span,
) -> ValueId {
    if count == 0 {
        return a.emit_const(reg, ConstVal::Unit, facts.locals_buf.clone(), span);
    }
    let atom_v = a.emit_const(reg, ConstVal::Atom(sentinel), atom_fact(sentinel), span);
    let elems = vec![atom_v; count];
    a.emit_prim(
        reg,
        PrimOp::ArrayMake,
        &elems,
        facts.locals_buf.clone(),
        span,
    )
}

pub(crate) fn emit_key_only_expr(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    t: ValueId,
    slot: u32,
    span: Span,
) -> ValueId {
    let ten = a.emit_int(reg, 10, span);
    let mul = a.emit_prim(reg, PrimOp::Mul, &[t, ten], pure_int_fact(), span);
    let off = a.emit_int(reg, i64::from(slot), span);
    a.emit_prim(reg, PrimOp::Add, &[mul, off], pure_int_fact(), span)
}

#[expect(
    clippy::too_many_arguments,
    reason = "step-local assignment updates the linear locals array in O(1) ZIR nodes"
)]
pub(crate) fn emit_assign_step_local(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &ThetaLoopPlan,
    sl: &ThetaStepLocalSpec,
    t: ValueId,
    gen_state: ValueId,
    locals_buf: ValueId,
    facts: &ThetaFacts,
    span: Span,
) -> ValueId {
    let base = emit_key_only_expr(a, reg, t, sl.slot, span);
    let val = if !sl.key_only
        && plan
            .gen_vars
            .first()
            .is_some_and(|g| matches!(g.ty, ZirType::Int))
    {
        let z0 = a.emit_int(reg, 0, span);
        let g0 = a.emit_prim(
            reg,
            PrimOp::ArrayGet,
            &[gen_state, z0],
            pure_int_fact(),
            span,
        );
        a.emit_prim(reg, PrimOp::Add, &[base, g0], pure_int_fact(), span)
    } else {
        base
    };
    let idx = a.emit_int(reg, i64::from(sl.slot), span);
    a.emit_prim(
        reg,
        PrimOp::ArraySet,
        &[locals_buf, idx, val],
        facts.locals_buf.clone(),
        span,
    )
}

pub(crate) fn emit_next_gen_state(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &ThetaLoopPlan,
    facts: &ThetaFacts,
    t: ValueId,
    gen_state: ValueId,
    span: Span,
) -> ValueId {
    if plan.gen_vars.is_empty() {
        return a.emit_const(reg, ConstVal::Unit, facts.gen_state.clone(), span);
    }
    let mut updated = Vec::with_capacity(plan.gen_vars.len());
    for gv in &plan.gen_vars {
        let gv_fact = pure_fact(gv.ty.clone(), CostHint::Constant(1));
        let idx = a.emit_int(reg, i64::from(gv.slot), span);
        let old_v = a.emit_prim(
            reg,
            PrimOp::ArrayGet,
            &[gen_state, idx],
            gv_fact.clone(),
            span,
        );
        updated.push(emit_gen_var_update(a, reg, gv, old_v, t, &gv_fact, span));
    }
    a.emit_prim(
        reg,
        PrimOp::ArrayMake,
        &updated,
        facts.gen_state.clone(),
        span,
    )
}

fn emit_gen_var_update(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    gv: &ThetaGenVarSpec,
    old_v: ValueId,
    t: ValueId,
    gv_fact: &EdgeFact,
    span: Span,
) -> ValueId {
    match &gv.ty {
        ZirType::Int => {
            let delta_c = a.emit_int(reg, i64::from(gv.slot) + 1, span);
            let step_add = a.emit_prim(reg, PrimOp::Add, &[t, delta_c], pure_int_fact(), span);
            let next_v = a.emit_prim(reg, PrimOp::Add, &[old_v, step_add], pure_int_fact(), span);
            if gv.carry_forward {
                let two = a.emit_int(reg, 2, span);
                let rem = a.emit_prim(reg, PrimOp::Mod, &[t, two], pure_int_fact(), span);
                let one = a.emit_int(reg, 1, span);
                let is_carry = a.emit_prim(reg, PrimOp::Eq, &[rem, one], pure_bool_fact(), span);
                let specs = [
                    ParamSpec::new(pure_int_fact()),
                    ParamSpec::new(pure_int_fact()),
                ];
                let (br_upd, pu) = a.create_region(RegionKind::GammaBranch, &specs);
                a.set_region_results(br_upd, &[pu[1]]);
                let (br_keep, pk) = a.create_region(RegionKind::GammaBranch, &specs);
                a.set_region_results(br_keep, &[pk[0]]);
                let res = a.emit_gamma(
                    reg,
                    is_carry,
                    &[old_v, next_v],
                    &[br_upd, br_keep],
                    &[pure_int_fact()],
                    span,
                );
                res[0]
            } else {
                next_v
            }
        }
        ZirType::Bool => a.emit_prim(reg, PrimOp::Not, &[old_v], pure_bool_fact(), span),
        ZirType::Array(inner) if matches!(inner.as_ref(), ZirType::Int) => {
            a.emit_prim(reg, PrimOp::ArrayPush, &[old_v, t], gv_fact.clone(), span)
        }
        _ => old_v,
    }
}

pub(crate) fn emit_pre_while_pred(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    t: ValueId,
    bound: ValueId,
    while_limit: ValueId,
    plan: &ThetaLoopPlan,
    span: Span,
) -> ValueId {
    let in_bound = a.emit_prim(reg, PrimOp::Lt, &[t, bound], pure_bool_fact(), span);
    if !plan.has_while_guards() {
        return in_bound;
    }
    let zero = a.emit_int(reg, 0, span);
    let no_wl = a.emit_prim(
        reg,
        PrimOp::Lt,
        &[while_limit, zero],
        pure_bool_fact(),
        span,
    );
    let under_wl = a.emit_prim(reg, PrimOp::Lt, &[t, while_limit], pure_bool_fact(), span);
    let wl_ok = a.emit_prim(reg, PrimOp::Or, &[no_wl, under_wl], pure_bool_fact(), span);
    a.emit_prim(reg, PrimOp::And, &[in_bound, wl_ok], pure_bool_fact(), span)
}

pub(crate) fn emit_break_pred(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    t: ValueId,
    break_step: ValueId,
    break_level: ValueId,
    level: u32,
    span: Span,
) -> ValueId {
    let step_hit = a.emit_prim(reg, PrimOp::Eq, &[t, break_step], pure_bool_fact(), span);
    let lvl_c = a.emit_int(reg, i64::from(level), span);
    let lvl_hit = a.emit_prim(
        reg,
        PrimOp::Eq,
        &[break_level, lvl_c],
        pure_bool_fact(),
        span,
    );
    a.emit_prim(
        reg,
        PrimOp::And,
        &[step_hit, lvl_hit],
        pure_bool_fact(),
        span,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "continuation predicate combines post-step until, bound, and next-step while guards"
)]
pub(crate) fn emit_step_continue_pred(
    a: &mut ZirAppender<'_>,
    reg: RegionId,
    plan: &ThetaLoopPlan,
    t: ValueId,
    next_t: ValueId,
    bound: ValueId,
    while_limit: ValueId,
    until_limit: ValueId,
    span: Span,
) -> ValueId {
    let next_ok = emit_pre_while_pred(a, reg, next_t, bound, while_limit, plan, span);
    if !plan.has_until_guards() {
        return next_ok;
    }
    let zero = a.emit_int(reg, 0, span);
    let has_ul = a.emit_prim(
        reg,
        PrimOp::Ge,
        &[until_limit, zero],
        pure_bool_fact(),
        span,
    );
    let hit_ul = a.emit_prim(reg, PrimOp::Ge, &[t, until_limit], pure_bool_fact(), span);
    let until_fired = a.emit_prim(reg, PrimOp::And, &[has_ul, hit_ul], pure_bool_fact(), span);
    let not_until = a.emit_prim(reg, PrimOp::Not, &[until_fired], pure_bool_fact(), span);
    a.emit_prim(
        reg,
        PrimOp::And,
        &[not_until, next_ok],
        pure_bool_fact(),
        span,
    )
}
