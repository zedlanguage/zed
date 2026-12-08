//! Two-phase call argument lowering for dependent sibling parameter defaults
//! (`R9-04c/A8`, Option 2) for ZIR elaboration, plus shared phase planner.
//!
//! - **Phase 1:** Evaluates receiver (if any) and every explicit caller-supplied
//!   argument in **strict call-site written order**, without reordering or
//!   double-evaluating caller expressions.
//! - **Phase 2:** Binds Phase-1 formal parameter `DefId`s to their evaluated
//!   SSA `ValueId`s, then evaluates ONLY omitted defaulted parameter expressions
//!   in **parameter declaration order**, binding each completed default so later
//!   defaults read it.

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId, Param};
use zed_zir::{EdgeFact, RegionId, RegionKind, ValueId, ZirType};

use crate::atom_bubble::AtomBubblePolicy;
use crate::cone_walk::walk_expr_preorder;
use crate::elab::block_elab::stdio_push::{emit_if_gamma_with_ports, inherit_parent_port_states};
use crate::elab::lower_expr_call::finish_call_with_args;
use crate::elab::lower_expr_record::emit_atom_bubble_pred;
use crate::elab::lower_expr_step::{
    CallFinishKind, LowerStep, ScopeMark, ZirLowerer, drain_vals, pop_val,
};
use crate::elab::{ArgSource, ElabError};
use crate::infer_step::PunSite;

/// Two-phase call-argument schedule separating explicit call-site written order
/// from omitted declaration-order default expressions.
pub(crate) struct CallPhasePlan {
    pub(crate) total_slots: usize,
    pub(crate) param_offset: usize,
    /// `(formal_slot, arg_source)` in strict call-site written order.
    pub(crate) explicit_slots: Vec<(usize, ArgSource)>,
    /// `(formal_slot, ast_param_idx, default_expr)` in strict parameter declaration order.
    pub(crate) default_slots: Vec<(usize, usize, ExprId)>,
    /// `true` when explicit slots are not already `0, 1, ..., k - 1`.
    pub(crate) needs_reorder: bool,
}

fn call_arg_to_source(
    call_id: ExprId,
    arg_offset: usize,
    idx: usize,
    arg: &CallArg,
) -> Option<ArgSource> {
    if let Some(val) = arg.value {
        return Some(ArgSource::Expr(val));
    }
    let sym = arg.label?;
    let site = Some(PunSite::CallArg(
        call_id,
        u32::try_from(idx + arg_offset).unwrap_or(u32::MAX),
    ));
    Some(ArgSource::Pun {
        sym,
        span: arg.span,
        site,
    })
}

fn resolve_call_arg_slot(
    params: &[Param],
    param_offset: usize,
    filled: &[bool],
    next_pos: &mut usize,
    label: Option<SymId>,
) -> Option<usize> {
    if let Some(lbl) = label {
        return params
            .iter()
            .position(|p| p.name == lbl)
            .map(|i| i + param_offset);
    }
    while *next_pos < filled.len() && filled[*next_pos] {
        *next_pos += 1;
    }
    if *next_pos < filled.len() {
        let s = *next_pos;
        *next_pos += 1;
        Some(s)
    } else {
        None
    }
}

/// Builds a two-phase evaluation plan matching `receiver` and `args` to `params`.
#[must_use]
pub(crate) fn plan_two_phase_call_args(
    call_id: ExprId,
    arg_offset: usize,
    params: &[Param],
    is_method: bool,
    receiver: Option<ExprId>,
    args: &[CallArg],
) -> CallPhasePlan {
    let param_offset = usize::from(is_method);
    let total_slots = params.len() + param_offset;
    let mut filled = vec![false; total_slots];
    let mut explicit_slots = Vec::with_capacity(args.len() + usize::from(receiver.is_some()));
    let mut next_pos = 0usize;
    if let Some(recv) = receiver
        && total_slots > 0
    {
        filled[0] = true;
        explicit_slots.push((0, ArgSource::Expr(recv)));
        next_pos = 1;
    }
    for (idx, arg) in args.iter().enumerate() {
        let Some(src) = call_arg_to_source(call_id, arg_offset, idx, arg) else {
            continue;
        };
        if let Some(s) =
            resolve_call_arg_slot(params, param_offset, &filled, &mut next_pos, arg.label)
            && s < total_slots
        {
            filled[s] = true;
            explicit_slots.push((s, src));
        }
    }
    let default_slots: Vec<(usize, usize, ExprId)> = params
        .iter()
        .enumerate()
        .filter_map(|(p_idx, p)| {
            let slot = p_idx + param_offset;
            (!filled[slot])
                .then_some(p.default)
                .flatten()
                .map(|e| (slot, p_idx, e))
        })
        .collect();
    let needs_reorder = explicit_slots.iter().enumerate().any(|(i, (s, _))| *s != i);
    CallPhasePlan {
        total_slots,
        param_offset,
        explicit_slots,
        default_slots,
        needs_reorder,
    }
}

/// Converts raw call arguments into [`ArgSource`] items in call-site order.
pub(crate) fn raw_arg_sources(
    call_id: ExprId,
    arg_offset: usize,
    args: &[CallArg],
) -> Vec<ArgSource> {
    args.iter()
        .enumerate()
        .filter_map(|(i, a)| {
            a.value.map(ArgSource::Expr).or_else(|| {
                let idx = u32::try_from(i + arg_offset).unwrap_or(u32::MAX);
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: Some(PunSite::CallArg(call_id, idx)),
                })
            })
        })
        .collect()
}

/// Iterative ZIR worklist state for Option 2 two-phase call-argument lowering.
pub(crate) struct ZirCallArgsState {
    call_id: ExprId,
    kind: CallFinishKind,
    params: Vec<Param>,
    is_method: bool,
    param_offset: usize,
    explicit_slot_ids: Vec<usize>,
    default_slots: Vec<(usize, usize, ExprId)>,
    slots: Vec<Option<ValueId>>,
    phase1_done: bool,
    awaiting_default: bool,
    next_default: usize,
    mark: Option<ScopeMark>,
    saved_this: Option<ValueId>,
    saved_region: Option<RegionId>,
    pre_guards: Vec<(RegionId, ValueId, RegionId, RegionId)>,
    guarded_slots: Vec<usize>,
    ret_fact: EdgeFact,
    span: Span,
}

/// Schedules Option 2 two-phase call lowering onto the ZIR worklist.
#[expect(
    clippy::too_many_arguments,
    reason = "two-phase ZIR call entry threads call site, callee kind, formal params, receiver, args, return fact, span, and worklist"
)]
pub(crate) fn enter_zir_two_phase_call(
    ctx: &mut ZirLowerer<'_>,
    call_id: ExprId,
    kind: CallFinishKind,
    params: Vec<Param>,
    is_method: bool,
    arg_offset: usize,
    receiver: Option<ExprId>,
    args: &[CallArg],
    ret_fact: EdgeFact,
    span: Span,
    work: &mut Vec<LowerStep>,
) {
    let plan = plan_two_phase_call_args(call_id, arg_offset, &params, is_method, receiver, args);
    let explicit_slot_ids: Vec<usize> = plan.explicit_slots.iter().map(|(s, _)| *s).collect();
    let explicit_sources: Vec<ArgSource> =
        plan.explicit_slots.into_iter().map(|(_, a)| a).collect();
    let st = ZirCallArgsState {
        call_id,
        kind,
        params,
        is_method,
        param_offset: plan.param_offset,
        explicit_slot_ids,
        default_slots: plan.default_slots,
        slots: vec![None; plan.total_slots],
        phase1_done: false,
        awaiting_default: false,
        next_default: 0,
        mark: None,
        saved_this: None,
        saved_region: None,
        pre_guards: Vec::new(),
        guarded_slots: Vec::new(),
        ret_fact,
        span,
    };
    work.push(LowerStep::CallArgs(Box::new(st)));
    work.push(LowerStep::PopNonTail);
    ctx.non_tail_depth += 1;
    for src in explicit_sources.into_iter().rev() {
        work.push(LowerStep::EvalArg(src));
    }
}

fn bind_zir_phase1_scope(ctx: &mut ZirLowerer<'_>, st: &mut ZirCallArgsState) {
    st.mark = Some(ctx.mark_scope());
    st.saved_this = ctx.this_val;
    if st.is_method {
        ctx.this_val = st.slots.first().copied().flatten();
    }
    for (p_idx, p) in st.params.iter().enumerate() {
        if let Some(val) = st.slots.get(p_idx + st.param_offset).copied().flatten() {
            bind_zir_param_val(ctx, p, val);
        }
    }
}

fn finish_zir_two_phase_call(
    ctx: &mut ZirLowerer<'_>,
    mut st: ZirCallArgsState,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if let Some(mark) = st.mark {
        ctx.rollback_scope(mark);
    }
    ctx.this_val = st.saved_this;
    let ordered: Vec<ValueId> = st.slots.iter().copied().flatten().collect();
    let remaining =
        build_remaining_bubbles(ctx.typed.call_arg_bubbles(st.call_id), &st.guarded_slots);
    finish_call_with_args(
        ctx,
        st.call_id,
        st.kind,
        ordered,
        remaining.as_deref(),
        st.ret_fact.clone(),
        st.span,
        vals,
    )?;
    if !st.pre_guards.is_empty() {
        let inner = pop_val(vals);
        let merged = close_zir_pre_guards(
            ctx,
            &mut st.pre_guards,
            st.saved_region,
            &st.ret_fact,
            st.span,
            inner,
        );
        vals.push(merged);
    }
    Ok(())
}

/// Advances a [`ZirCallArgsState`] through Phase 1 completion, Phase 2 defaults,
/// and final guarded invocation.
pub(crate) fn step_zir_call_args(
    ctx: &mut ZirLowerer<'_>,
    mut st: ZirCallArgsState,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    if !st.phase1_done {
        st.phase1_done = true;
        let phase1_vals = drain_vals(vals, st.explicit_slot_ids.len());
        for (&slot, val) in st.explicit_slot_ids.iter().zip(phase1_vals) {
            st.slots[slot] = Some(val);
        }
        if st.default_slots.is_empty() {
            let ordered: Vec<ValueId> = st.slots.into_iter().flatten().collect();
            return finish_call_with_args(
                ctx,
                st.call_id,
                st.kind,
                ordered,
                None,
                st.ret_fact,
                st.span,
                vals,
            );
        }
        if let Some(early_err) = guard_zir_phase1_atoms(ctx, &mut st) {
            let out = close_zir_pre_guards(
                ctx,
                &mut st.pre_guards,
                st.saved_region,
                &st.ret_fact,
                st.span,
                early_err,
            );
            vals.push(out);
            return Ok(());
        }
        bind_zir_phase1_scope(ctx, &mut st);
    } else if st.awaiting_default {
        st.awaiting_default = false;
        let def_val = pop_val(vals);
        let (slot, p_idx, _) = st.default_slots[st.next_default];
        st.slots[slot] = Some(def_val);
        bind_zir_param_val(ctx, &st.params[p_idx], def_val);
        st.next_default += 1;
    }
    if st.next_default < st.default_slots.len() {
        let (_, _, def_expr) = st.default_slots[st.next_default];
        st.awaiting_default = true;
        work.push(LowerStep::CallArgs(Box::new(st)));
        work.push(LowerStep::PopNonTail);
        ctx.non_tail_depth += 1;
        work.push(LowerStep::EnterExpr(def_expr));
        return Ok(());
    }
    finish_zir_two_phase_call(ctx, st, vals)
}

fn bind_zir_param_val(ctx: &mut ZirLowerer<'_>, p: &Param, val: ValueId) {
    if let Some(&pdef) = ctx.binder_defs.get(&(p.name, p.span)) {
        ctx.bind_local(pdef, Some(p.name), val);
    }
}

/// Returns the set of Phase-1 formal slot indices referenced by any omitted
/// default expression (via resolved parameter `DefId` or `this` on methods).
pub(crate) fn collect_default_dep_slots(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    binder_defs: &FastHashMap<(SymId, Span), DefId>,
    params: &[Param],
    param_offset: usize,
    is_method: bool,
    default_slots: &[(usize, usize, ExprId)],
) -> FastHashSet<usize> {
    let mut param_slot_by_def: FastHashMap<DefId, usize> = FastHashMap::default();
    for (p_idx, p) in params.iter().enumerate() {
        if let Some(&pdef) = binder_defs.get(&(p.name, p.span)) {
            param_slot_by_def.insert(pdef, p_idx + param_offset);
        }
    }
    let mut deps = FastHashSet::default();
    for &(_, _, def_expr) in default_slots {
        walk_expr_preorder(ast, def_expr, |eid| {
            if is_method && matches!(ast.expr(eid), Some(Expr::This)) {
                deps.insert(0);
            }
            let mut record_res = |res: Option<&Resolution>| {
                if let Some(Resolution::Single(def_id)) = res
                    && let Some(&slot) = param_slot_by_def.get(def_id)
                {
                    deps.insert(slot);
                }
            };
            record_res(resolved.expr_resolution(eid));
            match ast.expr(eid) {
                Some(
                    Expr::Call { args, .. }
                    | Expr::MethodCall { args, .. }
                    | Expr::MutMethodCall { args, .. },
                ) => {
                    for (idx, a) in args.iter().enumerate() {
                        if a.value.is_none() && a.label.is_some() {
                            record_res(resolved.call_arg_pun_resolution(eid, idx));
                        }
                    }
                }
                Some(Expr::Record(fields)) => {
                    for (idx, f) in fields.iter().enumerate() {
                        if f.value.is_none() {
                            record_res(resolved.record_field_pun_resolution(eid, idx));
                        }
                    }
                }
                _ => {}
            }
            true
        });
    }
    deps
}

fn guard_zir_phase1_atoms(ctx: &mut ZirLowerer<'_>, st: &mut ZirCallArgsState) -> Option<ValueId> {
    let bubbles = ctx.typed.call_arg_bubbles(st.call_id)?.to_vec();
    let dep_slots = collect_default_dep_slots(
        ctx.ast,
        ctx.resolved,
        &ctx.binder_defs,
        &st.params,
        st.param_offset,
        st.is_method,
        &st.default_slots,
    );
    if dep_slots.is_empty() {
        return None;
    }
    st.saved_region = Some(ctx.cur_region);
    // Pre-guard ALL Phase-1 explicit bubbling slots in formal slot order so
    // dependent defaults never see unguarded atoms AND formal-slot bubbling
    // priority is preserved (`R9-04c/A8`).
    for (slot, maybe_val) in st.slots.iter().enumerate() {
        let Some(&val) = maybe_val.as_ref() else {
            continue;
        };
        let Some(policy) = bubbles.get(slot) else {
            continue;
        };
        if policy.is_none() {
            continue;
        }
        st.guarded_slots.push(slot);
        if matches!(
            ctx.builder.module().edge_fact(val).map(|f| &f.ty),
            Some(ZirType::Atom(Some(tag))) if policy.should_bubble_tag(*tag)
        ) {
            return Some(val);
        }
        let parent = ctx.cur_region;
        let is_bad = emit_atom_bubble_pred(ctx, val, policy, st.span);
        let (ok_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        let (err_br, _) = ctx.create_region(RegionKind::GammaBranch, &[]);
        inherit_parent_port_states(ctx, parent, ok_br);
        inherit_parent_port_states(ctx, parent, err_br);
        ctx.set_region_results(err_br, &[val]);
        st.pre_guards.push((parent, is_bad, ok_br, err_br));
        ctx.cur_region = ok_br;
    }
    None
}

fn close_zir_pre_guards(
    ctx: &mut ZirLowerer<'_>,
    pre_guards: &mut Vec<(RegionId, ValueId, RegionId, RegionId)>,
    saved_region: Option<RegionId>,
    ret_fact: &EdgeFact,
    span: Span,
    mut inner: ValueId,
) -> ValueId {
    let gamma_fact = if ret_fact.value_repr() == zed_zir::ValueRepr::Mixed {
        ret_fact.clone()
    } else {
        EdgeFact::unknown()
    };
    while let Some((parent, is_bad, ok_br, err_br)) = pre_guards.pop() {
        ctx.set_region_results(ok_br, &[inner]);
        ctx.cur_region = parent;
        inner = emit_if_gamma_with_ports(ctx, parent, is_bad, ok_br, err_br, &gamma_fact, span);
    }
    if let Some(saved) = saved_region {
        ctx.cur_region = saved;
    }
    inner
}

fn build_remaining_bubbles(
    bubbles: Option<&[AtomBubblePolicy]>,
    guarded: &[usize],
) -> Option<Vec<AtomBubblePolicy>> {
    if guarded.is_empty() {
        return None;
    }
    let orig = bubbles?;
    let mut out = orig.to_vec();
    for &slot in guarded {
        if let Some(p) = out.get_mut(slot) {
            *p = AtomBubblePolicy::None;
        }
    }
    Some(out)
}
