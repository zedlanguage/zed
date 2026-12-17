//! Automatic per-expression and inter-binding [`SeqOrderFact`] propagation
//! across literals, ranges, blocks, `if`/`match`/`else` joins, bindings,
//! `.where`/`.discard`, `.map`, 2-arg `.slice`, `.keys`, `Set(...)`, and
//! callee return summaries (`R3-02b2`).

use zed_resolve::{DefId, Resolution};
use zed_syntax::ast::{Expr, ExprId};
use zed_types::{TypeId, TypeNode, without_atoms};

use crate::coll_ops::CollectionOp;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::order::SeqOrderPlan;
use crate::order::ast_walk::{collect_callable_returns, is_exportable_order_fact};
use crate::order::check_helpers::propagate_array_lit_order;
use crate::order::field_alg::{is_int_type_len_le_one, is_type_len_le_one, preserve_recv_key_type};
use crate::order::key_extract::propagate_map_lambda_order;
use crate::order::lattice::{OrderKeyId, OrderRelation, SeqOrderFact};
use crate::order::slice_diag::RangeSlicePlan;
use crate::remap::{RemapOpKind, extract_call_arg_exprs, extract_collection_shape};

/// Propagates static sequence order onto finished expression `id` (type `ty`).
pub(crate) fn propagate_expr_order(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    ty: TypeId,
) {
    if env.orders.has_expr_fact(id) && !env.remaps.plans.contains_key(&id) {
        return;
    }
    let Some(expr) = inputs.ast.expr(id) else {
        return;
    };
    let pure = without_atoms(&mut env.arena, ty);
    let (fact, pin_unknown) = match expr {
        Expr::Name(_) => propagate_name_order(env, inputs, id, pure),
        Expr::Range { .. } => (propagate_range_order(env, pure), false),
        Expr::Array(elems) => (propagate_array_lit_order(inputs, elems), false),
        Expr::Block { tail: Some(t), .. } => propagate_block_order(env, id, *t),
        Expr::If {
            then_branch,
            else_branch,
            ..
        } => propagate_if_node(env, id, *then_branch, *else_branch),
        Expr::Else { expr: base, arms } => propagate_else_node(env, id, *base, arms),
        Expr::Match { arms, .. } => propagate_match_node(env, id, arms),
        Expr::Field { .. } => propagate_field_order(env, id, pure),
        Expr::MethodCall {
            receiver, method, ..
        } => propagate_method_call_order(env, inputs, id, *receiver, *method, pure),
        Expr::Call { callee, args } => propagate_call_order(env, inputs, id, *callee, args, pure),
        _ => (intrinsic_type_order(env, pure), false),
    };
    if !fact.is_unknown() || pin_unknown {
        env.orders.set_expr_fact(id, fact);
    }
}

/// Records the sound joined return [`SeqOrderFact`] for a checked callable `def_id`,
/// walking every reachable expression for early `return`s and exporting only
/// closed, context-independent key orders.
pub(crate) fn record_callable_return_order(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: Option<DefId>,
    body: ExprId,
) {
    let Some(def) = def_id else {
        return;
    };
    let (returns, has_non_single) = collect_callable_returns(inputs.ast, body);
    let mut sites: Vec<ExprId> = Vec::with_capacity(returns.len() + 1);
    if !is_never_expr(env, body) || returns.is_empty() {
        sites.push(body);
    }
    sites.extend(returns);

    let mut acc = if has_non_single {
        SeqOrderFact::Unknown
    } else {
        SeqOrderFact::Trivial
    };
    let mut any_array_derived = false;
    for &eid in &sites {
        acc = acc.join(&env.orders.expr_fact(eid));
        any_array_derived |= env.orders.is_array_derived(eid);
    }
    if any_array_derived {
        env.orders.mark_fn_ret_array_derived(def);
    }
    if is_exportable_order_fact(inputs.resolved, &acc) {
        if let Some(kty) = join_expr_key_types(env, &sites) {
            env.orders.set_fn_ret_key_type(def, kty);
        }
        env.orders.set_fn_ret_fact(def, acc);
    }
}

fn propagate_name_order(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    pure: TypeId,
) -> (SeqOrderFact, bool) {
    if let Some(Resolution::Single(def_id)) = inputs.resolved.expr_resolution(id) {
        if env.orders.is_def_array_derived(*def_id) {
            env.orders.mark_array_derived(id);
        }
        if let Some(kty) = env.orders.stored_def_key_type(*def_id) {
            env.orders.set_expr_key_type(id, kty);
        }
        if let Some(fact) = env.orders.stored_def_fact(*def_id) {
            return (fact.clone(), true);
        }
    }
    (intrinsic_type_order(env, pure), false)
}

fn propagate_block_order(env: &mut TypeEnv, id: ExprId, tail: ExprId) -> (SeqOrderFact, bool) {
    let fact = env.orders.expr_fact(tail);
    if env.orders.is_array_derived(tail) {
        env.orders.mark_array_derived(id);
    }
    preserve_recv_key_type(env, Some(tail), id, &fact);
    (fact, env.orders.has_expr_fact(tail))
}

fn propagate_field_order(env: &mut TypeEnv, id: ExprId, pure: TypeId) -> (SeqOrderFact, bool) {
    if env.coll_ops.get(&id) == Some(&CollectionOp::MapKeys) {
        return (
            SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity())),
            false,
        );
    }
    if env.selected_calls.get(id.0).is_some() {
        return (propagate_selected_fn_order(env, id, pure), false);
    }
    (intrinsic_type_order(env, pure), false)
}

fn propagate_range_order(env: &TypeEnv, pure: TypeId) -> SeqOrderFact {
    if let Some(TypeNode::Range { elem, .. }) = env.arena.get(pure)
        && is_int_type_len_le_one(&env.arena, *elem)
    {
        return SeqOrderFact::Trivial;
    }
    SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
}

fn propagate_if_node(
    env: &mut TypeEnv,
    id: ExprId,
    then_br: ExprId,
    else_br: Option<ExprId>,
) -> (SeqOrderFact, bool) {
    let then_dead = is_never_expr(env, then_br);
    let pin =
        env.orders.has_expr_fact(then_br) || else_br.is_some_and(|e| env.orders.has_expr_fact(e));
    let Some(eb) = else_br else {
        let f = if then_dead {
            SeqOrderFact::Trivial
        } else {
            SeqOrderFact::Unknown
        };
        return (f, pin);
    };
    let else_dead = is_never_expr(env, eb);
    let mut live = Vec::with_capacity(2);
    if !then_dead {
        live.push(then_br);
    }
    if !else_dead {
        live.push(eb);
    }
    let fact = join_branch_facts(env, id, &live);
    (fact, pin)
}

fn propagate_else_node(
    env: &mut TypeEnv,
    id: ExprId,
    base: ExprId,
    arms: &[zed_syntax::ast::ElseArm],
) -> (SeqOrderFact, bool) {
    let mut live = vec![base];
    for arm in arms {
        if !is_never_expr(env, arm.body) {
            live.push(arm.body);
        }
    }
    let fact = join_branch_facts(env, id, &live);
    (fact, env.orders.has_expr_fact(base))
}

fn propagate_match_node(
    env: &mut TypeEnv,
    id: ExprId,
    arms: &[zed_syntax::ast::MatchArm],
) -> (SeqOrderFact, bool) {
    let mut live = Vec::with_capacity(arms.len());
    for arm in arms {
        if !is_never_expr(env, arm.body) {
            live.push(arm.body);
        }
    }
    (join_branch_facts(env, id, &live), false)
}

fn join_branch_facts(env: &mut TypeEnv, dst_id: ExprId, live: &[ExprId]) -> SeqOrderFact {
    let mut acc: Option<SeqOrderFact> = None;
    let mut any_arr = false;
    for &eid in live {
        let f = env.orders.expr_fact(eid);
        any_arr |= env.orders.is_array_derived(eid);
        acc = Some(match acc {
            None => f,
            Some(prev) => prev.join(&f),
        });
    }
    if any_arr {
        env.orders.mark_array_derived(dst_id);
    }
    let out = acc.unwrap_or(SeqOrderFact::Trivial);
    if matches!(out, SeqOrderFact::Ordered(ref r) if r.key_id.canonical != "map_key")
        && let Some(kty) = join_expr_key_types(env, live)
    {
        env.orders.set_expr_key_type(dst_id, kty);
    }
    out
}

fn join_expr_key_types(env: &mut TypeEnv, exprs: &[ExprId]) -> Option<TypeId> {
    let mut ktys = Vec::new();
    for &eid in exprs {
        if matches!(env.orders.expr_fact(eid), SeqOrderFact::Ordered(_)) {
            ktys.push(env.orders.expr_key_type(eid)?);
        }
    }
    if ktys.is_empty() {
        None
    } else if ktys.len() == 1 {
        Some(ktys[0])
    } else {
        Some(env.arena.union(ktys))
    }
}

fn is_array_derived_remap(env: &TypeEnv, call_id: ExprId, receiver: ExprId) -> bool {
    let from_array_plan = matches!(
        env.remaps.plans.get(&call_id).map(|p| p.op),
        Some(
            RemapOpKind::Discard {
                is_array_src: true,
                ..
            } | RemapOpKind::Rekey {
                is_array_src: true,
                ..
            }
        )
    );
    from_array_plan || env.orders.is_array_derived(receiver)
}

fn suppress_map_key_fact(fact: SeqOrderFact) -> SeqOrderFact {
    if matches!(&fact, SeqOrderFact::Ordered(r) if r.key_id.canonical == "map_key") {
        SeqOrderFact::Unknown
    } else {
        fact
    }
}

fn map_key_order_fact(recv_fact: &SeqOrderFact) -> SeqOrderFact {
    if recv_fact.is_trivial() {
        SeqOrderFact::Trivial
    } else {
        SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::from_canonical(
            "map_key",
        )))
    }
}

fn is_morphism_expr(env: &mut TypeEnv, id: ExprId) -> bool {
    env.expr_types.get(id.0).copied().is_some_and(|rt| {
        let rp = without_atoms(&mut env.arena, rt);
        matches!(env.arena.get(rp), Some(TypeNode::Morphism { .. }))
    })
}

fn propagate_method_call_order(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    receiver: ExprId,
    method: zed_intern::SymId,
    pure: TypeId,
) -> (SeqOrderFact, bool) {
    if env.selected_calls.get(call_id.0).is_some() {
        return (propagate_selected_fn_order(env, call_id, pure), false);
    }
    if env.coll_ops.get(&call_id) == Some(&CollectionOp::MapKeys) {
        return (
            SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity())),
            false,
        );
    }
    let Some(mname) = inputs.interner.resolve(method) else {
        return (intrinsic_type_order(env, pure), false);
    };
    let recv_fact = env.orders.expr_fact(receiver);
    let recv_is_map = is_morphism_expr(env, receiver);
    let out_is_map = matches!(env.arena.get(pure), Some(TypeNode::Morphism { .. }));
    let array_derived =
        is_array_derived_remap(env, call_id, receiver) || (out_is_map && !recv_is_map);
    if array_derived {
        env.orders.mark_array_derived(call_id);
    }
    let genuine_map = recv_is_map && out_is_map && !array_derived;
    let (_, arg_exprs) = extract_call_arg_exprs(inputs.ast, call_id);
    match mname {
        "where" | "discard" | "discardTopDown" => {
            if genuine_map {
                return (map_key_order_fact(&recv_fact), false);
            }
            let seq_recv = suppress_map_key_fact(recv_fact);
            let out = seq_recv.preserve_subsequence();
            preserve_recv_key_type(env, Some(receiver), call_id, &out);
            env.orders.record_plan(
                call_id,
                SeqOrderPlan::FilterOrder {
                    input_order: seq_recv,
                    output_order: out.clone(),
                },
            );
            (out, array_derived || env.orders.has_expr_fact(receiver))
        }
        "map" => {
            if genuine_map {
                return (map_key_order_fact(&recv_fact), false);
            }
            let seq_recv = suppress_map_key_fact(recv_fact);
            let out = propagate_map_call(env, inputs, call_id, receiver, seq_recv, &arg_exprs);
            (out, array_derived || env.orders.has_expr_fact(receiver))
        }
        "slice" => {
            let seq_recv = suppress_map_key_fact(recv_fact);
            let plan = RangeSlicePlan::positional(
                &seq_recv,
                is_type_len_le_one(&env.arena, pure),
                "positional `slice(lo, hi)` preserves source order relation",
            );
            let out = plan.output_order.clone();
            preserve_recv_key_type(env, Some(receiver), call_id, &out);
            env.orders
                .record_plan(call_id, SeqOrderPlan::RangeSlice(plan));
            (out, true)
        }
        _ => (intrinsic_type_order(env, pure), false),
    }
}

fn propagate_call_order(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    callee: ExprId,
    args: &[zed_syntax::ast::CallArg],
    pure: TypeId,
) -> (SeqOrderFact, bool) {
    if env.selected_calls.get(call_id.0).is_some() {
        return (propagate_selected_fn_order(env, call_id, pure), false);
    }
    if let Some(Expr::Name(sym)) = inputs.ast.expr(callee) {
        match inputs.interner.resolve(*sym) {
            Some("Set") => {
                let f = if args.len() <= 1 {
                    SeqOrderFact::Trivial
                } else {
                    SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
                };
                return (f, false);
            }
            Some("discard" | "discardTopDown") => {
                if let Some(recv) = args.first().and_then(|a| a.value) {
                    let recv_fact = env.orders.expr_fact(recv);
                    let recv_is_map = is_morphism_expr(env, recv);
                    let out_is_map = matches!(env.arena.get(pure), Some(TypeNode::Morphism { .. }));
                    let array_derived =
                        is_array_derived_remap(env, call_id, recv) || (out_is_map && !recv_is_map);
                    if array_derived {
                        env.orders.mark_array_derived(call_id);
                    }
                    let genuine_map = recv_is_map && out_is_map && !array_derived;
                    if genuine_map {
                        return (map_key_order_fact(&recv_fact), false);
                    }
                    let seq_recv = suppress_map_key_fact(recv_fact);
                    let out = seq_recv.preserve_subsequence();
                    preserve_recv_key_type(env, Some(recv), call_id, &out);
                    env.orders.record_plan(
                        call_id,
                        SeqOrderPlan::FilterOrder {
                            input_order: seq_recv,
                            output_order: out.clone(),
                        },
                    );
                    return (out, array_derived || env.orders.has_expr_fact(recv));
                }
            }
            _ => {}
        }
    }
    (intrinsic_type_order(env, pure), false)
}

fn propagate_map_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    receiver: ExprId,
    recv_fact: SeqOrderFact,
    arg_exprs: &[ExprId],
) -> SeqOrderFact {
    let Some(&map_fn) = arg_exprs.first() else {
        return SeqOrderFact::Unknown;
    };
    let elem_ty = env
        .expr_types
        .get(receiver.0)
        .copied()
        .map(|rt| without_atoms(&mut env.arena, rt))
        .and_then(|rt| extract_collection_shape(&mut env.arena, rt))
        .map_or(env.arena.any, |s| s.val);
    let (out, mono) = propagate_map_lambda_order(
        inputs,
        &mut env.arena,
        &env.binder_defs,
        &recv_fact,
        map_fn,
        elem_ty,
    );
    if matches!(&out, SeqOrderFact::Ordered(r) if r.key_id.as_field_path().is_some()) {
        preserve_recv_key_type(env, Some(receiver), call_id, &out);
    }
    env.orders.record_plan(
        call_id,
        SeqOrderPlan::MapOrder {
            monotonicity: mono,
            input_order: recv_fact,
            output_order: out.clone(),
        },
    );
    out
}

fn propagate_selected_fn_order(env: &mut TypeEnv, call_id: ExprId, pure: TypeId) -> SeqOrderFact {
    if let Some(&def_id) = env.selected_calls.get(call_id.0) {
        if env.orders.is_fn_ret_array_derived(def_id) {
            env.orders.mark_array_derived(call_id);
        }
        if let Some(kty) = env.orders.stored_fn_ret_key_type(def_id) {
            env.orders.set_expr_key_type(call_id, kty);
        }
        if let Some(fact) = env.orders.stored_fn_ret_fact(def_id) {
            return fact.clone();
        }
    }
    intrinsic_type_order(env, pure)
}

pub(crate) fn intrinsic_type_order(env: &TypeEnv, pure: TypeId) -> SeqOrderFact {
    if is_type_len_le_one(&env.arena, pure) {
        return SeqOrderFact::Trivial;
    }
    match env.arena.get(pure) {
        Some(TypeNode::Set(_) | TypeNode::Range { .. }) => {
            SeqOrderFact::Ordered(OrderRelation::strict_asc(OrderKeyId::identity()))
        }
        _ => SeqOrderFact::Unknown,
    }
}

fn is_never_expr(env: &TypeEnv, id: ExprId) -> bool {
    env.expr_types.get(id.0) == Some(&env.arena.never)
}
