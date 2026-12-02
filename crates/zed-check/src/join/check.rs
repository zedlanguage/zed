//! Surface method & function checking for 3-region binary joins and custom
//! `join3` (`R3-02b2`). N-way, `diff`, interval, and range-algebra checking
//! live in [`crate::join::check_nway`].

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::coll_seq::expect_arity;
use crate::diag_constraints::push_constrained_diag;
use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::join::check_nway::{
    check_both_handler, check_diff_call, check_interval_call, check_nway_call,
    check_range_alg_call, parse_region_policy_arg,
};
use crate::join::domain::{Join3CheckOutcome, Join3Plan, check_binary_join3_with_syms};
use crate::join::helpers::JoinAtomSyms;
use crate::join::nway::{DiffPlan, NWayJoinPlan};
use crate::join::policy::{Join3Policy, JoinInput, NWayJoinKind, RegionPolicy};
use crate::join::range::IntervalOverlapPlan;
use crate::order::SeqOrderFact;
use crate::remap::{CallbackInput, check_remap_callback, extract_collection_shape, wrap_atoms};

/// Canonical range-algebra operation mode (`rangeUnion`, `rangeIntersect`, `rangeDiff`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RangeAlgebraOp {
    /// Coalesced union of half-open intervals.
    Union,
    /// Exact intersection of half-open intervals.
    Intersect,
    /// Exact set difference `a \ b` of half-open intervals.
    Diff,
}

/// Checked static join plan recorded per expression for ZIR and kernel lowering.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum CheckedJoinPlan {
    /// Binary 3-region relational join (named, `leftSemiJoin`, or custom `join3`).
    Binary3 {
        /// Underlying two-bound 3-region plan.
        plan: Join3Plan,
        /// `true` for `leftSemiJoin` (keeps `Both` keys, emits `V_a` instead of `(V_a, V_b)`).
        left_semi: bool,
        /// `true` when custom `(onL, onB, onR)` region handler closures were supplied.
        has_handlers: bool,
    },
    /// Structural persistent `diff(old, new, mode)`.
    Diff(DiffPlan),
    /// N-way relational join (`joinN` / `zipN`).
    NWay(NWayJoinPlan),
    /// Interval overlap join (`intervalJoin`).
    IntervalOverlap(IntervalOverlapPlan),
    /// Range-algebra operation (`rangeUnion` / `rangeIntersect` / `rangeDiff`).
    RangeAlgebra {
        /// Selected algebra operation.
        op: RangeAlgebraOp,
        /// Unified endpoint key type.
        endpoint_ty: TypeId,
    },
}

/// Per-unit checked join plan table stored on [`TypeEnv`] and moved into [`TypedUnit`].
#[derive(Clone, Debug)]
pub(crate) struct JoinTable {
    pub(crate) atoms: JoinAtomSyms,
    plans: FastHashMap<ExprId, CheckedJoinPlan>,
}

impl JoinTable {
    #[must_use]
    pub(crate) fn new(interner: &mut Interner) -> Self {
        Self {
            atoms: JoinAtomSyms::from_interner(interner),
            plans: FastHashMap::default(),
        }
    }

    pub(crate) fn record_plan(&mut self, expr: ExprId, plan: CheckedJoinPlan) {
        self.plans.insert(expr, plan);
    }

    pub(crate) fn plan(&self, expr: ExprId) -> Option<&CheckedJoinPlan> {
        self.plans.get(&expr)
    }
}

impl TypedUnit {
    /// Returns the checked join plan recorded for expression `expr`, if any.
    #[must_use]
    pub fn join_plan(&self, expr: ExprId) -> Option<&CheckedJoinPlan> {
        self.joins.plan(expr)
    }
}

/// Returns `true` when `name` is a built-in free join function name.
#[must_use]
pub(crate) fn is_builtin_join_fn_name(name: &str) -> bool {
    matches!(
        name,
        "joinN"
            | "zipN"
            | "intervalJoin"
            | "rangeUnion"
            | "rangeIntersect"
            | "rangeDiff"
            | "join3"
            | "diff"
    )
}

/// Computes bidirectional expected lambda parameter types for custom `join3` handlers.
pub(crate) fn expected_join_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    if inputs.interner.resolve(method)? != "join3" {
        return None;
    }
    let off = match (recv_ty, args.len()) {
        (Some(_), 7) => 0usize,
        (None, 8) => 1usize,
        _ => return None,
    };
    let lhs_ty = recv_ty.or_else(|| lookup_arg_var_ty(env, inputs, &args[0]))?;
    let pure_a = without_atoms(&mut env.arena, lhs_ty);
    let sa = extract_collection_shape(&mut env.arena, pure_a)?;
    let any = env.arena.any;
    let (rhs_perm, rhs_val) = lookup_arg_var_ty(env, inputs, &args[off])
        .and_then(|t| {
            let p = without_atoms(&mut env.arena, t);
            extract_collection_shape(&mut env.arena, p).map(|sb| (sb.permission, sb.val))
        })
        .unwrap_or((any, any));
    let on_l = if arg_lambda_arity(inputs, &args[off + 4]) == Some(2) {
        env.arena.func([sa.permission, sa.val], any)
    } else {
        env.arena.func([sa.val], any)
    };
    let on_b = if arg_lambda_arity(inputs, &args[off + 5]) == Some(3) {
        env.arena.func([sa.permission, sa.val, rhs_val], any)
    } else {
        env.arena.func([sa.val, rhs_val], any)
    };
    let on_r = if arg_lambda_arity(inputs, &args[off + 6]) == Some(2) {
        env.arena.func([rhs_perm, rhs_val], any)
    } else {
        env.arena.func([rhs_val], any)
    };
    let mut out = vec![any; off + 4];
    out.extend([on_l, on_b, on_r]);
    Some(out)
}

fn lookup_arg_var_ty(env: &TypeEnv, inputs: &CheckInputs<'_>, arg: &CallArg) -> Option<TypeId> {
    match inputs.ast.expr(arg.value?)? {
        Expr::Name(sym) => env
            .lookup_scope_sym(*sym)
            .and_then(|d| env.effective_type(d)),
        _ => None,
    }
}

fn arg_lambda_arity(inputs: &CheckInputs<'_>, arg: &CallArg) -> Option<usize> {
    let e = arg.value?;
    match inputs.ast.expr(e)? {
        Expr::Lambda { params, .. } => Some(params.len()),
        _ => None,
    }
}

/// Checks built-in join free function calls (`joinN`, `zipN`, `intervalJoin`,
/// `rangeUnion`, `rangeIntersect`, `rangeDiff`, `join3`, `diff`).
pub(crate) fn try_check_join_callee(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    callee_span: Span,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    if !is_builtin_join_fn_name(cname) {
        return None;
    }
    env.resolved_builtin_spans.insert(callee_span);
    env.resolved_builtin_spans.insert(site.span);
    match cname {
        "joinN" => Some(check_nway_call(
            env,
            inputs,
            site,
            NWayJoinKind::Inner,
            args,
        )),
        "zipN" => Some(check_nway_call(env, inputs, site, NWayJoinKind::Zip, args)),
        "intervalJoin" => Some(check_interval_call(env, inputs, site, args)),
        "rangeUnion" => Some(check_range_alg_call(
            env,
            inputs,
            site,
            RangeAlgebraOp::Union,
            args,
        )),
        "rangeIntersect" => Some(check_range_alg_call(
            env,
            inputs,
            site,
            RangeAlgebraOp::Intersect,
            args,
        )),
        "rangeDiff" => Some(check_range_alg_call(
            env,
            inputs,
            site,
            RangeAlgebraOp::Diff,
            args,
        )),
        "join3" => Some(check_custom_join3_call(env, inputs, site, args)),
        "diff" => Some(check_diff_call(env, inputs, site, args)),
        _ => None,
    }
}

/// Checks built-in relational join & `diff` UFCS methods on collections.
pub(crate) fn try_check_join_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(site.callee_name)?;
    let recv = args.first()?;
    let pure_r = without_atoms(&mut env.arena, recv.ty);
    if mname == "diff" {
        if args.len() == 2 && matches!(env.arena.get(pure_r), Some(TypeNode::Set(_))) {
            return None;
        }
        extract_collection_shape(&mut env.arena, pure_r)?;
        env.resolved_builtin_spans.insert(site.span);
        return Some(check_diff_call(env, inputs, site, args));
    }
    if mname == "join3" {
        extract_collection_shape(&mut env.arena, pure_r)?;
        env.resolved_builtin_spans.insert(site.span);
        return Some(check_custom_join3_call(env, inputs, site, args));
    }
    let (policy, left_semi) = named_binary_join_policy(mname)?;
    extract_collection_shape(&mut env.arena, pure_r)?;
    env.resolved_builtin_spans.insert(site.span);
    if !expect_arity(env, mname, 1, args.len().saturating_sub(1), site.span) {
        return Some(env.arena.never);
    }
    Some(check_binary_join_pair(
        env, inputs, site, args[0], args[1], policy, left_semi,
    ))
}

fn named_binary_join_policy(name: &str) -> Option<(Join3Policy, bool)> {
    match name {
        "join" | "innerJoin" => Some((Join3Policy::inner_join(), false)),
        "zip" => Some((Join3Policy::zip(), false)),
        "foreignKeyJoin" => Some((Join3Policy::foreign_key_inner(), false)),
        "rightForeignKeyJoin" => Some((Join3Policy::right_foreign_key_inner(), false)),
        "leftJoin" => Some((Join3Policy::left_join(), false)),
        "assertedLeftJoin" => Some((Join3Policy::asserted_left_join(), false)),
        "rightJoin" => Some((Join3Policy::right_join(), false)),
        "assertedRightJoin" => Some((Join3Policy::asserted_right_join(), false)),
        "outerJoin" => Some((Join3Policy::outer_join(), false)),
        "leftAntiJoin" => Some((Join3Policy::left_anti_join(), false)),
        "rightAntiJoin" => Some((Join3Policy::right_anti_join(), false)),
        "leftDiffSubset" => Some((Join3Policy::left_diff_subset(), false)),
        "rightDiffSubset" => Some((Join3Policy::right_diff_subset(), false)),
        "symmetricDiff" => Some((Join3Policy::symmetric_diff(), false)),
        "disjointUnion" => Some((Join3Policy::disjoint_union(), false)),
        "leftSemiJoin" => Some((Join3Policy::inner_join(), true)),
        _ => None,
    }
}

fn check_binary_join_pair(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    lhs: ResolvedCallArg,
    rhs: ResolvedCallArg,
    policy: Join3Policy,
    left_semi: bool,
) -> TypeId {
    let atoms_l = extract_atoms(&mut env.arena, lhs.ty);
    let atoms_r = extract_atoms(&mut env.arena, rhs.ty);
    let pure_l = without_atoms(&mut env.arena, lhs.ty);
    let pure_r = without_atoms(&mut env.arena, rhs.ty);
    let ji_l = JoinInput::new(pure_l, SeqOrderFact::Unknown, lhs.span);
    let ji_r = JoinInput::new(pure_r, SeqOrderFact::Unknown, rhs.span);
    let syms = env.joins.atoms;
    match check_binary_join3_with_syms(
        &mut env.arena,
        inputs.interner,
        syms,
        &ji_l,
        &ji_r,
        policy,
        site.span,
    ) {
        Join3CheckOutcome::Checked(plan) => {
            let mut res_ty = plan.bounds.result_ty;
            if left_semi && let Some(sa) = extract_collection_shape(&mut env.arena, pure_l) {
                res_ty = env.arena.bounded_morphism(
                    plan.bounds.guarantee,
                    plan.bounds.permission,
                    sa.val,
                    plan.bounds.finite,
                );
            }
            env.orders
                .set_expr_fact(site.call_id, plan.output_order.clone());
            env.joins.record_plan(
                site.call_id,
                CheckedJoinPlan::Binary3 {
                    plan,
                    left_semi,
                    has_handlers: false,
                },
            );
            let all_atoms = env.arena.union([atoms_l, atoms_r]);
            wrap_atoms(env, res_ty, all_atoms)
        }
        Join3CheckOutcome::Rejected(diag) => {
            push_constrained_diag(env, inputs.interner, *diag);
            env.arena.never
        }
    }
}

fn check_custom_join3_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    if args.len() != 5 && args.len() != 8 {
        let _ = expect_arity(env, "join3", 5, args.len(), site.span);
        return env.arena.never;
    }
    let pol = Join3Policy::new(
        parse_region_policy_arg(env, inputs.interner, args[2]),
        parse_region_policy_arg(env, inputs.interner, args[3]),
        parse_region_policy_arg(env, inputs.interner, args[4]),
    );
    if args.len() == 5 {
        return check_binary_join_pair(env, inputs, site, args[0], args[1], pol, false);
    }
    let atoms_l = extract_atoms(&mut env.arena, args[0].ty);
    let atoms_r = extract_atoms(&mut env.arena, args[1].ty);
    let pure_l = without_atoms(&mut env.arena, args[0].ty);
    let pure_r = without_atoms(&mut env.arena, args[1].ty);
    let ji_l = JoinInput::new(pure_l, SeqOrderFact::Unknown, args[0].span);
    let ji_r = JoinInput::new(pure_r, SeqOrderFact::Unknown, args[1].span);
    let syms = env.joins.atoms;
    let plan = match check_binary_join3_with_syms(
        &mut env.arena,
        inputs.interner,
        syms,
        &ji_l,
        &ji_r,
        pol,
        site.span,
    ) {
        Join3CheckOutcome::Checked(p) => p,
        Join3CheckOutcome::Rejected(diag) => {
            push_constrained_diag(env, inputs.interner, *diag);
            return env.arena.never;
        }
    };
    let (Some(sa), Some(sb)) = (
        extract_collection_shape(&mut env.arena, pure_l),
        extract_collection_shape(&mut env.arena, pure_r),
    ) else {
        return env.arena.never;
    };
    let (val_ty, h_atoms) = check_join3_handlers(env, inputs.interner, pol, sa, sb, &args[5..8]);
    let morph = env.arena.bounded_morphism(
        plan.bounds.guarantee,
        plan.bounds.permission,
        val_ty,
        plan.bounds.finite,
    );
    let core = if plan.bounds.needs_runtime_assert_empty {
        let ae = env.arena.atom(syms.assert_empty);
        env.arena.union([morph, ae])
    } else {
        morph
    };
    env.orders
        .set_expr_fact(site.call_id, plan.output_order.clone());
    env.joins.record_plan(
        site.call_id,
        CheckedJoinPlan::Binary3 {
            plan,
            left_semi: false,
            has_handlers: true,
        },
    );
    let all_atoms = env.arena.union([atoms_l, atoms_r, h_atoms]);
    wrap_atoms(env, core, all_atoms)
}

fn check_join3_handlers(
    env: &mut TypeEnv,
    interner: &Interner,
    pol: Join3Policy,
    sa: crate::remap::CollShape,
    sb: crate::remap::CollShape,
    handlers: &[ResolvedCallArg],
) -> (TypeId, TypeId) {
    let mut val_tys = Vec::with_capacity(3);
    let mut atom_tys = Vec::with_capacity(6);
    for (pol_r, shape, h) in [
        (pol.left_only, sa, handlers[0]),
        (pol.right_only, sb, handlers[2]),
    ] {
        if pol_r == RegionPolicy::Keep {
            let (_, fa, ret) = check_remap_callback(
                env,
                interner,
                CallbackInput {
                    op_name: "join3",
                    fn_ty: h.ty,
                    unary_in: shape.val,
                    binary_in: (shape.permission, shape.val),
                    span: h.span,
                },
            );
            atom_tys.push(fa);
            atom_tys.push(extract_atoms(&mut env.arena, ret));
            val_tys.push(without_atoms(&mut env.arena, ret));
        }
    }
    if pol.both == RegionPolicy::Keep {
        let (fa, ret) = check_both_handler(env, interner, sa, sb, handlers[1]);
        atom_tys.push(fa);
        atom_tys.push(extract_atoms(&mut env.arena, ret));
        val_tys.push(without_atoms(&mut env.arena, ret));
    }
    (env.arena.union(val_tys), env.arena.union(atom_tys))
}
