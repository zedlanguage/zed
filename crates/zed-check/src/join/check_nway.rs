//! Surface call checking for structural `diff`, n-way `joinN`/`zipN`, interval
//! overlap `intervalJoin`, and canonical range-algebra joins (`R3-02b2`).

use zed_intern::Interner;
use zed_span::Span;
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, project_tuple_elem, without_atoms};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::coll_seq::{expect_arity, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;
use crate::join::check::{CheckedJoinPlan, RangeAlgebraOp};
use crate::join::diag::{diag_incompatible_keys, diag_invalid_interval};
use crate::join::helpers::check_key_validity;
use crate::join::nway::{
    DiffCheckOutcome, NWayCheckOutcome, check_diff_with_syms, check_nway_join_with_syms,
};
use crate::join::policy::{DiffMode, JoinInput, NWayJoinKind, NWayJoinShape, RegionPolicy};
use crate::join::range::{IntervalJoinInput, IntervalOverlapOutcome, check_interval_overlap_join};
use crate::order::SeqOrderFact;
use crate::remap::{extract_collection_shape, wrap_atoms};

pub(crate) fn check_both_handler(
    env: &mut TypeEnv,
    interner: &Interner,
    sa: crate::remap::CollShape,
    sb: crate::remap::CollShape,
    handler: ResolvedCallArg,
) -> (TypeId, TypeId) {
    let fa = extract_atoms(&mut env.arena, handler.ty);
    let pure_fn = without_atoms(&mut env.arena, handler.ty);
    let key_ty = env.arena.inter([sa.permission, sb.permission]);
    match env.arena.get(pure_fn).cloned() {
        Some(TypeNode::Fn { params, ret }) if matches!(params.len(), 2 | 3) => {
            let checks = if params.len() == 2 {
                vec![(sa.val, params[0]), (sb.val, params[1])]
            } else {
                vec![
                    (key_ty, params[0]),
                    (sa.val, params[1]),
                    (sb.val, params[2]),
                ]
            };
            for (actual, param) in checks {
                if !matches!(is_subtype(&env.arena, actual, param), Ok(true)) {
                    let d = invalid_op_diag(
                        &env.arena,
                        interner,
                        handler.span,
                        "join3",
                        &[actual, param],
                        "`join3` both-region handler parameter type mismatch",
                    );
                    push_constrained_diag(env, interner, d);
                    return (fa, env.arena.never);
                }
            }
            (fa, ret)
        }
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                handler.span,
                "join3",
                &[pure_fn],
                "`join3` both-region handler must be a 2- or 3-argument function",
            );
            push_constrained_diag(env, interner, d);
            (fa, env.arena.never)
        }
    }
}

pub(crate) fn check_diff_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    if args.len() != 2 && args.len() != 3 {
        let _ = expect_arity(env, "diff", 2, args.len(), site.span);
        return env.arena.never;
    }
    let mode = args.get(2).map_or(DiffMode::Symmetric, |a| {
        parse_diff_mode_arg(env, inputs.interner, *a)
    });
    let atoms_l = extract_atoms(&mut env.arena, args[0].ty);
    let atoms_r = extract_atoms(&mut env.arena, args[1].ty);
    let ji_l = JoinInput::new(
        without_atoms(&mut env.arena, args[0].ty),
        SeqOrderFact::Unknown,
        args[0].span,
    );
    let ji_r = JoinInput::new(
        without_atoms(&mut env.arena, args[1].ty),
        SeqOrderFact::Unknown,
        args[1].span,
    );
    let syms = env.joins.atoms;
    match check_diff_with_syms(
        &mut env.arena,
        inputs.interner,
        syms,
        &ji_l,
        &ji_r,
        mode,
        site.span,
    ) {
        DiffCheckOutcome::Checked(plan) => {
            let res_ty = plan.result_ty;
            env.orders
                .set_expr_fact(site.call_id, plan.output_order.clone());
            env.joins
                .record_plan(site.call_id, CheckedJoinPlan::Diff(plan));
            let all_atoms = env.arena.union([atoms_l, atoms_r]);
            wrap_atoms(env, res_ty, all_atoms)
        }
        DiffCheckOutcome::Rejected(diag) => {
            push_constrained_diag(env, inputs.interner, *diag);
            env.arena.never
        }
    }
}

pub(crate) fn check_nway_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    kind: NWayJoinKind,
    args: &[ResolvedCallArg],
) -> TypeId {
    let mut j_inputs = Vec::with_capacity(args.len());
    let mut atoms = Vec::new();
    for a in args {
        let (ats, pure) = split_arg(env, a.ty);
        atoms.extend(ats);
        j_inputs.push(JoinInput::new(pure, SeqOrderFact::Unknown, a.span));
    }
    let syms = env.joins.atoms;
    match check_nway_join_with_syms(
        &mut env.arena,
        inputs.interner,
        syms,
        &j_inputs,
        kind,
        NWayJoinShape::Flat,
        site.span,
    ) {
        NWayCheckOutcome::Checked(plan) => {
            let res_ty = plan.result_ty;
            env.orders
                .set_expr_fact(site.call_id, plan.output_order.clone());
            env.joins
                .record_plan(site.call_id, CheckedJoinPlan::NWay(plan));
            let atom_ty = env.arena.union(atoms);
            wrap_atoms(env, res_ty, atom_ty)
        }
        NWayCheckOutcome::Rejected(diag) => {
            push_constrained_diag(env, inputs.interner, *diag);
            env.arena.never
        }
    }
}

pub(crate) fn check_interval_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    args: &[ResolvedCallArg],
) -> TypeId {
    if args.len() != 2 && args.len() != 3 {
        let _ = expect_arity(env, "intervalJoin", 2, args.len(), site.span);
        return env.arena.never;
    }
    let half_open = args
        .get(2)
        .is_some_and(|a| parse_overlap_kind_arg(env, inputs.interner, *a));
    let (mut atoms, pure_l) = split_arg(env, args[0].ty);
    let (a_r, pure_r) = split_arg(env, args[1].ty);
    atoms.extend(a_r);
    let (Some(il), Some(ir)) = (
        extract_interval_triple(env, pure_l, args[0].span),
        extract_interval_triple(env, pure_r, args[1].span),
    ) else {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            site.span,
            "intervalJoin",
            &[pure_l, pure_r],
            "`intervalJoin` expects sequences of `(lo, hi, value)` 3-tuples",
        );
        push_constrained_diag(env, inputs.interner, d);
        return env.arena.never;
    };
    match check_interval_overlap_join(
        &mut env.arena,
        inputs.interner,
        &il,
        &ir,
        half_open,
        site.span,
    ) {
        IntervalOverlapOutcome::Checked(plan) => {
            let out_ty = env.arena.array(plan.pair_val_ty);
            env.orders
                .set_expr_fact(site.call_id, plan.output_order.clone());
            env.joins
                .record_plan(site.call_id, CheckedJoinPlan::IntervalOverlap(plan));
            let atom_ty = env.arena.union(atoms);
            wrap_atoms(env, out_ty, atom_ty)
        }
        IntervalOverlapOutcome::Rejected(diag) => {
            push_constrained_diag(env, inputs.interner, *diag);
            env.arena.never
        }
    }
}

pub(crate) fn check_range_alg_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    op: RangeAlgebraOp,
    args: &[ResolvedCallArg],
) -> TypeId {
    if !expect_arity(env, "rangeAlgebra", 2, args.len(), site.span) {
        return env.arena.never;
    }
    let (mut atoms, pure_l) = split_arg(env, args[0].ty);
    let (a_r, pure_r) = split_arg(env, args[1].ty);
    atoms.extend(a_r);
    let (Some((lo_a, hi_a)), Some((lo_b, hi_b))) = (
        extract_range_pair(env, pure_l),
        extract_range_pair(env, pure_r),
    ) else {
        let d = invalid_op_diag(
            &env.arena,
            inputs.interner,
            site.span,
            "rangeAlgebra",
            &[pure_l, pure_r],
            "range-algebra joins expect sequences of `(lo, hi)` 2-tuples",
        );
        push_constrained_diag(env, inputs.interner, d);
        return env.arena.never;
    };
    let Some(ep_ty) = validate_range_alg_endpoints(
        env,
        inputs.interner,
        (lo_a, hi_a, args[0].span),
        (lo_b, hi_b, args[1].span),
        site.span,
    ) else {
        return env.arena.never;
    };
    let pair_ty = env.arena.tuple([ep_ty, ep_ty]);
    let out_ty = env.arena.array(pair_ty);
    env.joins.record_plan(
        site.call_id,
        CheckedJoinPlan::RangeAlgebra {
            op,
            endpoint_ty: ep_ty,
        },
    );
    let atom_ty = env.arena.union(atoms);
    wrap_atoms(env, out_ty, atom_ty)
}

fn validate_range_alg_endpoints(
    env: &mut TypeEnv,
    interner: &Interner,
    left: (TypeId, TypeId, Span),
    right: (TypeId, TypeId, Span),
    span: Span,
) -> Option<TypeId> {
    let ((lo_a, hi_a, sp_a), (lo_b, hi_b, sp_b)) = (left, right);
    for (ep, sp) in [(lo_a, sp_a), (hi_a, sp_a), (lo_b, sp_b), (hi_b, sp_b)] {
        if let Err(diag) = check_key_validity(&env.arena, interner, "rangeAlgebra", ep, sp) {
            push_constrained_diag(env, interner, *diag);
            return None;
        }
    }
    for (lo, hi, sp) in [(lo_a, hi_a, sp_a), (lo_b, hi_b, sp_b)] {
        if lo != env.arena.never
            && hi != env.arena.never
            && !env.arena.carriers(lo).intersects(env.arena.carriers(hi))
        {
            let d = diag_invalid_interval(&env.arena, interner, lo, hi, sp);
            push_constrained_diag(env, interner, d);
            return None;
        }
    }
    let left_ep = env.arena.union([lo_a, hi_a]);
    let right_ep = env.arena.union([lo_b, hi_b]);
    if left_ep != env.arena.never
        && right_ep != env.arena.never
        && !env
            .arena
            .carriers(left_ep)
            .intersects(env.arena.carriers(right_ep))
    {
        let d = diag_incompatible_keys(
            &env.arena,
            interner,
            "rangeAlgebra",
            (left_ep, sp_a),
            (right_ep, sp_b),
            span,
        );
        push_constrained_diag(env, interner, d);
        return None;
    }
    Some(env.arena.union([left_ep, right_ep]))
}

fn extract_interval_triple(
    env: &mut TypeEnv,
    coll_ty: TypeId,
    span: Span,
) -> Option<IntervalJoinInput> {
    let shape = extract_collection_shape(&mut env.arena, coll_ty)?;
    if shape.val == env.arena.never {
        return Some(IntervalJoinInput::new(
            env.arena.never,
            env.arena.never,
            env.arena.never,
            None,
            SeqOrderFact::Trivial,
            span,
        ));
    }
    let triple_any = env
        .arena
        .tuple([env.arena.any, env.arena.any, env.arena.any]);
    if !is_subtype(&env.arena, shape.val, triple_any).unwrap_or(false) {
        return None;
    }
    let lo = project_tuple_elem(&mut env.arena, shape.val, 3, 0);
    let hi = project_tuple_elem(&mut env.arena, shape.val, 3, 1);
    let val = project_tuple_elem(&mut env.arena, shape.val, 3, 2);
    Some(IntervalJoinInput::new(
        lo,
        hi,
        val,
        None,
        SeqOrderFact::Unknown,
        span,
    ))
}

fn extract_range_pair(env: &mut TypeEnv, coll_ty: TypeId) -> Option<(TypeId, TypeId)> {
    let shape = extract_collection_shape(&mut env.arena, coll_ty)?;
    if shape.val == env.arena.never {
        return Some((env.arena.never, env.arena.never));
    }
    let pair_any = env.arena.tuple([env.arena.any, env.arena.any]);
    if !is_subtype(&env.arena, shape.val, pair_any).unwrap_or(false) {
        return None;
    }
    let lo = project_tuple_elem(&mut env.arena, shape.val, 2, 0);
    let hi = project_tuple_elem(&mut env.arena, shape.val, 2, 1);
    Some((lo, hi))
}

fn atom_tag_name<'a>(env: &TypeEnv, interner: &'a Interner, ty: TypeId) -> Option<&'a str> {
    match env.arena.get(ty) {
        Some(TypeNode::Atom(sym)) => interner.resolve(*sym),
        _ => None,
    }
}

pub(crate) fn parse_region_policy_arg(
    env: &mut TypeEnv,
    interner: &Interner,
    arg: ResolvedCallArg,
) -> RegionPolicy {
    match atom_tag_name(env, interner, arg.ty) {
        Some("drop") => RegionPolicy::Drop,
        Some("keep") => RegionPolicy::Keep,
        Some("assertEmpty") => RegionPolicy::AssertEmpty,
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                arg.span,
                "join3",
                &[arg.ty],
                "`join3` region policy must be `#drop`, `#keep`, or `#assertEmpty`",
            );
            push_constrained_diag(env, interner, d);
            RegionPolicy::Drop
        }
    }
}

fn parse_diff_mode_arg(env: &mut TypeEnv, interner: &Interner, arg: ResolvedCallArg) -> DiffMode {
    match atom_tag_name(env, interner, arg.ty) {
        Some("symmetric") => DiffMode::Symmetric,
        Some("leftOnly") => DiffMode::LeftOnly,
        Some("rightOnly") => DiffMode::RightOnly,
        Some("addedOrChanged") => DiffMode::AddedOrChanged,
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                arg.span,
                "diff",
                &[arg.ty],
                "`diff` mode must be `#symmetric`, `#leftOnly`, `#rightOnly`, or `#addedOrChanged`",
            );
            push_constrained_diag(env, interner, d);
            DiffMode::Symmetric
        }
    }
}

fn parse_overlap_kind_arg(env: &mut TypeEnv, interner: &Interner, arg: ResolvedCallArg) -> bool {
    match atom_tag_name(env, interner, arg.ty) {
        Some("halfOpen") => true,
        Some("closed") => false,
        _ => {
            let d = invalid_op_diag(
                &env.arena,
                interner,
                arg.span,
                "intervalJoin",
                &[arg.ty],
                "`intervalJoin` mode must be `#closed` or `#halfOpen`",
            );
            push_constrained_diag(env, interner, d);
            false
        }
    }
}
