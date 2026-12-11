//! Typechecking, static multi-range `is` / `match` classification, and ZIR +
//! kernel elaboration for integer interval sets (`design/04-01 §1.2`,
//! `design/05-04 §5c`).

#![forbid(unsafe_code)]

#[path = "interval_set_elab.rs"]
mod elab;

pub(crate) use self::elab::{
    emit_kernel_interval_set_op, emit_kernel_test_interval_set, emit_zir_interval_set_op,
    emit_zir_test_interval_set, try_lower_kor_interval_set,
};

use zed_domains::Interval;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, ExprId, Pat, PatId, RangeKind, Type as AstType, TypeId as AstTypeId,
};
use zed_types::{
    CanonicalIntervalSet, ClosedInterval, TypeArena, TypeId, TypeNode, extract_atoms,
    extract_i64_interval_set, is_subtype, without_atoms,
};
use zed_zir::{TestIntervalSetSpec, ZirInterval};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::coll_ops::{CollectionOp, emit_invalid_op, with_atoms};
use crate::coll_seq::{expect_arity, require_finite, require_int, split_arg};
use crate::env::{TypeEnv, TypedUnit};
use crate::lit::parse_int_lexeme;

/// Field name branding the canonical `IntervalSet` structural type.
pub const INTERVAL_SET_BRAND_FIELD: &str = "__zed_interval_set";
/// Atom tag branding the canonical `IntervalSet` structural type.
pub const INTERVAL_SET_BRAND_ATOM: &str = "intervalSet";

/// Classified lowering target for `expr is [not] T` in both ZIR and kernel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum IsTestKind {
    /// Dynamic atom tag test (`x is #tag` / `x is not #tag`).
    Atom(SymId),
    /// Dynamic universal atom test (`x is #_` with `invert = false`, or non-atom
    /// complement test `x is T` on `T | #atoms` with `invert = true`).
    AnyAtom { invert: bool },
    /// Statically decided boolean result (`BoolLit(b)`).
    Const(bool),
    /// Static canonical multi-interval integer test (`TestIntervalSet`).
    IntervalSet(TestIntervalSetSpec),
    /// Dynamic runtime tag/shape/interval type test (`ZEDTY\x01\x00\x00`).
    TypeTest(zed_zir::TypeTestSpec),
}

/// Constructs the canonical branded `IntervalSet` [`TypeId`] in `arena`.
#[must_use]
pub fn make_interval_set_type(arena: &mut TypeArena, interner: &mut Interner) -> TypeId {
    let field = interner.intern(INTERVAL_SET_BRAND_FIELD);
    let tag = interner.intern(INTERVAL_SET_BRAND_ATOM);
    let tag_ty = arena.atom(tag);
    arena.record([(field, tag_ty)])
}

/// Lowers the built-in type name `IntervalSet` into `env.interval_set_ty`.
pub(crate) fn lower_interval_set_named_type(
    env: &mut TypeEnv,
    name: &str,
    span: Span,
) -> Option<TypeId> {
    if name == "IntervalSet" {
        env.resolved_builtin_spans.insert(span);
        Some(env.interval_set_ty)
    } else {
        None
    }
}

/// Converts a [`CanonicalIntervalSet`] into a [`TestIntervalSetSpec`].
#[must_use]
pub fn canonical_to_zir_spec(set: &CanonicalIntervalSet, negated: bool) -> TestIntervalSetSpec {
    let intervals = set
        .intervals()
        .iter()
        .map(|iv| ZirInterval {
            lo: iv.lo,
            hi: iv.hi,
        })
        .collect();
    TestIntervalSetSpec {
        intervals,
        negated,
        constant_time: false,
    }
}

/// Classifies an `expr is [not] T` expression for ZIR and kernel lowering.
pub(crate) fn classify_is_expr(
    typed: &TypedUnit,
    ast: &AstArena,
    eid: ExprId,
    negated: bool,
    ast_ty: AstTypeId,
) -> Option<IsTestKind> {
    if let Some(AstType::Atom(sym)) = ast.ty(ast_ty) {
        return Some(IsTestKind::Atom(*sym));
    }
    if let Some(TypeNode::BoolLit(b)) = typed.expr_type(eid).and_then(|t| typed.arena.get(t)) {
        return Some(IsTestKind::Const(*b));
    }
    if let Some(invert) = crate::prelude_corpus::classify_atom_complement_is(typed, ast, eid) {
        return Some(IsTestKind::AnyAtom { invert });
    }
    if let Some(spec) = extract_is_expr_spec(typed, eid, negated) {
        return Some(IsTestKind::IntervalSet(spec));
    }
    crate::elab::lower_is::classify_dynamic_is_expr(typed, eid, negated).map(IsTestKind::TypeTest)
}

/// Extracts a finite `i64` [`TestIntervalSetSpec`] for an `is` expression, if applicable.
pub(crate) fn extract_is_expr_spec(
    typed: &TypedUnit,
    eid: ExprId,
    negated: bool,
) -> Option<TestIntervalSetSpec> {
    let ty = typed.is_test_type(eid)?;
    let set = extract_i64_interval_set(&typed.arena, ty)?;
    let ct = typed.effects.dead_branches.requires_constant_time(eid);
    Some(canonical_to_zir_spec(&set, negated).with_constant_time(ct))
}

/// Extracts a finite `i64` [`TestIntervalSetSpec`] for a `Pat::Is` pattern, if applicable.
pub(crate) fn extract_is_pat_spec(typed: &TypedUnit, pid: PatId) -> Option<TestIntervalSetSpec> {
    let ty = typed.pat_is_type(pid)?;
    let set = extract_i64_interval_set(&typed.arena, ty)?;
    let ct = typed.effects.dead_branches.pat_requires_constant_time(pid);
    Some(canonical_to_zir_spec(&set, false).with_constant_time(ct))
}

/// Attempts to collapse a pure multi-range/literal integer `Pat::Or` into a
/// single canonical [`TestIntervalSetSpec`] (iterative, zero native recursion).
pub(crate) fn extract_or_pat_spec(
    ast: &AstArena,
    interner: &Interner,
    items: &[PatId],
) -> Option<TestIntervalSetSpec> {
    let mut stack: Vec<PatId> = items.to_vec();
    let mut raw: Vec<ClosedInterval> = Vec::with_capacity(items.len());
    while let Some(pid) = stack.pop() {
        match ast.pat(pid)? {
            Pat::Or(sub) if !sub.is_empty() => stack.extend_from_slice(sub),
            Pat::Int { neg, text } => {
                let n = parse_int_lexeme(interner.resolve(*text)?, *neg)?.to_i64()?;
                raw.push(ClosedInterval::singleton(n));
            }
            Pat::Range {
                low,
                kind: kind @ (RangeKind::Through | RangeKind::Below),
                high: Some(hi_pid),
            } => {
                let lo = pat_i64(ast, interner, *low)?;
                let hi_raw = pat_i64(ast, interner, *hi_pid)?;
                let hi = match kind {
                    RangeKind::Through => hi_raw,
                    _ => hi_raw.checked_sub(1)?,
                };
                if let Some(iv) = ClosedInterval::new(lo, hi) {
                    raw.push(iv);
                }
            }
            _ => return None,
        }
    }
    let set = CanonicalIntervalSet::from_intervals(raw);
    Some(canonical_to_zir_spec(&set, false))
}

fn pat_i64(ast: &AstArena, interner: &Interner, pid: PatId) -> Option<i64> {
    let Pat::Int { neg, text } = ast.pat(pid)? else {
        return None;
    };
    parse_int_lexeme(interner.resolve(*text)?, *neg)?.to_i64()
}

/// Checks `IntervalSet(...)` constructor calls (`IntervalSet()`,
/// `IntervalSet([0..<32, 92, 127, 128..=159])`, `IntervalSet(0..<32)`, or variadic).
pub(crate) fn check_interval_set_ctor(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    args: &[ResolvedCallArg],
) -> TypeId {
    if args.is_empty() {
        env.coll_ops.insert(call_id, CollectionOp::IntervalSetEmpty);
        return env.interval_set_ty;
    }
    let mut atoms = Vec::new();
    if args.len() == 1 {
        let (a, pure) = split_arg(env, args[0].ty);
        atoms.extend(a);
        match env.arena.get(pure).cloned() {
            Some(TypeNode::Array { elem, .. }) => {
                let (ea, ep) = split_arg(env, elem);
                // Multiple array elements can fail simultaneously and merge into `#errs(...)`.
                atoms.extend(ea.iter().copied());
                atoms.extend(ea);
                check_interval_elem(env, interner, "IntervalSet", ep, args[0].span);
            }
            _ => check_interval_elem(env, interner, "IntervalSet", pure, args[0].span),
        }
    } else {
        for arg in args {
            let (a, pure) = split_arg(env, arg.ty);
            atoms.extend(a);
            check_interval_elem(env, interner, "IntervalSet", pure, arg.span);
        }
    }
    env.coll_ops.insert(call_id, CollectionOp::IntervalSetMake);
    let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
    with_atoms(&mut env.arena, env.interval_set_ty, bubbled)
}

/// Checks static namespace calls `IntervalSet.empty()` and
/// `IntervalSet.fromRange(r)` / `IntervalSet.fromRange(lo, hi)`.
pub(crate) fn check_interval_set_static_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    callee_span: Span,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = interner.resolve(method)?;
    env.resolved_builtin_spans.insert(callee_span);
    env.resolved_builtin_spans.insert(span);
    match mname {
        "empty" => {
            let _ = expect_arity(env, "IntervalSet.empty", 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::IntervalSetEmpty);
            Some(env.interval_set_ty)
        }
        "fromRange" => {
            let mut atoms = Vec::new();
            if args.len() == 1 {
                let (a, pure) = split_arg(env, args[0].ty);
                atoms.extend(a);
                if matches!(env.arena.get(pure), Some(TypeNode::Range { .. })) {
                    check_interval_elem(env, interner, "fromRange", pure, args[0].span);
                } else if pure != env.arena.never {
                    emit_invalid_op(
                        env,
                        interner,
                        args[0].span,
                        "fromRange",
                        &[pure],
                        "1-arg `IntervalSet.fromRange` requires a finite integer `Range`",
                    );
                }
            } else if args.len() == 2 {
                let (a0, p0) = split_arg(env, args[0].ty);
                let (a1, p1) = split_arg(env, args[1].ty);
                atoms.extend(a0);
                atoms.extend(a1);
                require_int(env, interner, "fromRange", p0, args[0].span);
                require_int(env, interner, "fromRange", p1, args[1].span);
            } else {
                let _ = expect_arity(env, "IntervalSet.fromRange", 2, args.len(), span);
            }
            env.coll_ops
                .insert(call_id, CollectionOp::IntervalSetFromRange);
            let bubbled = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms);
            Some(with_atoms(&mut env.arena, env.interval_set_ty, bubbled))
        }
        _ => None,
    }
}

/// Checks instance methods on `IntervalSet` (`.contains`, `.union`,
/// `.intersect`/`.inter`, `.diff`, `.len`, `.interval_count`/`.count`, `.is_empty`).
pub(crate) fn check_interval_set_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    match name {
        "contains" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, p) = split_arg(env, args[0].ty);
                require_int(env, interner, name, p, args[0].span);
                a
            } else {
                Vec::new()
            };
            env.coll_ops
                .insert(call_id, CollectionOp::IntervalSetContains);
            Some((atoms, env.arena.bool_ty))
        }
        "union" | "intersect" | "inter" | "diff" => {
            let atoms = if expect_arity(env, name, 1, args.len(), span) {
                let (a, p) = split_arg(env, args[0].ty);
                check_interval_elem(env, interner, name, p, args[0].span);
                a
            } else {
                Vec::new()
            };
            let op = match name {
                "union" => CollectionOp::IntervalSetUnion,
                "intersect" | "inter" => CollectionOp::IntervalSetIntersect,
                _ => CollectionOp::IntervalSetDiff,
            };
            env.coll_ops.insert(call_id, op);
            Some((atoms, env.interval_set_ty))
        }
        "interval_count" | "count" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops.insert(call_id, CollectionOp::IntervalSetCount);
            Some((Vec::new(), non_neg))
        }
        "is_empty" => {
            let _ = expect_arity(env, name, 0, args.len(), span);
            env.coll_ops
                .insert(call_id, CollectionOp::IntervalSetIsEmpty);
            Some((Vec::new(), env.arena.bool_ty))
        }
        _ => None,
    }
}

/// Checks `r.union(other)` / `r.intersect(other)` / `r.diff(other)` on finite `Range(int)`.
#[expect(
    clippy::too_many_arguments,
    reason = "range interval-set algebra checker inspects receiver, element type, args, and span"
)]
pub(crate) fn check_range_interval_set_method(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    recv_ty: TypeId,
    elem: TypeId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<(Vec<TypeId>, TypeId)> {
    if !matches!(name, "union" | "intersect" | "inter" | "diff") {
        return None;
    }
    require_finite(env, interner, name, recv_ty, span);
    require_int(env, interner, name, elem, span);
    check_interval_set_method(env, interner, call_id, name, args, span)
}

/// Checks `x in s` / `x not in s` when `s: IntervalSet`.
pub(crate) fn check_interval_set_in_op(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    negated: bool,
    key_ty: TypeId,
    atoms_r: TypeId,
    span: Span,
) -> TypeId {
    let op_str = if negated { "not in" } else { "in" };
    let atoms_k = extract_atoms(&mut env.arena, key_ty);
    let pure_k = without_atoms(&mut env.arena, key_ty);
    if pure_k != env.arena.never
        && !is_subtype(&env.arena, pure_k, env.arena.int_ty).unwrap_or(false)
    {
        emit_invalid_op(
            env,
            interner,
            span,
            op_str,
            &[pure_k, env.interval_set_ty],
            "`IntervalSet` membership requires an integer key",
        );
    }
    let op = if negated {
        CollectionOp::IntervalSetNotContains
    } else {
        CollectionOp::IntervalSetContains
    };
    env.coll_ops.insert(id, op);
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_k]);
    if pure_k == env.arena.never {
        bub
    } else {
        let bool_ty = env.arena.bool_ty;
        with_atoms(&mut env.arena, bool_ty, bub)
    }
}

fn check_interval_elem(
    env: &mut TypeEnv,
    interner: &Interner,
    op_name: &str,
    ty: TypeId,
    span: Span,
) {
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if cur == env.arena.never || cur == env.interval_set_ty {
            continue;
        }
        match env.arena.get(cur).cloned() {
            Some(TypeNode::Union(members)) => stack.extend(members),
            Some(TypeNode::Int(_)) => {}
            Some(TypeNode::Range { elem, .. }) => {
                require_finite(env, interner, op_name, cur, span);
                require_int(env, interner, op_name, elem, span);
            }
            _ => emit_invalid_op(
                env,
                interner,
                span,
                op_name,
                &[cur],
                "`IntervalSet` expects `int`, finite integer `Range`, or `IntervalSet` operands",
            ),
        }
    }
}
