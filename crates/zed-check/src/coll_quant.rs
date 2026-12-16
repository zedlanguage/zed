//! Wave Q1 collection quantifiers (`any`/`all`/`none`/`count(p)`), uniform `isEmpty`/`nonEmpty`,
//! `Array`/`Bytes` membership, and `Set` predicates (`design/03-03 §3.4.1`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, IntDomain, Interval};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{CallArg, Expr, ExprId};
use zed_types::{TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::atom_bubble::merge_operand_atoms;
use crate::calls::ResolvedCallArg;
use crate::coll_ops::{CollQuantCarrier, CollQuantKind, CollectionOp};
use crate::coll_seq::{expect_arity, require_finite, split_arg};
use crate::diag::invalid_op_diag;
use crate::diag_constraints::push_constrained_diag;
use crate::env::TypeEnv;
use crate::infer::CheckInputs;

const MAX_BYTE_VAL: i64 = 255;

/// Extracted uniform shape of any collection carrier.
#[derive(Clone, Debug)]
pub(crate) struct QuantShape {
    pub(crate) carrier: CollQuantCarrier,
    pub(crate) key_ty: TypeId,
    pub(crate) val_ty: TypeId,
    pub(crate) len_dom: Option<IntDomain>,
    pub(crate) unbounded: bool,
}

/// Classifies `pure_ty` into one of the 7 uniform collection carriers.
pub(crate) fn classify_quant_carrier(env: &mut TypeEnv, pure_ty: TypeId) -> Option<QuantShape> {
    if pure_ty == env.interval_set_ty {
        return Some(QuantShape {
            carrier: CollQuantCarrier::IntervalSet,
            key_ty: env.arena.int_ty,
            val_ty: env.arena.int_ty,
            len_dom: None,
            unbounded: false,
        });
    }
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    match env.arena.get(pure_ty).cloned()? {
        TypeNode::Array { elem, len } => Some(QuantShape {
            carrier: CollQuantCarrier::Array,
            key_ty: non_neg,
            val_ty: elem,
            len_dom: len,
            unbounded: false,
        }),
        TypeNode::Morphism {
            guarantee,
            permission,
            val,
            finite,
            ..
        } => {
            let (len_dom, is_seq_arr) = if permission == env.arena.never {
                (Some(IntDomain::singleton(Int::zero())), true)
            } else if let Some(TypeNode::Int(dom)) = env.arena.get(permission)
                && let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
                    (dom.interval().lo(), dom.interval().hi())
                && hi >= lo
            {
                let max_len = hi.sub(lo).add(&Int::one());
                let is_arr = *lo == Int::zero() && guarantee == permission;
                (Some(IntDomain::singleton(max_len)), is_arr)
            } else {
                (None, false)
            };
            Some(QuantShape {
                carrier: if is_seq_arr {
                    CollQuantCarrier::Array
                } else {
                    CollQuantCarrier::Map
                },
                key_ty: permission,
                val_ty: val,
                len_dom,
                unbounded: !finite,
            })
        }
        TypeNode::Set(elem) => Some(QuantShape {
            carrier: CollQuantCarrier::Set,
            key_ty: elem,
            val_ty: elem,
            len_dom: None,
            unbounded: false,
        }),
        TypeNode::Bytes => {
            let byte_ty = env.arena.int_interval(Interval::closed(
                Bound::Finite(Int::zero()),
                Bound::Finite(Int::from(MAX_BYTE_VAL)),
            ));
            Some(QuantShape {
                carrier: CollQuantCarrier::Bytes,
                key_ty: non_neg,
                val_ty: byte_ty,
                len_dom: None,
                unbounded: false,
            })
        }
        TypeNode::Range { elem, finite } => Some(QuantShape {
            carrier: CollQuantCarrier::Range,
            key_ty: non_neg,
            val_ty: elem,
            len_dom: None,
            unbounded: !finite,
        }),
        TypeNode::Utf8String => Some(QuantShape {
            carrier: CollQuantCarrier::Str,
            key_ty: non_neg,
            val_ty: env.arena.str_ty,
            len_dom: None,
            unbounded: false,
        }),
        _ => None,
    }
}

/// Checks zero-arg quantifier and emptiness fields (`.isEmpty`, `.nonEmpty`,
/// and 0-arg `.any`, `.all`, `.none` on Boolean collections).
pub(crate) fn try_check_coll_quant_field(
    env: &mut TypeEnv,
    interner: &Interner,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    let fname = interner.resolve(field)?;
    if !matches!(fname, "isEmpty" | "nonEmpty" | "any" | "all" | "none") {
        return None;
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let shape = classify_quant_carrier(env, raw_pure).or_else(|| {
        let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure)?;
        classify_quant_carrier(env, pure)
    })?;

    let cop = match fname {
        "isEmpty" => CollectionOp::CollIsEmpty {
            carrier: shape.carrier,
            negated: false,
        },
        "nonEmpty" => CollectionOp::CollIsEmpty {
            carrier: shape.carrier,
            negated: true,
        },
        "any" | "all" | "none" => {
            if shape.carrier == CollQuantCarrier::IntervalSet {
                return None;
            }
            let val_pure = without_atoms(&mut env.arena, shape.val_ty);
            if val_pure != env.arena.never
                && !is_subtype(&env.arena, val_pure, env.arena.bool_ty).unwrap_or(false)
            {
                push_bad_quant(
                    env,
                    interner,
                    span,
                    fname,
                    &[shape.val_ty],
                    "0-arg quantifier requires a Boolean collection (`V <: bool`)",
                );
            }
            let kind = quant_kind_from_name(fname)?;
            CollectionOp::CollQuant {
                kind,
                carrier: shape.carrier,
                arity: 0,
                unbounded: shape.unbounded,
            }
        }
        _ => return None,
    };
    env.coll_ops.insert(id, cop);
    env.resolved_builtin_spans.insert(span);
    Some(wrap_atoms(env, env.arena.bool_ty, atoms))
}

/// Checks quantifier, cardinality, membership, and set predicate methods.
pub(crate) fn try_check_coll_quant_method(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    method: SymId,
    args: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let mname = inputs.interner.resolve(method)?;
    let recv = args.first()?;
    let rest = &args[1..];
    match mname {
        "isEmpty" | "nonEmpty" if rest.is_empty() => {
            try_check_coll_quant_field(env, inputs.interner, call_id, method, recv.ty, span)
        }
        "any" | "all" | "none" if rest.is_empty() => {
            try_check_coll_quant_field(env, inputs.interner, call_id, method, recv.ty, span)
        }
        "any" | "all" | "none" => {
            check_pred_quant(env, inputs.interner, call_id, mname, recv.ty, rest, span)
        }
        "count" if rest.len() == 1 => {
            check_count_pred(env, inputs.interner, call_id, recv.ty, rest, span)
        }
        "contains" => check_seq_contains(env, inputs.interner, call_id, recv.ty, rest, span),
        "isSubsetOf" | "isDisjoint" => {
            check_set_rel(env, inputs.interner, call_id, mname, recv.ty, rest, span)
        }
        _ => None,
    }
}

/// Provides bidirectional callback parameter inference for `.any(p)`, `.all(p)`,
/// `.none(p)`, and 1-arg `.count(p)` supporting both 1-arg `v -> bool` and
/// 2-arg `(k, v) -> bool` lambdas.
pub(crate) fn expected_quant_method_param_types(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    method: SymId,
    recv_ty: Option<TypeId>,
    args: &[CallArg],
) -> Option<Vec<TypeId>> {
    let recv_ty = recv_ty?;
    let mname = inputs.interner.resolve(method)?;
    if !matches!(mname, "any" | "all" | "none" | "count") || args.len() != 1 {
        return None;
    }
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let shape = classify_quant_carrier(env, raw_pure).or_else(|| {
        let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure)?;
        classify_quant_carrier(env, pure)
    })?;
    if shape.carrier == CollQuantCarrier::IntervalSet {
        return None;
    }
    let arity = args[0]
        .value
        .and_then(|eid| lambda_arity(inputs.ast, eid))
        .unwrap_or(1);
    let bool_ty = env.arena.bool_ty;
    let fn_ty = if arity == 2 {
        env.arena.func([shape.key_ty, shape.val_ty], bool_ty)
    } else {
        env.arena.func([shape.val_ty], bool_ty)
    };
    Some(vec![fn_ty])
}

fn lambda_arity(ast: &zed_syntax::ast::AstArena, mut expr: ExprId) -> Option<usize> {
    loop {
        match ast.expr(expr)? {
            Expr::Lambda { params, .. } => return Some(params.len()),
            Expr::Annotated { expr: inner, .. } => expr = *inner,
            _ => return None,
        }
    }
}

fn check_pred_quant(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let shape = classify_quant_carrier(env, raw_pure).or_else(|| {
        let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure)?;
        classify_quant_carrier(env, pure)
    })?;
    if shape.carrier == CollQuantCarrier::IntervalSet {
        return None;
    }
    if !expect_arity(env, name, 1, rest.len(), span) {
        return Some(wrap_atoms(env, env.arena.bool_ty, atoms_r));
    }
    let (atoms_p, ret_atoms, arity) = check_pred_callback(env, interner, name, &shape, &rest[0]);
    let kind = quant_kind_from_name(name)?;
    env.coll_ops.insert(
        call_id,
        CollectionOp::CollQuant {
            kind,
            carrier: shape.carrier,
            arity,
            unbounded: shape.unbounded,
        },
    );
    env.resolved_builtin_spans.insert(span);
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_p, ret_atoms]);
    Some(wrap_atoms(env, env.arena.bool_ty, bub))
}

fn check_count_pred(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let raw_pure = without_atoms(&mut env.arena, recv_ty);
    let shape = classify_quant_carrier(env, raw_pure).or_else(|| {
        let pure = crate::remap::join_morphism_union(&mut env.arena, raw_pure)?;
        classify_quant_carrier(env, pure)
    })?;
    if shape.carrier == CollQuantCarrier::IntervalSet {
        return None;
    }
    require_finite(env, interner, "count", raw_pure, span);
    let (atoms_p, ret_atoms, arity) = check_pred_callback(env, interner, "count", &shape, &rest[0]);
    env.coll_ops.insert(
        call_id,
        CollectionOp::CollCountPred {
            carrier: shape.carrier,
            arity,
        },
    );
    env.resolved_builtin_spans.insert(span);
    let out_ty = match shape
        .len_dom
        .as_ref()
        .and_then(|d| match d.interval().hi() {
            Some(Bound::Finite(hi)) => Some(hi.clone()),
            _ => None,
        }) {
        Some(hi) => env.arena.int_interval(Interval::closed(
            Bound::Finite(Int::zero()),
            Bound::Finite(hi),
        )),
        None => env.arena.int_interval(Interval::at_least(Int::zero())),
    };
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &[atoms_r, atoms_p, ret_atoms]);
    Some(wrap_atoms(env, out_ty, bub))
}

fn check_pred_callback(
    env: &mut TypeEnv,
    interner: &Interner,
    name: &str,
    _shape: &QuantShape,
    arg: &ResolvedCallArg,
) -> (TypeId, TypeId, u8) {
    let (atoms_p_vec, pure_p) = split_arg(env, arg.ty);
    let atoms_p = merge_operand_atoms(&mut env.arena, env.errs_sym, &atoms_p_vec);
    match env.arena.get(pure_p).cloned() {
        Some(TypeNode::Fn { params, ret }) if params.len() == 1 || params.len() == 2 => {
            let ret_atoms = extract_atoms(&mut env.arena, ret);
            let ret_pure = without_atoms(&mut env.arena, ret);
            if ret_pure != env.arena.never
                && !is_subtype(&env.arena, ret_pure, env.arena.bool_ty).unwrap_or(false)
            {
                push_bad_quant(
                    env,
                    interner,
                    arg.span,
                    name,
                    &[ret],
                    "quantifier predicate must return `bool`",
                );
            }
            (atoms_p, ret_atoms, params.len() as u8)
        }
        Some(TypeNode::Any) => (atoms_p, env.arena.never, 1),
        _ => {
            push_bad_quant(
                env,
                interner,
                arg.span,
                name,
                &[arg.ty],
                "quantifier expects a 1-arg `v -> bool` or 2-arg `(k, v) -> bool` predicate",
            );
            (atoms_p, env.arena.never, 1)
        }
    }
}

fn check_seq_contains(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    let cop = match env.arena.get(pure_r)? {
        TypeNode::Array { .. } => CollectionOp::ArrayContains,
        TypeNode::Bytes => CollectionOp::BytesContains,
        _ => return None,
    };
    if !expect_arity(env, "contains", 1, rest.len(), span) {
        return Some(wrap_atoms(env, env.arena.bool_ty, atoms_r));
    }
    let (atoms_a, pure_a) = split_arg(env, rest[0].ty);
    if cop == CollectionOp::BytesContains
        && pure_a != env.arena.never
        && !is_subtype(&env.arena, pure_a, env.arena.int_ty).unwrap_or(false)
    {
        push_bad_quant(
            env,
            interner,
            rest[0].span,
            "contains",
            &[pure_a],
            "`Bytes.contains` expects an integer byte argument",
        );
    }
    env.coll_ops.insert(call_id, cop);
    env.resolved_builtin_spans.insert(span);
    let mut all_atoms = atoms_a;
    if atoms_r != env.arena.never {
        all_atoms.push(atoms_r);
    }
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &all_atoms);
    Some(wrap_atoms(env, env.arena.bool_ty, bub))
}

fn check_set_rel(
    env: &mut TypeEnv,
    interner: &Interner,
    call_id: ExprId,
    name: &str,
    recv_ty: TypeId,
    rest: &[ResolvedCallArg],
    span: Span,
) -> Option<TypeId> {
    let atoms_r = extract_atoms(&mut env.arena, recv_ty);
    let pure_r = without_atoms(&mut env.arena, recv_ty);
    if !matches!(env.arena.get(pure_r), Some(TypeNode::Set(_))) {
        return None;
    }
    if !expect_arity(env, name, 1, rest.len(), span) {
        return Some(wrap_atoms(env, env.arena.bool_ty, atoms_r));
    }
    let (atoms_b, pure_b) = split_arg(env, rest[0].ty);
    if pure_b != env.arena.never && !matches!(env.arena.get(pure_b), Some(TypeNode::Set(_))) {
        push_bad_quant(
            env,
            interner,
            rest[0].span,
            name,
            &[pure_r, pure_b],
            "set relation predicate expects another `Set` argument",
        );
    }
    let cop = if name == "isSubsetOf" {
        CollectionOp::SetIsSubsetOf
    } else {
        CollectionOp::SetIsDisjoint
    };
    env.coll_ops.insert(call_id, cop);
    env.resolved_builtin_spans.insert(span);
    let mut all_atoms = atoms_b;
    if atoms_r != env.arena.never {
        all_atoms.push(atoms_r);
    }
    let bub = merge_operand_atoms(&mut env.arena, env.errs_sym, &all_atoms);
    Some(wrap_atoms(env, env.arena.bool_ty, bub))
}

const fn quant_kind_from_name(name: &str) -> Option<CollQuantKind> {
    match name.as_bytes() {
        b"any" => Some(CollQuantKind::Any),
        b"all" => Some(CollQuantKind::All),
        b"none" => Some(CollQuantKind::None),
        _ => None,
    }
}

fn wrap_atoms(env: &mut TypeEnv, core: TypeId, atoms: TypeId) -> TypeId {
    if atoms == env.arena.never {
        core
    } else {
        env.arena.union([core, atoms])
    }
}

fn push_bad_quant(
    env: &mut TypeEnv,
    interner: &Interner,
    span: Span,
    op: &str,
    tys: &[TypeId],
    msg: &str,
) {
    let d = invalid_op_diag(&env.arena, interner, span, op, tys, msg);
    push_constrained_diag(env, interner, d);
}
