//! First-class bijective map (`K <-> V` with `.inv`) typing, duplicate
//! key/value rejection, and singleton-domain totality (`docs/TODO.md` §4).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::Interval;
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{TypeArena, TypeId, TypeNode};

use crate::CheckInputs;
use crate::coll_ops::CollectionOp;
use crate::env::TypeEnv;

/// Permanent diagnostic code for duplicate static literal keys in a `{ k <-> v }` display.
pub const E_DUP_BIMAP_KEY: &str = "E_DUP_BIMAP_KEY";

/// Permanent diagnostic code for duplicate static literal values in a `{ k <-> v }` display.
pub const E_DUP_BIMAP_VAL: &str = "E_DUP_BIMAP_VAL";

/// Canonical static literal key/value used for `O(n)` duplicate detection on `{ k <-> v }`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum BiMapLitVal {
    /// Exact integer literal.
    Int(Int),
    /// Unescaped UTF-8 string literal.
    Str(String),
    /// Boolean literal.
    Bool(bool),
    /// Bare atom literal `#tag`.
    Atom(SymId),
    /// Tuple of static literals.
    Tuple(Vec<Self>),
}

/// Extracts a canonical static literal from `expr` (peeling type annotations).
#[must_use]
pub fn static_bimap_lit(
    ast: &AstArena,
    interner: &Interner,
    mut expr: ExprId,
) -> Option<BiMapLitVal> {
    while let Some(Expr::Annotated { expr: inner, .. }) = ast.expr(expr) {
        expr = *inner;
    }
    if let Some(n) = crate::lit::eval_const_int(ast, interner, expr) {
        return Some(BiMapLitVal::Int(n));
    }
    match ast.expr(expr)? {
        Expr::String(sym) => {
            crate::lit::unescape_string_lit(interner.resolve(*sym)?).map(BiMapLitVal::Str)
        }
        Expr::Bool(b) => Some(BiMapLitVal::Bool(*b)),
        Expr::Atom(sym) => Some(BiMapLitVal::Atom(*sym)),
        Expr::Tuple(es) => {
            let mut out = Vec::with_capacity(es.len());
            for &sub in es {
                out.push(static_bimap_lit(ast, interner, sub)?);
            }
            Some(BiMapLitVal::Tuple(out))
        }
        _ => None,
    }
}

/// Checks `{ k1 <-> v1, ... }` entries in `O(n)` for static duplicate keys
/// (`E_DUP_BIMAP_KEY`) and static duplicate values (`E_DUP_BIMAP_VAL`).
///
/// Returns `true` iff any duplicate key or duplicate value was detected.
pub(crate) fn check_dup_bimap_entries(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    entries: &[(ExprId, ExprId)],
) -> bool {
    let mut seen_keys: FastHashSet<BiMapLitVal> = FastHashSet::default();
    let mut seen_vals: FastHashSet<BiMapLitVal> = FastHashSet::default();
    let mut has_dup = false;
    for &(k, v) in entries {
        if let Some(klit) = static_bimap_lit(inputs.ast, inputs.interner, k)
            && !seen_keys.insert(klit)
        {
            has_dup = true;
            let sp = inputs.ast.expr_span(k).unwrap_or_else(Span::synthetic);
            env.diags.push(DiagDoc::error(
                E_DUP_BIMAP_KEY,
                sp,
                "duplicate literal key in bijective map display (`K <-> V`)",
            ));
        }
        if let Some(vlit) = static_bimap_lit(inputs.ast, inputs.interner, v)
            && !seen_vals.insert(vlit)
        {
            has_dup = true;
            let sp = inputs.ast.expr_span(v).unwrap_or_else(Span::synthetic);
            env.diags.push(DiagDoc::error(
                E_DUP_BIMAP_VAL,
                sp,
                "duplicate literal value in bijective map display (`K <-> V`)",
            ));
        }
    }
    has_dup
}

/// Returns `true` iff `ty` denotes a single exact runtime value (singleton atom,
/// singleton int, singleton bool, unit, or tuple of exact singletons).
#[must_use]
pub fn is_exact_singleton_type(arena: &TypeArena, ty: TypeId) -> bool {
    match arena.get(ty) {
        Some(TypeNode::Unit | TypeNode::BoolLit(_) | TypeNode::Atom(_)) => true,
        Some(TypeNode::Int(dom)) => dom.interval().as_singleton().is_some(),
        Some(TypeNode::Tuple(items)) => items.iter().all(|&t| is_exact_singleton_type(arena, t)),
        _ => false,
    }
}

/// Finishes type synthesis for a `{ k1 <-> v1, ... }` bijective map display literal.
///
/// Validates both keys and values as valid map keys and marks `total = true` when
/// every key and every value is a statically known exact singleton with zero
/// static duplicates (proving both forward `m[k]` and inverse `m.inv[v]` total).
pub(crate) fn synthesize_bimap_literal(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    keys: &[TypeId],
    vals: &[TypeId],
    key_spans: &[Span],
    val_spans: &[Span],
) -> TypeId {
    for (&kt, &sp) in keys.iter().zip(key_spans) {
        crate::coll_ops::check_key_type(env, inputs.interner, kt, sp);
    }
    for (&vt, &sp) in vals.iter().zip(val_spans) {
        crate::coll_ops::check_key_type(env, inputs.interner, vt, sp);
    }
    env.coll_ops.insert(id, CollectionOp::MapMake);
    let key_ty = env.arena.union(keys.iter().copied());
    let val_ty = env.arena.union(vals.iter().copied());
    let has_dup = has_static_dup_in_ast(inputs, id);
    let all_singleton = !keys.is_empty()
        && keys.iter().all(|&k| is_exact_singleton_type(&env.arena, k))
        && vals.iter().all(|&v| is_exact_singleton_type(&env.arena, v));
    env.arena.bimap(key_ty, val_ty, all_singleton && !has_dup)
}

fn has_static_dup_in_ast(inputs: &CheckInputs<'_>, id: ExprId) -> bool {
    let Some(Expr::Display(zed_syntax::ast::DisplayExpr::BiMap(entries))) = inputs.ast.expr(id)
    else {
        return false;
    };
    let mut sk: FastHashSet<BiMapLitVal> = FastHashSet::default();
    let mut sv: FastHashSet<BiMapLitVal> = FastHashSet::default();
    for &(k, v) in entries {
        if let Some(kl) = static_bimap_lit(inputs.ast, inputs.interner, k)
            && !sk.insert(kl)
        {
            return true;
        }
        if let Some(vl) = static_bimap_lit(inputs.ast, inputs.interner, v)
            && !sv.insert(vl)
        {
            return true;
        }
    }
    false
}

/// Checks built-in fields on a [`TypeNode::BiMap`] receiver:
/// - `.inv` -> `BiMap { key: val, val: key, total }` (exact `O(1)` involution `m.inv.inv == m`)
/// - `.len` / `.count` -> `int[0..]`
/// - `.keys` -> `[K]`
/// - `.values` -> `[V]`
pub(crate) fn try_check_bimap_field(
    env: &mut TypeEnv,
    pure: TypeId,
    fname: &str,
) -> Option<(Option<CollectionOp>, TypeId)> {
    let TypeNode::BiMap { key, val, total } = *env.arena.get(pure)? else {
        return None;
    };
    let non_neg = env.arena.int_interval(Interval::at_least(Int::zero()));
    match fname {
        "inv" => Some((None, env.arena.bimap(val, key, total))),
        "len" | "count" => Some((Some(CollectionOp::MapLen), non_neg)),
        "keys" => Some((Some(CollectionOp::MapKeys), env.arena.array(key))),
        "values" => Some((Some(CollectionOp::MapValues), env.arena.array(val))),
        _ => None,
    }
}
