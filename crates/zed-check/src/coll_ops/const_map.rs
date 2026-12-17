//! Compile-time exact `key -> val_ty` constant-map tracking and lookup
//! narrowing for singleton-key map literals (`{ #bic -> 0, "GET" -> 1 }`).

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_syntax::ast::{AstArena, Expr, ExprId};
use zed_types::{LookupOutcome, TypeArena, TypeId, TypeNode};

use crate::env::TypeEnv;
use crate::narrow::resolve_single_var;

/// Exact compile-time key used for per-key constant-map value tracking.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ConstMapKey {
    Unit,
    Bool(bool),
    Int(Int),
    FloatBits(u64),
    Atom(SymId),
    AtomPayload(SymId, Box<ConstMapKey>),
    Str(String),
    Tuple(Vec<ConstMapKey>),
    Record(Vec<(SymId, ConstMapKey)>),
}

/// Compile-time exact `key -> val_ty` table for a statically known map.
#[derive(Clone, Debug)]
pub(crate) struct ConstMapInfo {
    /// Known exact `key -> val_ty` mappings.
    pub(crate) entries: FastHashMap<ConstMapKey, TypeId>,
    /// True when `entries` is the complete domain (no unknown dynamic keys).
    pub(crate) exact_domain: bool,
}

/// Per-expression and per-definition compile-time constant-map table stored on [`TypeEnv`].
#[derive(Default)]
pub(crate) struct ConstMapTable {
    pub(crate) exprs: FastHashMap<ExprId, ConstMapInfo>,
    defs: FastHashMap<DefId, ConstMapInfo>,
}

impl ConstMapTable {
    /// Records an empty exact constant map (`{}` or `Map()`) for `expr`.
    pub(crate) fn record_empty(&mut self, expr: ExprId) {
        self.exprs.insert(
            expr,
            ConstMapInfo {
                entries: FastHashMap::default(),
                exact_domain: true,
            },
        );
    }

    /// Propagates a constant-map table from `val_expr` to binding `def_id`.
    pub(crate) fn bind_def_from_expr(
        &mut self,
        def_id: DefId,
        val_expr: ExprId,
        ast: &AstArena,
        resolved: &ResolvedUnit,
    ) {
        if let Some(info) = self.lookup_expr(val_expr, ast, resolved).cloned() {
            self.defs.insert(def_id, info);
        }
    }

    /// Looks up the constant-map info for `expr`, following `Expr::Annotated`
    /// and `Expr::Name` bindings.
    pub(crate) fn lookup_expr(
        &self,
        mut expr: ExprId,
        ast: &AstArena,
        resolved: &ResolvedUnit,
    ) -> Option<&ConstMapInfo> {
        while let Some(Expr::Annotated { expr: inner, .. }) = ast.expr(expr) {
            expr = *inner;
        }
        if let Some(info) = self.exprs.get(&expr) {
            return Some(info);
        }
        if matches!(ast.expr(expr), Some(Expr::Name(_)))
            && let Some(Resolution::Single(def_id)) = resolved.expr_resolution(expr)
        {
            return self.defs.get(def_id);
        }
        None
    }
}

/// Extracts an exact [`ConstMapKey`] from an optional key expression and its type.
pub(crate) fn extract_const_map_key(
    arena: &TypeArena,
    ast: &AstArena,
    interner: &Interner,
    expr_id: Option<ExprId>,
    ty: TypeId,
) -> Option<ConstMapKey> {
    let unwrapped = expr_id.map(|mut e| {
        while let Some(Expr::Annotated { expr: inner, .. }) = ast.expr(e) {
            e = *inner;
        }
        e
    });
    match arena.get(ty) {
        Some(TypeNode::Unit) => Some(ConstMapKey::Unit),
        Some(TypeNode::BoolLit(b)) => Some(ConstMapKey::Bool(*b)),
        Some(TypeNode::Atom(sym)) => Some(ConstMapKey::Atom(*sym)),
        Some(TypeNode::Int(dom)) => extract_int_key(dom),
        Some(TypeNode::Float(dom)) => {
            if dom.may_nan() {
                return None;
            }
            match dom.key_range() {
                Some((lo, hi)) if lo == hi => Some(ConstMapKey::FloatBits(lo)),
                _ => None,
            }
        }
        Some(TypeNode::AtomPayload { tag, payload }) => {
            let sub = extract_const_map_key(arena, ast, interner, None, *payload)?;
            Some(ConstMapKey::AtomPayload(*tag, Box::new(sub)))
        }
        Some(TypeNode::Utf8String) => match ast.expr(unwrapped?) {
            Some(Expr::String(sym)) => {
                crate::lit::unescape_string_lit(interner.resolve(*sym)?).map(ConstMapKey::Str)
            }
            _ => None,
        },
        Some(TypeNode::Tuple(elem_tys)) => {
            let ast_elems = unwrapped.and_then(|eid| match ast.expr(eid) {
                Some(Expr::Tuple(es)) if es.len() == elem_tys.len() => Some(es.as_slice()),
                _ => None,
            });
            let mut out = Vec::with_capacity(elem_tys.len());
            for (i, &et) in elem_tys.iter().enumerate() {
                let sub_expr = ast_elems.and_then(|es| es.get(i).copied());
                out.push(extract_const_map_key(arena, ast, interner, sub_expr, et)?);
            }
            Some(ConstMapKey::Tuple(out))
        }
        Some(TypeNode::Record(rec)) if !rec.open => {
            let mut fields = Vec::with_capacity(rec.fields.len());
            for f in &rec.fields {
                let val_k = extract_const_map_key(arena, ast, interner, None, f.ty)?;
                fields.push((f.name, val_k));
            }
            fields.sort_by_key(|(name, _)| *name);
            Some(ConstMapKey::Record(fields))
        }
        _ => None,
    }
}

fn extract_int_key(dom: &zed_domains::IntDomain) -> Option<ConstMapKey> {
    if let Some(n) = dom.interval().as_singleton() {
        Some(ConstMapKey::Int(n.clone()))
    } else if let Some(set) = dom.finite_set()
        && set.len() == 1
    {
        set.iter().next().cloned().map(ConstMapKey::Int)
    } else {
        None
    }
}

/// Attempts an exact per-key (or finite exact-union) lookup in a statically
/// tracked constant map for `m[k]` or `m.get(k)`, narrowing the result to the
/// exact value type (e.g. `0` rather than `0 | 1 | 2`, or `0 | 1` for a subset
/// union key `#bic | #orn`).
pub(crate) fn try_lookup_const_map(
    env: &mut TypeEnv,
    inputs: &crate::infer::CheckInputs<'_>,
    recv_expr: ExprId,
    key_expr: Option<ExprId>,
    key_ty: TypeId,
) -> Option<LookupOutcome> {
    let (ast, resolved) = (inputs.ast, inputs.resolved);
    if let Some(def_id) = resolve_single_var(ast, resolved, recv_expr)
        && env.narrowed.contains_key(def_id)
    {
        return None;
    }
    let info = env.const_maps.lookup_expr(recv_expr, ast, resolved)?;
    if let Some(ck) = extract_const_map_key(&env.arena, ast, inputs.interner, key_expr, key_ty) {
        if let Some(&val_ty) = info.entries.get(&ck) {
            return Some(LookupOutcome::Total(val_ty));
        }
        return info.exact_domain.then_some(LookupOutcome::AlwaysMiss);
    }
    if let Some(TypeNode::Union(members)) = env.arena.get(key_ty)
        && !members.is_empty()
    {
        let mut matched = Vec::with_capacity(members.len());
        let mut any_miss = false;
        for &m in members {
            let ck = extract_const_map_key(&env.arena, ast, inputs.interner, None, m)?;
            if let Some(&val_ty) = info.entries.get(&ck) {
                matched.push(val_ty);
            } else {
                any_miss = true;
            }
        }
        if !any_miss {
            return Some(LookupOutcome::Total(env.arena.union(matched)));
        }
        if matched.is_empty() && info.exact_domain {
            return Some(LookupOutcome::AlwaysMiss);
        }
    }
    None
}
