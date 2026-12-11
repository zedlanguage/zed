//! Typechecking, opaque `Origin` enforcement (`design/03-02 §2.2`),
//! runtime keypath query planning (`::keypath`, `::origin`, `::keypaths`,
//! `keypath_shard`), and `§6.3` level-name (`::names`) propagation (`R3-02a`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_hash::{Domain, FastHashMap, Hasher};
use zed_intern::{Interner, SymId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId};
use zed_types::{Carrier, TypeArena, TypeId, TypeNode, extract_atoms, is_subtype, without_atoms};

use crate::env::TypeEnv;
use crate::group::peel_morphism_levels;
use crate::infer::CheckInputs;
use crate::remap::{extract_collection_shape, wrap_atoms};
use crate::remap_expr::CheckedRemapExpr;

/// Diagnostic code for forbidden equality, ordering, pattern-match, or field
/// inspection on an opaque `Origin` provenance handle (`design/03-02 §2.2`).
pub const E_ORIGIN_OPAQUE: &str = "E_ORIGIN_OPAQUE";
/// Private brand field identifying the opaque `Origin` structural record type.
pub const ORIGIN_BRAND_FIELD: &str = "__zed_origin";
/// Private brand atom tag identifying the opaque `Origin` structural record type.
pub const ORIGIN_BRAND_ATOM: &str = "origin";

/// One static or dynamic coordinate step extracted from an expression chain
/// for runtime `::keypath` / `::origin` evaluation.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeypathStepAst {
    /// Dynamic collection index `receiver[idx]`.
    Index(ExprId),
    /// Static record/struct field `.name`.
    Field(String),
}

/// Checked lowering plan for a keypath, origin, or level-name query expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KeypathQuery {
    /// `target::keypath` -> canonical formatted `"[c1, c2, ...]"`.
    Show {
        /// Evaluated target expression.
        target: ExprId,
        /// Ordered coordinate steps from root to target.
        steps: Vec<KeypathStepAst>,
    },
    /// `target::origin` -> opaque runtime `Origin` tuple `(show_str, keypath_str)`.
    Origin {
        /// Evaluated target expression.
        target: ExprId,
        /// Deterministic 12-hex-char BLAKE3 static provenance anchor.
        anchor: String,
        /// Static origin kind (`"index"`, `"field"`, `"remap"`, `"binding"`, `"call"`, `"literal"`, `"expr"`).
        kind: String,
        /// Ordered coordinate steps from root to target.
        steps: Vec<KeypathStepAst>,
    },
    /// `origin.show` -> `O(1)` diagnostic string extraction.
    OriginShow(ExprId),
    /// `origin.keypath` -> `O(1)` formatted keypath extraction.
    OriginKeypath(ExprId),
    /// `coll::keypaths` -> sorted array of canonical entry keypath strings.
    Entries(ExprId),
    /// `x::names` -> compile-time tuple of propagated level and leaf names (`§6.3`).
    LevelNames(Vec<String>),
}

/// Side-table holding `R3-02a` keypath provenance queries, checked surface
/// `Expr::Remap` plans, opaque `Origin` type handle, and `§6.3` level names.
#[derive(Clone, Debug)]
pub struct RemapWireTable {
    /// Pre-interned opaque `Origin` branded record type.
    pub origin_ty: TypeId,
    /// Pre-interned brand field symbol [`ORIGIN_BRAND_FIELD`].
    pub(crate) origin_field: SymId,
    /// Checked keypath/origin/names query plans keyed by expression handle.
    pub keypath_queries: FastHashMap<ExprId, KeypathQuery>,
    /// Checked calculus-register `Expr::Remap` plans keyed by expression handle.
    pub remap_exprs: FastHashMap<ExprId, CheckedRemapExpr>,
    /// Propagated canonical level names keyed by expression handle (`§6.3`).
    pub expr_level_names: FastHashMap<ExprId, Vec<String>>,
    /// Propagated canonical level names keyed by bound variable `DefId` (`§6.3`).
    pub def_level_names: FastHashMap<DefId, Vec<String>>,
}

impl RemapWireTable {
    /// Initializes an empty wire table with the pre-interned opaque `Origin` type.
    #[must_use]
    pub fn new(arena: &mut TypeArena, interner: &mut Interner) -> Self {
        Self {
            origin_ty: make_origin_type(arena, interner),
            origin_field: interner.intern(ORIGIN_BRAND_FIELD),
            keypath_queries: FastHashMap::default(),
            remap_exprs: FastHashMap::default(),
            expr_level_names: FastHashMap::default(),
            def_level_names: FastHashMap::default(),
        }
    }
}

/// Constructs the canonical branded opaque `Origin` [`TypeId`] in `arena`.
#[must_use]
pub fn make_origin_type(arena: &mut TypeArena, interner: &mut Interner) -> TypeId {
    let field = interner.intern(ORIGIN_BRAND_FIELD);
    let tag_ty = arena.atom(interner.intern(ORIGIN_BRAND_ATOM));
    arena.record([(field, tag_ty)])
}

/// Returns `true` iff `ty` (ignoring failure atoms) contains the opaque
/// `Origin` handle type in `O(1)` / `O(log |fields|)` without allocating.
#[must_use]
pub fn is_origin_ty(env: &mut TypeEnv, ty: TypeId) -> bool {
    let (origin, brand) = (env.remaps.wire.origin_ty, env.remaps.wire.origin_field);
    if ty == origin {
        return true;
    }
    if !env.arena.carriers(ty).contains(Carrier::Struct) {
        return false;
    }
    let mut stack = vec![ty];
    while let Some(cur) = stack.pop() {
        if cur == origin {
            return true;
        }
        if !env.arena.carriers(cur).contains(Carrier::Struct) {
            continue;
        }
        match env.arena.get(cur) {
            Some(TypeNode::Union(arms)) => stack.extend(arms.iter().copied()),
            Some(TypeNode::Record(rec))
                if rec.fields.binary_search_by_key(&brand, |f| f.name).is_ok()
                    && is_subtype(&env.arena, cur, origin).unwrap_or(false) =>
            {
                return true;
            }
            Some(TypeNode::Record(_) | TypeNode::Any) => {}
            _ if is_subtype(&env.arena, cur, origin).unwrap_or(false) => return true,
            _ => {}
        }
    }
    false
}

/// Emits [`E_ORIGIN_OPAQUE`] if a comparison binary operator compares an opaque
/// `Origin` handle (`design/03-02 §2.2`). Returns `true` if rejected.
pub(crate) fn check_origin_binop(
    env: &mut TypeEnv,
    interner: &Interner,
    input: crate::ops::BinOpInput,
) -> bool {
    matches!(
        input.op,
        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
    ) && check_origin_not_compared(
        env,
        interner,
        input.op,
        input.lhs_ty,
        input.rhs_ty,
        input.span,
    )
}

/// Emits [`E_ORIGIN_OPAQUE`] if either operand of `==`/`!=`/`<`/`<=`/`>`/`>=`
/// is an opaque `Origin` handle (`design/03-02 §2.2`). Returns `true` if rejected.
pub(crate) fn check_origin_not_compared(
    env: &mut TypeEnv,
    interner: &Interner,
    op: BinOp,
    lhs_ty: TypeId,
    rhs_ty: TypeId,
    span: Span,
) -> bool {
    if !is_origin_ty(env, lhs_ty) && !is_origin_ty(env, rhs_ty) {
        return false;
    }
    let sym = op.as_str();
    let msg = format!(
        "opaque `Origin` handles do not support `{sym}`; use `.show` or `.keypath` for diagnostics (`design/03-02 §2.2`)"
    );
    crate::diag_constraints::push_constrained_diag(
        env,
        interner,
        DiagDoc::error(E_ORIGIN_OPAQUE, span, msg),
    );
    true
}

/// Emits [`E_ORIGIN_OPAQUE`] if a `match` scrutinee has opaque `Origin` type.
pub(crate) fn check_origin_not_matched(
    env: &mut TypeEnv,
    interner: &Interner,
    scrutinee_ty: TypeId,
    span: Span,
) -> bool {
    if !is_origin_ty(env, scrutinee_ty) {
        return false;
    }
    let diag = DiagDoc::error(
        E_ORIGIN_OPAQUE,
        span,
        "opaque `Origin` handles cannot be pattern-matched; use `.show` or `.keypath` for diagnostics (`design/03-02 §2.2`)",
    );
    crate::diag_constraints::push_constrained_diag(env, interner, diag);
    true
}

/// Intercepts field projection on an opaque `Origin` receiver, allowing only
/// `.show -> Utf8String` and `.keypath -> Utf8String` while forbidding internal
/// brand access (`design/03-02 §2.2`).
pub(crate) fn try_check_origin_field(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    recv_ty: TypeId,
    span: Span,
) -> Option<TypeId> {
    if !is_origin_ty(env, recv_ty) {
        return None;
    }
    let atoms = extract_atoms(&mut env.arena, recv_ty);
    let recv_expr = match inputs.ast.expr(id) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => *receiver,
        _ => return None,
    };
    let fname = inputs.interner.resolve(field).unwrap_or("");
    let q = match fname {
        "show" => Some(KeypathQuery::OriginShow(recv_expr)),
        "keypath" => Some(KeypathQuery::OriginKeypath(recv_expr)),
        _ => None,
    };
    if let Some(query) = q {
        env.remaps.wire.keypath_queries.insert(id, query);
    } else {
        let msg = format!(
            "opaque `Origin` exposes only `.show` and `.keypath`, not `.{fname}` (`design/03-02 §2.2`)"
        );
        crate::diag_constraints::push_constrained_diag(
            env,
            inputs.interner,
            DiagDoc::error(E_ORIGIN_OPAQUE, span, msg),
        );
    }
    Some(wrap_atoms(env, env.arena.str_ty, atoms))
}

/// Typechecks `v::keypath`, `v::origin`, `m::keypaths`, and `x::names` facet
/// reads, recording their exact elaboration plans on [`RemapWireTable`].
pub(crate) fn try_check_keypath_read_facet(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    base_ty: TypeId,
    facet: Option<SymId>,
) -> Option<TypeId> {
    let fname = facet.and_then(|s| inputs.interner.resolve(s))?;
    let receiver = match inputs.ast.expr(id) {
        Some(Expr::ReadFacet { receiver, .. }) => *receiver,
        _ => return None,
    };
    match fname {
        "keypath" => {
            let steps = extract_ast_keypath_steps(inputs.ast, inputs.interner, receiver);
            env.remaps.wire.keypath_queries.insert(
                id,
                KeypathQuery::Show {
                    target: receiver,
                    steps,
                },
            );
            Some(env.arena.str_ty)
        }
        "origin" => {
            let steps = extract_ast_keypath_steps(inputs.ast, inputs.interner, receiver);
            let kind = classify_origin_kind(env, inputs.ast, receiver);
            let anchor = compute_static_origin_anchor(inputs.ast, inputs.interner, receiver, kind);
            env.remaps.wire.keypath_queries.insert(
                id,
                KeypathQuery::Origin {
                    target: receiver,
                    anchor,
                    kind: kind.to_string(),
                    steps,
                },
            );
            Some(env.remaps.wire.origin_ty)
        }
        "keypaths" => Some(check_keypaths_facet(env, inputs, id, receiver, base_ty)),
        "names" => {
            let names = resolve_expr_level_names(env, inputs, receiver, base_ty);
            let tup_ty = if names.is_empty() {
                env.arena.unit
            } else {
                env.arena.tuple(vec![env.arena.str_ty; names.len()])
            };
            env.remaps
                .wire
                .keypath_queries
                .insert(id, KeypathQuery::LevelNames(names));
            Some(tup_ty)
        }
        _ => None,
    }
}

fn check_keypaths_facet(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    receiver: ExprId,
    base_ty: TypeId,
) -> TypeId {
    let atoms = extract_atoms(&mut env.arena, base_ty);
    let pure = without_atoms(&mut env.arena, base_ty);
    let is_open_range = matches!(
        env.arena.get(pure),
        Some(TypeNode::Range { finite: false, .. })
    );
    if pure != env.arena.never
        && pure != env.arena.any
        && extract_collection_shape(&mut env.arena, pure).is_none()
    {
        let span = inputs.ast.expr_span(id).unwrap_or_else(Span::synthetic);
        let diag = DiagDoc::error(
            crate::diag::E_TYPE_MISMATCH,
            span,
            "`::keypaths` requires a finite collection (`Map`, `Set`, `Array`, `Vec`, or `Range`)",
        );
        crate::diag_constraints::push_constrained_diag(env, inputs.interner, diag);
    }
    env.remaps
        .wire
        .keypath_queries
        .insert(id, KeypathQuery::Entries(receiver));
    let arr_str = env.arena.array(env.arena.str_ty);
    let mut out = wrap_atoms(env, arr_str, atoms);
    if is_open_range && let Some(sym) = inputs.interner.get("invalid") {
        let lim = env.arena.atom(sym);
        out = env.arena.union([out, lim]);
    }
    out
}

/// Propagates `§6.3` level names into `def_id` across single-target bindings
/// (top-level `Decl::Bind`, Legacy `local x = ...`, and DotAssign `x = ...`).
pub(crate) fn propagate_def_level_names(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    value_expr: ExprId,
) {
    if let Some(names) = lookup_known_level_names(env, inputs, value_expr) {
        env.remaps.wire.def_level_names.insert(def_id, names);
    }
}

fn lookup_known_level_names(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    root: ExprId,
) -> Option<Vec<String>> {
    let mut cur = root;
    for _ in 0..64 {
        if let Some(names) = env.remaps.wire.expr_level_names.get(&cur) {
            return Some(names.clone());
        }
        match inputs.ast.expr(cur)? {
            Expr::Name(sym) => {
                let def_id = match inputs.resolved.expr_resolution(cur) {
                    Some(zed_resolve::Resolution::Single(d)) => Some(*d),
                    _ => env.lookup_scope_sym(*sym),
                };
                return def_id.and_then(|d| env.remaps.wire.def_level_names.get(&d).cloned());
            }
            Expr::Annotated { expr: inner, .. }
            | Expr::Else { expr: inner, .. }
            | Expr::WithFacet { base: inner, .. }
            | Expr::Without { base: inner, .. }
            | Expr::Block {
                tail: Some(inner), ..
            } => cur = *inner,
            _ => return None,
        }
    }
    None
}

fn resolve_expr_level_names(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    expr: ExprId,
    base_ty: TypeId,
) -> Vec<String> {
    if let Some(names) = lookup_known_level_names(env, inputs, expr) {
        return names;
    }
    let pure = without_atoms(&mut env.arena, base_ty);
    let (levels, _) = peel_morphism_levels(&mut env.arena, pure, 8);
    if levels.is_empty() {
        return Vec::new();
    }
    vec!["_".to_string(); levels.len() + 1]
}

fn extract_ast_keypath_steps(
    ast: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> Vec<KeypathStepAst> {
    let mut rev_steps = Vec::new();
    let mut cur = root;
    while let Some(expr) = ast.expr(cur) {
        match expr {
            Expr::Index { receiver, index } => {
                rev_steps.push(KeypathStepAst::Index(*index));
                cur = *receiver;
            }
            Expr::Field { receiver, field } | Expr::SafeField { receiver, field } => {
                rev_steps.push(KeypathStepAst::Field(
                    interner.resolve_or_empty(*field).to_string(),
                ));
                cur = *receiver;
            }
            Expr::Annotated { expr: inner, .. } => cur = *inner,
            _ => break,
        }
    }
    rev_steps.reverse();
    rev_steps
}

fn classify_origin_kind(env: &TypeEnv, ast: &AstArena, expr: ExprId) -> &'static str {
    if env.remaps.plans.contains_key(&expr) || env.remaps.wire.remap_exprs.contains_key(&expr) {
        return "remap";
    }
    match ast.expr(expr) {
        Some(Expr::Index { .. }) => "index",
        Some(Expr::Field { .. } | Expr::SafeField { .. }) => "field",
        Some(Expr::Remap(_)) => "remap",
        Some(Expr::Name(_)) => "binding",
        Some(Expr::Call { .. } | Expr::MethodCall { .. } | Expr::InfixCall { .. }) => "call",
        Some(
            Expr::Int(_)
            | Expr::Rat(_)
            | Expr::Float(_)
            | Expr::String(_)
            | Expr::Bool(_)
            | Expr::Atom(_)
            | Expr::Tuple(_)
            | Expr::Array(_)
            | Expr::Record(_)
            | Expr::Display(_),
        ) => "literal",
        _ => "expr",
    }
}

fn compute_static_origin_anchor(
    ast: &AstArena,
    interner: &Interner,
    expr: ExprId,
    kind: &str,
) -> String {
    let mut h = Hasher::new(Domain::Value);
    h.write_tag(0xA7);
    h.write_str(kind);
    let mut cur = expr;
    for _ in 0..32 {
        match ast.expr(cur) {
            Some(Expr::Name(sym)) => {
                h.write_tag(1);
                h.write_str(interner.resolve_or_empty(*sym));
                break;
            }
            Some(Expr::Index { receiver, .. }) => {
                h.write_tag(2);
                cur = *receiver;
            }
            Some(Expr::Field { receiver, field } | Expr::SafeField { receiver, field }) => {
                h.write_tag(3);
                h.write_str(interner.resolve_or_empty(*field));
                cur = *receiver;
            }
            Some(Expr::Remap(_)) => {
                h.write_tag(4);
                break;
            }
            Some(_) => {
                h.write_tag(5);
                h.write_u64(u64::from(cur.0));
                break;
            }
            None => break,
        }
    }
    format!("kp:{}", &h.finish().to_hex()[..12])
}
