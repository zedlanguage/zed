//! Unified post-check Member Resolution Table (`MemberResTable`) persisted on
//! [`crate::TypedUnit`] (`R9-02c/scope-graph-resolver`).
//!
//! Maps every checked `Expr::Field`, `Expr::SafeField`, `Expr::MethodCall`, and
//! `Expr::MutMethodCall` expression handle to its resolved struct field
//! (`(struct_def, field_def, field_name, field_span, field_ty)`), anonymous
//! record field, or uniquely selected method/UFCS callable (`DefId`), plus
//! nominal receiver struct origins for `with`-updates and constructors.

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, DefKind, Resolution};
use zed_span::Span;
use zed_syntax::ast::{
    AstArena, BindTarget, Decl, DeclId, Expr, ExprId, Pat, PatId, Stmt, StmtId, StructField,
    TypeId as AstTyId,
};
use zed_types::TypeId;

use crate::env::{FnSig, TypeEnv};
use crate::infer::CheckInputs;

/// Resolved target of a field projection or method/UFCS call expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum MemberResolution {
    /// Struct field projection (`p.x`, `this.x`, `p?.x`) resolved to a declared `struct` field.
    StructField {
        /// Owning `struct` declaration handle.
        struct_def: DefId,
        /// Resolver-allocated `DefKind::Field` handle for this field, if present.
        field_def: Option<DefId>,
        /// Interned field identifier.
        field_name: SymId,
        /// Source span of the field declaration inside `struct`.
        field_span: Span,
        /// Checked semantic type of the projected field.
        field_ty: TypeId,
    },
    /// Structural record field projection (`r.x`) without a named `struct` owner.
    RecordField {
        /// Interned field identifier.
        field_name: SymId,
        /// Checked semantic type of the projected field.
        field_ty: TypeId,
    },
    /// Uniquely resolved method or UFCS callable (`p.len()`, `p.norm`, `p.scale(2)`).
    Method {
        /// Selected method or UFCS function `DefId`.
        method_def: DefId,
        /// Interned method/function identifier.
        method_name: SymId,
        /// Source span of the target declaration.
        method_span: Span,
        /// Checked return type at this call site.
        ret_ty: TypeId,
    },
}

/// Compact post-check member resolution table persisted on [`crate::TypedUnit`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct MemberResTable {
    entries: DenseMap<u32, MemberResolution>,
    expr_struct_origins: DenseMap<u32, DefId>,
}

impl MemberResTable {
    /// Creates an empty member resolution table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Inserts or replaces the resolved member target for `expr` in `O(1)`.
    pub fn insert(&mut self, expr: ExprId, res: MemberResolution) {
        let _ = self.entries.insert(expr.0, res);
    }

    /// Records the nominal owning `struct` [`DefId`] for `expr` in `O(1)`.
    pub fn insert_struct_origin(&mut self, expr: ExprId, struct_def: DefId) {
        let _ = self.expr_struct_origins.insert(expr.0, struct_def);
    }

    /// `O(1)` zero-allocation lookup of the resolved member target for `expr`.
    #[inline]
    #[must_use]
    pub fn get(&self, expr: ExprId) -> Option<&MemberResolution> {
        self.entries.get(expr.0)
    }

    /// `O(1)` zero-allocation lookup of the nominal `struct` owner of `expr`, if known.
    #[inline]
    #[must_use]
    pub fn expr_struct_owner(&self, expr: ExprId) -> Option<DefId> {
        self.expr_struct_origins.get(expr.0).copied()
    }

    /// Number of recorded member resolutions.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    /// Returns `true` when no member resolutions have been recorded.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Iterates over all `(ExprId, &MemberResolution)` entries in ascending [`ExprId`] order.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = (ExprId, &MemberResolution)> {
        self.entries.iter().map(|(raw, res)| (ExprId(raw), res))
    }
}

/// Checking-time state tracking nominal struct origins alongside [`MemberResTable`].
#[derive(Clone, Debug, Default)]
pub(crate) struct MemberOriginState {
    pub(crate) table: MemberResTable,
    seeded: bool,
    struct_by_record_ty: FastHashMap<TypeId, Vec<DefId>>,
    struct_field_defs: FastHashMap<(DefId, SymId), DefId>,
    def_struct_origin: DenseMap<DefId, DefId>,
    fn_ret_struct_origin: FastHashMap<DefId, DefId>,
    field_struct_origin: FastHashMap<(DefId, SymId), DefId>,
    method_recv_struct: FastHashMap<DefId, DefId>,
    bind_rhs_expr: FastHashMap<DefId, ExprId>,
}

/// Seeds nominal struct-origin indices once after struct lowering and signature collection.
pub(crate) fn seed_struct_origins(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    _top_decls: &[DeclId],
) {
    ensure_seeded(env, inputs);
}

fn ensure_seeded(env: &mut TypeEnv, inputs: &CheckInputs<'_>) {
    if env.member_origins.seeded {
        return;
    }
    env.member_origins.seeded = true;
    for (&sdef, info) in &env.struct_defs {
        env.member_origins
            .struct_by_record_ty
            .entry(info.record_ty)
            .or_default()
            .push(sdef);
    }
    for (def_id, info) in inputs.resolved.defs.iter_enumerated() {
        match info.kind {
            DefKind::Field { owner } => {
                env.member_origins
                    .struct_field_defs
                    .insert((owner, info.name), def_id);
            }
            DefKind::Method { receiver } => {
                if let Some(&sdef) = env.struct_by_name.get(&receiver) {
                    env.member_origins.method_recv_struct.insert(def_id, sdef);
                }
            }
            _ => {}
        }
    }
    for raw in 0..inputs.ast.decl_count() {
        let did = DeclId(u32::try_from(raw).unwrap_or(u32::MAX));
        seed_decl_origins(env, inputs, did);
    }
    for raw in 0..inputs.ast.stmt_count() {
        let sid = StmtId(u32::try_from(raw).unwrap_or(u32::MAX));
        seed_stmt_origins(env, inputs, sid);
    }
}

fn resolve_ast_ty_struct(env: &TypeEnv, inputs: &CheckInputs<'_>, ty: AstTyId) -> Option<DefId> {
    if let Some(Resolution::Single(def_id)) = inputs.resolved.type_resolution(ty)
        && env.struct_defs.contains_key(def_id)
    {
        return Some(*def_id);
    }
    None
}

fn seed_decl_origins(env: &mut TypeEnv, inputs: &CheckInputs<'_>, decl_id: DeclId) {
    let Some(decl) = inputs.ast.decl(decl_id) else {
        return;
    };
    match decl {
        Decl::Function { params, ret_ty, .. } | Decl::Method { params, ret_ty, .. } => {
            if let Some(fn_def) = inputs.resolved.decl_def(decl_id)
                && let Some(rt) = ret_ty
                && let Some(sdef) = resolve_ast_ty_struct(env, inputs, *rt)
            {
                env.member_origins.fn_ret_struct_origin.insert(fn_def, sdef);
            }
            for p in params {
                if let Some(pty) = p.ty
                    && let Some(sdef) = resolve_ast_ty_struct(env, inputs, pty)
                    && let Some(pdef) = env.binder_def(p.name, p.span)
                {
                    let _ = env.member_origins.def_struct_origin.insert(pdef, sdef);
                }
            }
        }
        Decl::Struct { fields, .. } => {
            if let Some(owner) = inputs.resolved.decl_def(decl_id) {
                for f in fields {
                    if let StructField::Typed { name, ty, .. } = f
                        && let Some(sdef) = resolve_ast_ty_struct(env, inputs, *ty)
                    {
                        env.member_origins
                            .field_struct_origin
                            .insert((owner, *name), sdef);
                    }
                }
            }
        }
        Decl::Bind {
            targets, ty, value, ..
        } => {
            if let [BindTarget::Name(sym)] = targets.as_slice() {
                let def_opt = inputs.resolved.decl_def(decl_id).or_else(|| {
                    let span = inputs.ast.decl_span(decl_id)?;
                    env.binder_def(*sym, span)
                });
                if let Some(def_id) = def_opt {
                    env.member_origins.bind_rhs_expr.insert(def_id, *value);
                    if let Some(tid) = ty
                        && let Some(sdef) = resolve_ast_ty_struct(env, inputs, *tid)
                    {
                        let _ = env.member_origins.def_struct_origin.insert(def_id, sdef);
                    }
                }
            }
        }
        _ => {}
    }
}

fn seed_stmt_origins(env: &mut TypeEnv, inputs: &CheckInputs<'_>, stmt_id: StmtId) {
    if let Some(Stmt::Bind {
        targets, ty, value, ..
    }) = inputs.ast.stmt(stmt_id)
        && let Some(span) = inputs.ast.stmt_span(stmt_id)
        && let [BindTarget::Name(sym)] = targets.as_slice()
        && let Some(def_id) = env.binder_def(*sym, span)
    {
        env.member_origins.bind_rhs_expr.insert(def_id, *value);
        if let Some(tid) = ty
            && let Some(sdef) = resolve_ast_ty_struct(env, inputs, *tid)
        {
            let _ = env.member_origins.def_struct_origin.insert(def_id, sdef);
        }
    }
}

/// Records the nominal struct origin produced by a `StructName(...)` constructor call.
pub(crate) fn record_ctor_origin(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    call_id: ExprId,
    struct_def: DefId,
) {
    ensure_seeded(env, inputs);
    env.member_origins
        .table
        .insert_struct_origin(call_id, struct_def);
}

/// Propagates a scrutinee's nominal struct origin onto a simple variable match pattern.
pub(crate) fn record_match_pat_origin(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    pat: PatId,
    scrutinee: ExprId,
) {
    ensure_seeded(env, inputs);
    let Some(Pat::Name(sym)) = inputs.ast.pat(pat) else {
        return;
    };
    let def_id = match inputs.resolved.pat_resolution(pat) {
        Some(Resolution::Single(id)) => *id,
        _ => {
            let Some(span) = inputs.ast.pat_span(pat) else {
                return;
            };
            let Some(id) = env.binder_def(*sym, span) else {
                return;
            };
            id
        }
    };
    if let Some(sdef) = resolve_expr_struct_origin(env, inputs, scrutinee, None) {
        let _ = env.member_origins.def_struct_origin.insert(def_id, sdef);
    }
}

/// Propagates nominal struct origin through `base with { ... }` updates.
pub(crate) fn record_with_origin(env: &mut TypeEnv, inputs: &CheckInputs<'_>, id: ExprId) {
    ensure_seeded(env, inputs);
    if let Some(Expr::With { base, .. }) = inputs.ast.expr(id)
        && let Some(sdef) = resolve_expr_struct_origin(env, inputs, *base, None)
    {
        env.member_origins.table.insert_struct_origin(id, sdef);
    }
}

/// Records a checked field projection (`Expr::Field` / `Expr::SafeField`) in [`MemberResTable`].
pub(crate) fn record_field_projection(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    id: ExprId,
    field: SymId,
    pure_recv_ty: TypeId,
    field_ty: TypeId,
) {
    ensure_seeded(env, inputs);
    let receiver = match inputs.ast.expr(id) {
        Some(Expr::Field { receiver, .. } | Expr::SafeField { receiver, .. }) => *receiver,
        _ => return,
    };
    let sdef_opt = resolve_expr_struct_origin(env, inputs, receiver, Some(pure_recv_ty));
    let mres = match sdef_opt.and_then(|sdef| {
        let sinfo = env.struct_defs.get(&sdef)?;
        let &fidx = sinfo.field_index.get(&field)?;
        let finfo = sinfo.fields.get(fidx)?;
        let field_def = env
            .member_origins
            .struct_field_defs
            .get(&(sdef, field))
            .copied();
        Some((sdef, field_def, finfo.span))
    }) {
        Some((struct_def, field_def, field_span)) => {
            if let Some(&nested_sdef) = env
                .member_origins
                .field_struct_origin
                .get(&(struct_def, field))
            {
                env.member_origins
                    .table
                    .insert_struct_origin(id, nested_sdef);
            }
            MemberResolution::StructField {
                struct_def,
                field_def,
                field_name: field,
                field_span,
                field_ty,
            }
        }
        None => MemberResolution::RecordField {
            field_name: field,
            field_ty,
        },
    };
    env.member_origins.table.insert(id, mres);
}

/// Records a resolved method/UFCS call site in [`MemberResTable`] and propagates
/// struct return origins.
pub(crate) fn record_selected_call_member(
    env: &mut TypeEnv,
    call_id: ExprId,
    is_member_site: bool,
    chosen: &FnSig,
    ret_ty: TypeId,
) {
    if let Some(&sdef) = env.member_origins.fn_ret_struct_origin.get(&chosen.def_id) {
        env.member_origins.table.insert_struct_origin(call_id, sdef);
    }
    if is_member_site {
        env.member_origins.table.insert(
            call_id,
            MemberResolution::Method {
                method_def: chosen.def_id,
                method_name: chosen.name,
                method_span: chosen.span,
                ret_ty,
            },
        );
    }
}

/// Prunes any non-member call entries and ensures `Expr::MethodCall` /
/// `Expr::MutMethodCall` / zero-arg UFCS `Expr::Field` sites carry their
/// canonical [`MemberResolution::Method`] entries.
pub(crate) fn finalize_member_resolutions(env: &mut TypeEnv, ast: &AstArena) {
    let mut keep = Vec::new();
    for (eid, &mres) in env.member_origins.table.iter() {
        let is_member_expr = matches!(
            ast.expr(eid),
            Some(
                Expr::Field { .. }
                    | Expr::SafeField { .. }
                    | Expr::MethodCall { .. }
                    | Expr::MutMethodCall { .. }
            )
        );
        if is_member_expr {
            keep.push((eid, mres));
        }
    }
    let origins = std::mem::take(&mut env.member_origins.table.expr_struct_origins);
    let mut rebuilt = MemberResTable {
        entries: DenseMap::with_capacity(keep.len()),
        expr_struct_origins: origins,
    };
    for (eid, mres) in keep {
        rebuilt.insert(eid, mres);
    }
    env.member_origins.table = rebuilt;
}

pub(crate) fn resolve_expr_struct_origin(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    start_expr: ExprId,
    pure_ty_fallback: Option<TypeId>,
) -> Option<DefId> {
    ensure_seeded(env, inputs);
    let mut visited_exprs: FastHashSet<ExprId> = FastHashSet::default();
    let mut visited_defs: FastHashSet<DefId> = FastHashSet::default();
    let mut cur_expr = start_expr;
    loop {
        if let Some(cached) = env.member_origins.table.expr_struct_owner(cur_expr) {
            env.member_origins
                .table
                .insert_struct_origin(start_expr, cached);
            return Some(cached);
        }
        if !visited_exprs.insert(cur_expr) {
            break;
        }
        match inputs.ast.expr(cur_expr) {
            Some(Expr::This) => {
                let sdef = env
                    .active_fn_def
                    .and_then(|f| env.member_origins.method_recv_struct.get(&f).copied())?;
                env.member_origins
                    .table
                    .insert_struct_origin(start_expr, sdef);
                return Some(sdef);
            }
            Some(Expr::Name(sym)) => {
                let Some(def_id) = (match inputs.resolved.expr_resolution(cur_expr) {
                    Some(Resolution::Single(d)) => Some(*d),
                    _ => env.lookup_scope_sym(*sym),
                }) else {
                    break;
                };
                if let Some(&sdef) = env.member_origins.def_struct_origin.get(def_id) {
                    env.member_origins
                        .table
                        .insert_struct_origin(start_expr, sdef);
                    return Some(sdef);
                }
                if !visited_defs.insert(def_id) {
                    break;
                }
                if let Some(&rhs) = env.member_origins.bind_rhs_expr.get(&def_id) {
                    cur_expr = rhs;
                } else {
                    break;
                }
            }
            Some(
                Expr::Annotated { expr, .. }
                | Expr::With { base: expr, .. }
                | Expr::Else { expr, .. }
                | Expr::Block {
                    tail: Some(expr), ..
                },
            ) => cur_expr = *expr,
            Some(Expr::Record(_)) => return None,
            _ => break,
        }
    }
    let pure_ty = pure_ty_fallback.or_else(|| env.expr_types.get(start_expr.0).copied())?;
    let [sdef] = env
        .member_origins
        .struct_by_record_ty
        .get(&pure_ty)?
        .as_slice()
    else {
        return None;
    };
    env.member_origins
        .table
        .insert_struct_origin(start_expr, *sdef);
    Some(*sdef)
}
