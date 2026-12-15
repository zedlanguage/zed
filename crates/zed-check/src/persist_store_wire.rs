//! End-to-end surface typechecking, typed schema-record inference, `ZST1`
//! column symbol-table encoding, `with store(...)` validation, migration
//! checking, and linear `StoreTxn` (`mustConsume(by: [commit, rollback])`)
//! enforcement (`R7-03b/persist-store`, `design/03-06 §6.8`).

#![forbid(unsafe_code)]

mod linear;
mod linear_ctrl;
mod schema_check;
mod spec_parse;

use zed_diag::DiagDoc;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, Expr, ExprId};
use zed_types::{TypeId, is_subtype};

use crate::calls::{CallSite, ResolvedCallArg};
use crate::env::{TypeEnv, TypedUnit};
use crate::infer::CheckInputs;
use crate::lit::unescape_string_lit;
use crate::store_schema::{E_STORE_BINDING_CONTRACT, StoreFieldType, VersionedStoreSchema};

pub(crate) use self::linear::check_unit_store_txn_linearity;
pub(crate) use self::schema_check::check_unit_store_facets_and_migrations;
pub(crate) use self::spec_parse::parse_schema_spec_str;

/// Numeric persistent store opcode matching `zed_rt::PersistOpCode`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum StoreOpKind {
    /// `store_open(schema_spec, path) -> int | #permissionDenied | #ioError | #contractMismatch`
    Open = 1,
    /// `store_begin(store) -> int | #invalid | #contractMismatch`
    Begin = 2,
    /// `store_put(tx, key, row) -> int | #invalid | #contractMismatch`
    Put = 3,
    /// `store_delete(tx, key) -> int | #invalid`
    Delete = 4,
    /// `store_txn_get(tx, key) -> Record | #notFound | #invalid`
    TxnGet = 5,
    /// `store_commit(tx) -> int | #collision | #ioError | #contractMismatch`
    Commit = 6,
    /// `store_rollback(tx) -> #ok | #invalid | #contractMismatch`
    Rollback = 7,
    /// `store_get(store, key) -> Record | #notFound | #ioError`
    Get = 8,
    /// `store_checkpoint(store) -> int | #ioError | #contractMismatch`
    Checkpoint = 9,
    /// `store_migrate(store, v2_schema, plan) -> int | #contractMismatch | #collision | #ioError`
    Migrate = 10,
    /// `store_close(store) -> int | #contractMismatch | #ioError`
    Close = 11,
}

impl StoreOpKind {
    /// Resolves a built-in prelude store function name to [`StoreOpKind`].
    #[must_use]
    pub fn from_builtin_name(name: &str) -> Option<Self> {
        match name {
            "store_open" => Some(Self::Open),
            "store_begin" => Some(Self::Begin),
            "store_put" => Some(Self::Put),
            "store_delete" => Some(Self::Delete),
            "store_txn_get" => Some(Self::TxnGet),
            "store_commit" => Some(Self::Commit),
            "store_rollback" => Some(Self::Rollback),
            "store_get" => Some(Self::Get),
            "store_checkpoint" => Some(Self::Checkpoint),
            "store_migrate" => Some(Self::Migrate),
            "store_close" => Some(Self::Close),
            _ => None,
        }
    }
}

/// Checked lowering metadata for one `store_*` expression.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreOpCall {
    /// Operation opcode.
    pub kind: StoreOpKind,
    /// Ordered argument expressions passed to `PrimOp::StoreOp`.
    pub arg_exprs: Vec<ExprId>,
    /// Source span of the call expression.
    pub span: Span,
}

/// Typechecks a built-in `store_*` prelude call, returning its exact result type.
pub(crate) fn try_check_store_builtin_call(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    site: CallSite,
    cname: &str,
    args: &[ResolvedCallArg],
) -> Option<TypeId> {
    let kind = StoreOpKind::from_builtin_name(cname)?;
    let Expr::Call { args: ast_args, .. } = inputs.ast.expr(site.call_id)? else {
        return None;
    };
    env.resolved_builtin_spans.insert(site.span);
    let arg_exprs: Vec<ExprId> = ast_args.iter().filter_map(|a| a.value).collect();
    if arg_exprs.len() != args.len() {
        env.push_diag(DiagDoc::error(
            E_STORE_BINDING_CONTRACT,
            site.span,
            format!("`{cname}` requires explicit argument values"),
        ));
        return Some(env.arena.never);
    }
    let ret_ty = check_store_op_signature(env, inputs, kind, &arg_exprs, args, site.span);
    env.r7.store_ops.insert(
        site.call_id,
        StoreOpCall {
            kind,
            arg_exprs,
            span: site.span,
        },
    );
    Some(ret_ty)
}

fn check_store_op_signature(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    kind: StoreOpKind,
    arg_exprs: &[ExprId],
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let (int_ty, str_ty) = (env.arena.int_ty, env.arena.str_ty);
    match kind {
        StoreOpKind::Open => check_store_open_sig(env, inputs, arg_exprs, args, span),
        StoreOpKind::Begin => {
            if !expect_arg_types(env, args, &[int_ty], "store_begin", span) {
                return env.arena.never;
            }
            env.arena
                .union([int_ty, env.r7.invalid_ty, env.r7.contract_mismatch_ty])
        }
        StoreOpKind::Put => check_store_put_sig(env, args, span),
        StoreOpKind::Delete => {
            if !expect_arg_types(env, args, &[int_ty, str_ty], "store_delete", span) {
                return env.arena.never;
            }
            env.arena.union([int_ty, env.r7.invalid_ty])
        }
        StoreOpKind::TxnGet | StoreOpKind::Get => {
            let name = if kind == StoreOpKind::TxnGet {
                "store_txn_get"
            } else {
                "store_get"
            };
            if !expect_arg_types(env, args, &[int_ty, str_ty], name, span) {
                return env.arena.never;
            }
            let row_ty = resolve_handle_row_ty(env, inputs, arg_exprs[0]).unwrap_or(env.arena.any);
            env.arena
                .union([row_ty, env.not_found_ty, env.r7.io_error_ty])
        }
        StoreOpKind::Commit => {
            if !expect_arg_types(env, args, &[int_ty], "store_commit", span) {
                return env.arena.never;
            }
            env.arena.union([
                int_ty,
                env.r7.collision_ty,
                env.r7.io_error_ty,
                env.r7.contract_mismatch_ty,
            ])
        }
        StoreOpKind::Rollback => {
            if !expect_arg_types(env, args, &[int_ty], "store_rollback", span) {
                return env.arena.never;
            }
            env.arena
                .union([env.r7.ok_ty, env.r7.invalid_ty, env.r7.contract_mismatch_ty])
        }
        StoreOpKind::Checkpoint | StoreOpKind::Close => {
            let name = if kind == StoreOpKind::Checkpoint {
                "store_checkpoint"
            } else {
                "store_close"
            };
            if !expect_arg_types(env, args, &[int_ty], name, span) {
                return env.arena.never;
            }
            env.arena
                .union([int_ty, env.r7.io_error_ty, env.r7.contract_mismatch_ty])
        }
        StoreOpKind::Migrate => check_store_migrate_sig(env, inputs, arg_exprs, args, span),
    }
}

fn check_store_open_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arg_exprs: &[ExprId],
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let (int_ty, str_ty) = (env.arena.int_ty, env.arena.str_ty);
    if !expect_arg_types(env, args, &[str_ty, str_ty], "store_open", span) {
        return env.arena.never;
    }
    if let Some(schema) = extract_literal_schema(inputs, arg_exprs[0], span) {
        let row_ty = schema_to_row_type(env, &schema);
        env.r7.store_expr_row_tys.insert(arg_exprs[0], row_ty);
        env.r7.store_open_schemas.insert(arg_exprs[0], schema);
    }
    env.arena.union([
        int_ty,
        env.r7.permission_denied_ty,
        env.r7.io_error_ty,
        env.r7.contract_mismatch_ty,
    ])
}

fn check_store_put_sig(env: &mut TypeEnv, args: &[ResolvedCallArg], span: Span) -> TypeId {
    let (int_ty, str_ty) = (env.arena.int_ty, env.arena.str_ty);
    if args.len() != 3
        || !is_subtype(&env.arena, args[0].ty, int_ty).unwrap_or(false)
        || !is_subtype(&env.arena, args[1].ty, str_ty).unwrap_or(false)
    {
        env.push_diag(DiagDoc::error(
            E_STORE_BINDING_CONTRACT,
            span,
            "`store_put` expects `(tx: int, key: Utf8String, row: Record)`",
        ));
        return env.arena.never;
    }
    env.arena
        .union([int_ty, env.r7.invalid_ty, env.r7.contract_mismatch_ty])
}

fn check_store_migrate_sig(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    arg_exprs: &[ExprId],
    args: &[ResolvedCallArg],
    span: Span,
) -> TypeId {
    let (int_ty, str_ty) = (env.arena.int_ty, env.arena.str_ty);
    if !expect_arg_types(env, args, &[int_ty, str_ty, str_ty], "store_migrate", span) {
        return env.arena.never;
    }
    if let Some(schema) = extract_literal_schema(inputs, arg_exprs[1], span) {
        let row_ty = schema_to_row_type(env, &schema);
        if let Some(def_id) = resolve_expr_def(inputs.resolved, arg_exprs[0]) {
            env.r7.store_def_row_tys.insert(def_id, row_ty);
        }
    }
    env.arena.union([
        int_ty,
        env.r7.contract_mismatch_ty,
        env.r7.collision_ty,
        env.r7.io_error_ty,
    ])
}

fn expect_arg_types(
    env: &mut TypeEnv,
    args: &[ResolvedCallArg],
    expected: &[TypeId],
    name: &str,
    span: Span,
) -> bool {
    if args.len() != expected.len() {
        env.push_diag(DiagDoc::error(
            E_STORE_BINDING_CONTRACT,
            span,
            format!(
                "`{name}` expects {} argument(s), got {}",
                expected.len(),
                args.len()
            ),
        ));
        return false;
    }
    for (arg, &exp) in args.iter().zip(expected) {
        if !is_subtype(&env.arena, arg.ty, exp).unwrap_or(false) {
            env.push_diag(DiagDoc::error(
                E_STORE_BINDING_CONTRACT,
                arg.span,
                format!("`{name}` argument type mismatch"),
            ));
            return false;
        }
    }
    true
}

pub(crate) fn record_store_bind_row_type(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    def_id: DefId,
    val_expr: ExprId,
) {
    let inner = peel_else_or_annot(inputs.ast, val_expr);
    if let Some(op) = env.r7.store_ops.get(&inner).cloned() {
        match op.kind {
            StoreOpKind::Open => {
                if let Some(&rty) = op
                    .arg_exprs
                    .first()
                    .and_then(|e| env.r7.store_expr_row_tys.get(e))
                {
                    env.r7.store_def_row_tys.insert(def_id, rty);
                }
            }
            StoreOpKind::Begin | StoreOpKind::Put | StoreOpKind::Delete => {
                if let Some(&src) = op.arg_exprs.first()
                    && let Some(rty) = resolve_handle_row_ty(env, inputs, src)
                {
                    env.r7.store_def_row_tys.insert(def_id, rty);
                }
            }
            _ => {}
        }
    }
}

fn resolve_handle_row_ty(
    env: &TypeEnv,
    inputs: &CheckInputs<'_>,
    expr_id: ExprId,
) -> Option<TypeId> {
    let inner = peel_else_or_annot(inputs.ast, expr_id);
    if let Some(def_id) = resolve_expr_def(inputs.resolved, inner)
        && let Some(&rty) = env.r7.store_def_row_tys.get(&def_id)
    {
        return Some(rty);
    }
    if let Some(op) = env.r7.store_ops.get(&inner)
        && op.kind == StoreOpKind::Open
    {
        return op
            .arg_exprs
            .first()
            .and_then(|e| env.r7.store_expr_row_tys.get(e).copied());
    }
    None
}

fn peel_else_or_annot(ast: &AstArena, mut eid: ExprId) -> ExprId {
    loop {
        match ast.expr(eid) {
            Some(Expr::Else { expr, .. } | Expr::Annotated { expr, .. }) => eid = *expr,
            _ => return eid,
        }
    }
}

fn resolve_expr_def(resolved: &ResolvedUnit, eid: ExprId) -> Option<DefId> {
    match resolved.expr_resolution(eid) {
        Some(Resolution::Single(d)) => Some(*d),
        _ => None,
    }
}

fn extract_literal_schema(
    inputs: &CheckInputs<'_>,
    eid: ExprId,
    span: Span,
) -> Option<VersionedStoreSchema> {
    let Expr::String(sym) = inputs.ast.expr(eid)? else {
        return None;
    };
    let text = unescape_string_lit(inputs.interner.resolve(*sym)?)?;
    parse_schema_spec_str(&text, span, inputs.interner).ok()
}

fn schema_to_row_type(env: &mut TypeEnv, schema: &VersionedStoreSchema) -> TypeId {
    let mut fields = Vec::with_capacity(schema.columns.len());
    for col in &schema.columns {
        let base = match col.field_type {
            StoreFieldType::Bool => env.arena.bool_ty,
            StoreFieldType::Int
            | StoreFieldType::Int32
            | StoreFieldType::Int64
            | StoreFieldType::Timestamp => env.arena.int_ty,
            StoreFieldType::F64 => env.arena.f64_ty,
            StoreFieldType::Utf8String { .. } => env.arena.str_ty,
            StoreFieldType::Bytes { .. } => env.arena.bytes_ty,
            StoreFieldType::Semantic(tid) => tid,
        };
        let ty = if col.nullable {
            env.arena.union([base, env.r7.none_ty])
        } else {
            base
        };
        fields.push((col.name, ty));
    }
    env.arena.record(fields)
}

/// Runs all unit-wide persistent store checks (`with store(...)` contracts,
/// static schema/migration checks, linear `StoreTxn` consumption) and encodes
/// the `ZST1` column symbol table onto `typed`.
pub(crate) fn check_unit_persist_stores(
    typed: &mut TypedUnit,
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    interner: &mut Interner,
) {
    check_unit_store_facets_and_migrations(typed, ast, top_decls, resolved, interner);
    if !typed.r7.store_ops.is_empty() {
        check_unit_store_txn_linearity(typed, ast, top_decls, resolved, interner);
        typed.r7.store_sym_blob = encode_zst1_unit_symbols(typed, ast, interner);
    }
}

/// Encodes `ZST1` symbol blob covering all struct/record/schema column names in `ast`.
fn encode_zst1_unit_symbols(typed: &TypedUnit, ast: &AstArena, interner: &mut Interner) -> Vec<u8> {
    let ok_sym = interner.intern("ok").0;
    let cm_sym = interner.intern("contractMismatch").0;
    let mut syms: FastHashMap<u32, String> = FastHashMap::default();
    for s in typed.structs.values() {
        for f in &s.fields {
            if let Some(n) = interner.resolve(f.name) {
                syms.insert(f.name.0, n.to_owned());
            }
        }
    }
    for i in 0..ast.expr_count() {
        match ast.expr(ExprId(i as u32)) {
            Some(Expr::Record(fields)) => {
                for f in fields {
                    if let Some(n) = interner.resolve(f.name) {
                        syms.insert(f.name.0, n.to_owned());
                    }
                }
            }
            Some(Expr::Field { field, .. } | Expr::SafeField { field, .. }) => {
                if let Some(n) = interner.resolve(*field) {
                    syms.insert(field.0, n.to_owned());
                }
            }
            _ => {}
        }
    }
    for i in 0..ast.decl_count() {
        if let Some(Decl::Struct { fields, .. }) = ast.decl(DeclId(i as u32)) {
            for f in fields {
                if let zed_syntax::ast::StructField::Typed { name, .. } = f
                    && let Some(n) = interner.resolve(*name)
                {
                    syms.insert(name.0, n.to_owned());
                }
            }
        }
    }
    for sc in typed.r7.store_open_schemas.values() {
        for col in &sc.columns {
            if let Some(n) = interner.resolve(col.name) {
                syms.insert(col.name.0, n.to_owned());
            }
        }
    }
    let mut sorted: Vec<(u32, String)> = syms.into_iter().collect();
    sorted.sort_unstable_by_key(|(id, _)| *id);
    let mut out = Vec::with_capacity(16 + sorted.len() * 16);
    out.extend_from_slice(b"ZST1");
    out.extend_from_slice(&ok_sym.to_le_bytes());
    out.extend_from_slice(&cm_sym.to_le_bytes());
    out.extend_from_slice(&(sorted.len() as u32).to_le_bytes());
    for (id, name) in sorted {
        out.extend_from_slice(&id.to_le_bytes());
        let len = u16::try_from(name.len()).unwrap_or(u16::MAX);
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&name.as_bytes()[..usize::from(len)]);
    }
    out
}
