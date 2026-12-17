//! Block-local `Stmt::Decl` lowering for [`ZirLowerer`] and [`KernelLowerer`]:
//! zero-capture local functions lift to private ZIR functions, capturing local
//! functions lower to closures, and local binds mirror `Stmt::Bind`.

mod indexed;
mod indexed_dense;
mod indexed_dense_ops;
mod indexed_dense_plan;
mod indexed_dense_read;
mod indexed_dense_ring;
mod indexed_dense_scalar;
mod indexed_dense_scalar_lower;
mod indexed_dense_scan;
mod indexed_kernel;
mod local_method;
mod mutual_kernel;
mod mutual_zir;
pub(crate) use self::indexed::{exec_zir_loop_indexed_def, push_indexed_stmt_exprs};
pub(crate) use self::indexed_dense_read::{
    DenseFamilyEntry, DenseReadMode, finish_dense_family_read, try_enter_dense_family_read,
};
pub(crate) use self::mutual_zir::lower_zir_overload_alias;
pub(crate) mod order;

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, Decl, DeclId, ExprId, Param, StmtId};
use zed_types::TypeNode;
use zed_zir::{FuncId, ParamSpec, RegionId, RegionKind, ValueId};

use crate::gen_check::IndexedDefKey;

use self::order::visit_expr_def_refs;
pub(crate) use crate::elab::block_elab::destruct::finish_zir_local_func;
use crate::elab::block_elab::destruct::{push_kpush_stmt, push_zir_push_stmt};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_discard::{classify_kbind_item, classify_kdiscard_item};
use crate::elab::lower_expr_step::{FuncMeta, LowerStep, SavedLambdaEnv, ZirLowerer};
use crate::elab::lower_ty::lower_type_to_edge_fact;
use crate::elab::{ElabError, unwrap_annotated};
use crate::env::TypedUnit;

/// Continuation state for a lifted zero-capture self-recursive local function.
pub(crate) struct LocalFuncStep {
    pub(crate) saved: SavedLambdaEnv,
    pub(crate) body_rid: RegionId,
    pub(crate) def_id: DefId,
    pub(crate) fid: FuncId,
    pub(crate) name: SymId,
    pub(crate) span: Span,
}

/// Returns `true` when `root` references `target` anywhere inside its AST subtree,
/// including selected overloaded calls and string-interpolation converters.
#[must_use]
pub(crate) fn expr_refs_def(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    target: DefId,
) -> bool {
    let mut found = false;
    visit_expr_def_refs(ast, resolved, typed, root, &mut |d| {
        found = d == target;
        !found
    });
    found
}

/// Lowers a block-local `Stmt::Decl` inside [`ZirLowerer`].
pub(crate) fn exec_zir_local_decl(
    ctx: &mut ZirLowerer<'_>,
    raw_decl_id: DeclId,
    stmt_span: Span,
    work: &mut Vec<LowerStep>,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let decl_id = unwrap_annotated(ctx.ast, raw_decl_id);
    let Some(decl) = ctx.ast.decl(decl_id).cloned() else {
        return Ok(());
    };
    let dspan = ctx.ast.decl_span(decl_id).unwrap_or(stmt_span);
    match decl {
        Decl::Bind { targets, value, .. } => {
            work.extend([
                LowerStep::FinishBindStmt {
                    targets,
                    span: dspan,
                },
                LowerStep::PopNonTail,
                LowerStep::EnterExpr(value),
            ]);
            ctx.non_tail_depth += 1;
            Ok(())
        }
        Decl::Function {
            name, params, body, ..
        } => enter_zir_local_fn(ctx, decl_id, name, params, body, dspan, work),
        Decl::Expr(e) => {
            let ack = ctx.ast.decl_ack_target(decl_id);
            push_zir_push_stmt(ctx, None, ack, e, dspan, work, vals);
            Ok(())
        }
        Decl::Push { target, value: e } => {
            let ack = ctx.ast.decl_ack_target(decl_id);
            push_zir_push_stmt(ctx, Some(&target), ack, e, dspan, work, vals);
            Ok(())
        }
        Decl::Method {
            name, params, body, ..
        } => local_method::enter_zir_local_method(ctx, decl_id, name, params, body, dspan, work),
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => exec_zir_indexed_def(
            ctx,
            (IndexedDefKey::Decl(decl_id), Some(decl_id), name, dspan),
            (&keys, value, &boundaries),
        ),
        _ => Ok(()),
    }
}

/// Lowers a block-local `Stmt::IndexedDef` or `Decl::IndexedDef` in [`ZirLowerer`].
pub(crate) fn exec_zir_indexed_def(
    ctx: &mut ZirLowerer<'_>,
    (plan_key, decl_id, name, span): (IndexedDefKey, Option<DeclId>, SymId, Span),
    (keys, value, boundaries): (
        &[zed_syntax::ast::IndexKey],
        ExprId,
        &[zed_syntax::ast::BoundaryItem],
    ),
) -> Result<(), ElabError> {
    let def_id = decl_id
        .and_then(|d| ctx.resolved.decl_def(d))
        .or_else(|| ctx.binder_defs.get(&(name, span)).copied())
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    indexed::lower_zir_local_indexed_def(ctx, plan_key, def_id, name, keys, value, boundaries, span)
}

/// Lowers a loop-body `Stmt::IndexedDef` or `Decl::IndexedDef` to a kernel [`TermId`].
pub(crate) fn eval_kernel_loop_indexed_def(
    ctx: &mut KernelLowerer<'_>,
    decl_id: Option<DeclId>,
    stmt_id: StmtId,
    name: SymId,
    span: Span,
) -> Result<TermId, ElabError> {
    let Some((keys, value, boundaries)) =
        indexed::extract_indexed_stmt_parts(ctx.ast, decl_id, stmt_id)
    else {
        return Err(ElabError::UnsupportedExpr {
            kind: "missing indexed definition",
            span,
        });
    };
    let def_id = decl_id
        .and_then(|d| ctx.resolved.decl_def(d))
        .or_else(|| ctx.binder_defs.get(&(name, span)).copied())
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    indexed_kernel::lower_kernel_indexed_def_term(
        ctx,
        def_id,
        name,
        &keys,
        value,
        &boundaries,
        span,
    )
}

fn enter_zir_local_fn(
    ctx: &mut ZirLowerer<'_>,
    decl_id: DeclId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let def_id = ctx
        .resolved
        .decl_def(decl_id)
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    if ctx.def_values.contains_key(&def_id) {
        return Ok(());
    }
    if ctx.func_meta.contains_key(&def_id) {
        return enter_lifted_zir_local_fn(ctx, def_id, name, &params, body, span, work);
    }
    let first = mutual_zir::CapturingRecMember {
        def_id,
        name,
        params: params.clone(),
        body,
        span,
    };
    if let Some(group) = mutual_zir::collect_capturing_rec_group(ctx, first, work) {
        return mutual_zir::lower_capturing_rec_zir_scc(ctx, group);
    }
    let fn_fact = ctx.def_fact(def_id);
    ctx.local_fn_params.insert(def_id, params.clone());
    work.push(LowerStep::BindLocalDef { def_id, name });
    work.push(LowerStep::EnterLambda {
        id: None,
        params,
        body,
        fn_fact,
        span,
    });
    Ok(())
}

fn enter_lifted_zir_local_fn(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    params: &[Param],
    body: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let (fid, body_rid, param_vids) = ctx
        .func_meta
        .get(&def_id)
        .map(|m| (m.func_id, m.body_rid, m.param_vids.clone()))
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    let saved = SavedLambdaEnv {
        region: ctx.cur_region,
        def_values: std::mem::take(&mut ctx.def_values),
        scope_syms: std::mem::take(&mut ctx.scope_syms),
        def_undo: std::mem::take(&mut ctx.def_undo),
        sym_undo: std::mem::take(&mut ctx.sym_undo),
        this_val: ctx.this_val.take(),
        non_tail_depth: std::mem::replace(&mut ctx.non_tail_depth, 0),
    };
    ctx.cur_region = body_rid;
    ctx.def_values = FastHashMap::default();
    for (i, p) in params.iter().enumerate() {
        if let (Some(&p_def), Some(&p_vid)) =
            (ctx.binder_defs.get(&(p.name, p.span)), param_vids.get(i))
        {
            ctx.def_values.insert(p_def, p_vid);
            ctx.scope_syms.insert(p.name, p_def);
        }
    }
    work.push(LowerStep::FinishLocalFunc(Box::new(LocalFuncStep {
        saved,
        body_rid,
        def_id,
        fid,
        name,
        span,
    })));
    work.push(LowerStep::EnterExpr(body));
    Ok(())
}

/// Schedules kernel-oracle lowering for a block-local `Stmt::Decl`.
pub(crate) fn enter_kernel_local_decl(
    ctx: &mut KernelLowerer<'_>,
    raw_decl_id: DeclId,
    stmt_span: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let decl_id = unwrap_annotated(ctx.ast, raw_decl_id);
    let Some(decl) = ctx.ast.decl(decl_id).cloned() else {
        return Ok(());
    };
    let dspan = ctx.ast.decl_span(decl_id).unwrap_or(stmt_span);
    match decl {
        Decl::Bind { targets, value, .. } => {
            push_kbind_stmt(ctx, targets, value, dspan, items, stmt_chunks);
            Ok(())
        }
        Decl::Function {
            name, params, body, ..
        } => mutual_kernel::enter_kernel_local_fn(
            ctx,
            mutual_kernel::KernelLocalFn {
                decl_id,
                name,
                params,
                body,
                span: dspan,
            },
            items,
            stmt_chunks,
        ),
        Decl::Expr(e) => {
            stmt_chunks.push(vec![
                KStep::PopNonTail,
                KStep::EnterExpr(e),
                KStep::PushNonTail,
            ]);
            items.push(classify_kdiscard_item(ctx, e, dspan));
            Ok(())
        }
        Decl::Push { target, value: e } => {
            push_kpush_stmt(
                ctx,
                Some(&target),
                ctx.ast.decl_ack_target(decl_id),
                e,
                dspan,
                items,
                stmt_chunks,
            );
            Ok(())
        }
        Decl::Method {
            name, params, body, ..
        } => local_method::enter_kernel_local_method(
            ctx,
            decl_id,
            name,
            params,
            body,
            dspan,
            items,
            stmt_chunks,
        ),
        Decl::IndexedDef {
            name,
            keys,
            value,
            boundaries,
            ..
        } => enter_kernel_indexed_def(
            ctx,
            (Some(decl_id), name, dspan),
            (&keys, value, &boundaries),
            items,
            stmt_chunks,
        ),
        _ => Ok(()),
    }
}

fn push_kbind_stmt(
    ctx: &KernelLowerer<'_>,
    targets: Vec<zed_syntax::ast::BindTarget>,
    value: ExprId,
    dspan: Span,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) {
    stmt_chunks.push(vec![
        KStep::BindKStmt {
            targets: targets.clone(),
            span: dspan,
        },
        KStep::PopNonTail,
        KStep::EnterExpr(value),
        KStep::PushNonTail,
    ]);
    items.push(classify_kbind_item(ctx, targets, value, dspan));
}

pub(crate) fn enter_kernel_indexed_def(
    ctx: &mut KernelLowerer<'_>,
    (decl_id, name, dspan): (Option<DeclId>, SymId, Span),
    parts: (
        &[zed_syntax::ast::IndexKey],
        ExprId,
        &[zed_syntax::ast::BoundaryItem],
    ),
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let def_id = decl_id
        .and_then(|d| ctx.resolved.decl_def(d))
        .or_else(|| ctx.binder_defs.get(&(name, dspan)).copied())
        .ok_or(ElabError::UnresolvedBinding { name, span: dspan })?;
    indexed_kernel::lower_kernel_local_indexed_def(
        ctx,
        def_id,
        name,
        parts.0,
        parts.1,
        parts.2,
        dspan,
        items,
        stmt_chunks,
    )
}

pub(crate) use crate::elab::corpus_khelpers::enter_klambda_impl;

/// Wraps `body` in a single `Term::Let` binding `sym = val_term`, substituting
/// pre-lowered local `IndexedDef` terms and expanding mutual local-function SCC packs.
pub(crate) fn wrap_kdef_let(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    val_term: TermId,
    body: TermId,
    span: Span,
) -> TermId {
    if sym.0 & 0x8000_0000 != 0 {
        let def_id = DefId(sym.0 & 0x7FFF_FFFF);
        if ctx.func_infos.contains_key(&def_id)
            && let Some(mutual) =
                mutual_kernel::try_wrap_kmutual_scc_let(ctx, sym, val_term, body, span)
        {
            return mutual;
        }
        if matches!(ctx.arena.get(val_term), Some(Term::Tuple(v)) if v.is_empty())
            && let Some(&pre_term) = ctx.def_terms.get(def_id)
        {
            return indexed_kernel::wrap_kindexed_let(ctx, def_id, sym, pre_term, body, span);
        }
    }
    ctx.arena.alloc_spanned(
        Term::Let {
            name: sym,
            value: val_term,
            body,
        },
        span,
    )
}

/// Pre-allocates a private ZIR function and [`FuncMeta`] entry for a provably
/// zero-capture block-local function.
pub(super) fn allocate_lifted_zir_fn(
    ctx: &mut ZirLowerer<'_>,
    def_id: DefId,
    name: SymId,
    params: &[Param],
    body: ExprId,
    span: Span,
) {
    let (fn_param_tys, ret_ty) = match ctx
        .typed
        .def_type(def_id)
        .and_then(|t| ctx.typed.arena.get(t).cloned())
    {
        Some(TypeNode::Fn { params: ps, ret }) => (ps.to_vec(), ret),
        _ => (Vec::new(), ctx.typed.arena.any),
    };
    let mut specs = Vec::with_capacity(params.len());
    let mut param_facts = Vec::with_capacity(params.len());
    for (i, p) in params.iter().enumerate() {
        let pty = fn_param_tys.get(i).copied().unwrap_or(ctx.typed.arena.any);
        let pf = lower_type_to_edge_fact(&ctx.typed.arena, pty);
        specs.push(ParamSpec::named(p.name, pf.clone()));
        param_facts.push(pf);
    }
    let ret_fact = lower_type_to_edge_fact(&ctx.typed.arena, ret_ty);
    let (body_rid, param_vids) = ctx.create_region(RegionKind::Function, &specs);
    let fid = ctx.add_function(name, body_rid, false, span);
    let _ = ctx.func_ids.insert(def_id, fid);
    let meta = FuncMeta {
        func_id: fid,
        body_rid,
        param_vids,
        param_facts,
        ret_fact,
        ast_params: params.to_vec(),
        is_method: false,
        body_expr: body,
    };
    ctx.func_meta.insert(def_id, meta);
}

#[cfg(test)]
mod d1_cov_local_decl {
    use super::*;
    use crate::elaborate_module_source;
    use zed_intern::Interner;
    use zed_span::FileId;

    #[test]
    fn d1_local_decl_lifted_fallback_and_missing() {
        let mut interner = Interner::new();
        let (p, r, t, _) =
            elaborate_module_source(FileId(0), "main() -> int = 1;", &mut interner).expect("elab");
        let sp = Span::synthetic();
        let sym = interner.intern("f");
        let mut zctx = ZirLowerer::new(&p.arena, &r, &t, &interner);
        allocate_lifted_zir_fn(&mut zctx, DefId(u32::MAX), sym, &[], ExprId(0), sp);
        let mut w = Vec::new();
        let mut v = Vec::new();
        assert!(exec_zir_local_decl(&mut zctx, DeclId(u32::MAX), sp, &mut w, &mut v).is_ok());
    }
}
