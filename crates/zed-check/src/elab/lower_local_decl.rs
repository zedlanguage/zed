//! Block-local `Stmt::Decl` lowering for [`ZirLowerer`] and [`KernelLowerer`]:
//! zero-capture local functions lift to private ZIR functions, capturing local
//! functions lower to closures, and local binds mirror `Stmt::Bind`.

pub(crate) mod order;

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ExprId, Param};
use zed_types::TypeNode;
use zed_zir::{FuncId, ParamSpec, RegionId, RegionKind, ValueId};

use self::order::{pre_register_zir_block_local_fns, reorder_kernel_local_fns};
use crate::cone_walk::walk_expr_preorder;
use crate::elab::kernel_bridge::{KFuncInfo, KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_discard::{classify_kbind_item, classify_kdiscard_item};
use crate::elab::lower_expr_step::{FuncMeta, LowerStep, SavedLambdaEnv, ZirLowerer, pop_val};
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
    walk_expr_preorder(ast, root, |eid| {
        if found {
            return false;
        }
        let mut hits = matches!(resolved.expr_resolution(eid), Some(Resolution::Single(d)) if *d == target)
            || typed.selected_call(eid) == Some(target);
        if !hits && let Some(hs) = typed.interp_holes(eid) {
            for h in hs {
                if h.callee == Some(target) {
                    hits = true;
                    break;
                }
            }
        }
        if hits {
            found = true;
            return false;
        }
        true
    });
    found
}

/// Lowers a block-local `Stmt::Decl` inside [`ZirLowerer`].
pub(crate) fn exec_zir_local_decl(
    ctx: &mut ZirLowerer<'_>,
    raw_decl_id: DeclId,
    stmt_span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let decl_id = unwrap_annotated(ctx.ast, raw_decl_id);
    let Some(decl) = ctx.ast.decl(decl_id).cloned() else {
        return Ok(());
    };
    let dspan = ctx.ast.decl_span(decl_id).unwrap_or(stmt_span);
    match decl {
        Decl::Bind { targets, value, .. } => {
            work.push(LowerStep::FinishBindStmt {
                targets,
                span: dspan,
            });
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(value));
            Ok(())
        }
        Decl::Function {
            name, params, body, ..
        } => enter_zir_local_fn(ctx, decl_id, name, params, body, dspan, work),
        Decl::Expr(e) | Decl::Push { value: e, .. } => {
            work.push(LowerStep::PopDiscard);
            work.push(LowerStep::PopNonTail);
            ctx.non_tail_depth += 1;
            work.push(LowerStep::EnterExpr(e));
            Ok(())
        }
        Decl::Method { .. } => Err(ElabError::UnsupportedExpr {
            kind: "block-local method declaration",
            span: dspan,
        }),
        Decl::IndexedDef { .. } => Err(ElabError::UnsupportedExpr {
            kind: "indexed definition",
            span: dspan,
        }),
        Decl::TypeAlias { .. }
        | Decl::Struct { .. }
        | Decl::Signature { .. }
        | Decl::Import { .. }
        | Decl::UnitAnnot(_)
        | Decl::Annotated { .. }
        | Decl::Error => Ok(()),
    }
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
    if pre_register_zir_block_local_fns(ctx, decl_id, def_id, work)? {
        return Ok(());
    }
    if ctx.func_meta.contains_key(&def_id) {
        return enter_lifted_zir_local_fn(ctx, def_id, name, &params, body, span, work);
    }
    if expr_refs_def(ctx.ast, ctx.resolved, ctx.typed, body, def_id) {
        return Err(ElabError::UnsupportedExpr {
            kind: "capturing recursive local function",
            span,
        });
    }
    let fn_fact = ctx.def_fact(def_id);
    ctx.local_fn_params.insert(def_id, params.clone());
    work.push(LowerStep::BindLocalDef { def_id, name });
    work.push(LowerStep::EnterLambda {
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

/// Finalizes a lifted zero-capture local function, restores the enclosing
/// lexical environment, and records its surface symbol for punned arguments
/// without binding it as a runtime closure value.
pub(crate) fn finish_zir_local_func(
    ctx: &mut ZirLowerer<'_>,
    st: LocalFuncStep,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let body_val = pop_val(vals);
    ctx.set_region_results(st.body_rid, &[body_val]);
    ctx.cur_region = st.saved.region;
    ctx.def_values = st.saved.def_values;
    ctx.scope_syms = st.saved.scope_syms;
    ctx.def_undo = st.saved.def_undo;
    ctx.sym_undo = st.saved.sym_undo;
    ctx.this_val = st.saved.this_val;
    ctx.non_tail_depth = st.saved.non_tail_depth;
    let prev_s = ctx.scope_syms.insert(st.name, st.def_id);
    ctx.sym_undo.push((st.name, prev_s));
    let _ = (st.fid, st.span);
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
            Ok(())
        }
        Decl::Function {
            name, params, body, ..
        } => enter_kernel_local_fn(
            ctx,
            KernelLocalFn {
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
        Decl::Push { value: e, .. } => {
            stmt_chunks.push(vec![
                KStep::PopNonTail,
                KStep::EnterExpr(e),
                KStep::PushNonTail,
            ]);
            items.push(KBlockItem::Discard);
            Ok(())
        }
        Decl::Method { .. } => Err(ElabError::UnsupportedExpr {
            kind: "block-local method declaration",
            span: dspan,
        }),
        Decl::IndexedDef { .. } => Err(ElabError::UnsupportedExpr {
            kind: "indexed definition",
            span: dspan,
        }),
        Decl::TypeAlias { .. }
        | Decl::Struct { .. }
        | Decl::Signature { .. }
        | Decl::Import { .. }
        | Decl::UnitAnnot(_)
        | Decl::Annotated { .. }
        | Decl::Error => Ok(()),
    }
}

struct KernelLocalFn {
    decl_id: DeclId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
}

fn enter_kernel_local_fn(
    ctx: &mut KernelLowerer<'_>,
    info: KernelLocalFn,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
) -> Result<(), ElabError> {
    let KernelLocalFn {
        decl_id,
        name,
        params,
        body,
        span,
    } = info;
    let def_id = ctx
        .resolved
        .decl_def(decl_id)
        .ok_or(ElabError::UnresolvedBinding { name, span })?;
    ctx.func_infos.insert(
        def_id,
        KFuncInfo {
            name,
            params: params.clone(),
            is_method: false,
            body,
            span,
        },
    );
    let self_rec = expr_refs_def(ctx.ast, ctx.resolved, ctx.typed, body, def_id);
    let fn_sym = def_sym(def_id);
    stmt_chunks.push(vec![
        KStep::BindLocalSym {
            name,
            synth: fn_sym,
        },
        KStep::PopNonTail,
        KStep::EnterKLambda {
            params: params.clone(),
            body,
            self_rec_sym: self_rec.then_some((name, fn_sym)),
            span,
        },
        KStep::PushNonTail,
    ]);
    items.push(KBlockItem::BindDef { sym: fn_sym, span });
    reorder_kernel_local_fns(ctx, def_id, &params, body, span, items, stmt_chunks)
}

/// Enters a lambda (or block-local function with optional self-recursion) in
/// [`KernelLowerer`].
pub(crate) fn enter_klambda_impl(
    ctx: &mut KernelLowerer<'_>,
    params: &[Param],
    body: ExprId,
    self_rec_sym: Option<(SymId, SymId)>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let mark = ctx.sym_undo.len();
    let prev_non_tail = std::mem::replace(&mut ctx.non_tail_depth, 0);
    if let Some((surface, synth)) = self_rec_sym {
        ctx.bind_scope(surface, synth);
    }
    let mut psyms = Vec::with_capacity(params.len());
    for p in params {
        let s = ctx.binder_or_fresh(p.name, p.span);
        ctx.bind_scope(p.name, s);
        psyms.push(s);
    }
    work.push(KStep::FinishLambda {
        params: psyms,
        mark,
        prev_non_tail,
        self_rec_sym: self_rec_sym.map(|(_, synth)| synth),
        span,
    });
    work.push(KStep::EnterExpr(body));
    Ok(())
}

/// Wraps `body` in a single `Term::Let` binding `sym = val_term`.
pub(crate) fn wrap_kdef_let(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    val_term: TermId,
    body: TermId,
    span: Span,
) -> TermId {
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
    ctx.func_meta.insert(
        def_id,
        FuncMeta {
            func_id: fid,
            body_rid,
            param_vids,
            param_facts,
            ret_fact,
            ast_params: params.to_vec(),
            is_method: false,
            body_expr: body,
        },
    );
}

/// Handles an un-selected overload or overload-alias `Expr::Name` inside
/// `ZirLowerer`: records unannotated `g = f` alias bindings (whose binder type
/// is an intersection) as zero-cost `Unit` and rejects annotated or escaping
/// multi-arm overload values cleanly.
pub(crate) fn lower_zir_overload_alias(
    ctx: &mut ZirLowerer<'_>,
    span: Span,
    work: &[LowerStep],
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let n = work.len();
    if n >= 2
        && matches!(work[n - 1], LowerStep::PopNonTail)
        && let LowerStep::FinishBindStmt {
            targets,
            span: bspan,
        } = &work[n - 2]
        && let [BindTarget::Name(bsym)] = targets.as_slice()
        && let Some(&target_def) = ctx.binder_defs.get(&(*bsym, *bspan))
        && matches!(
            ctx.typed
                .def_type(target_def)
                .and_then(|t| ctx.typed.arena.get(t)),
            Some(TypeNode::Inter(_) | TypeNode::Fn { .. })
        )
    {
        ctx.overload_alias_defs.insert(target_def);
        let u = ctx.emit_const(
            ctx.cur_region,
            zed_zir::ConstVal::Unit,
            zed_zir::EdgeFact::typed(zed_zir::ZirType::Unit),
            span,
        );
        vals.push(u);
        return Ok(());
    }
    Err(ElabError::UnsupportedExpr {
        kind: "multi-arm overload value",
        span,
    })
}
