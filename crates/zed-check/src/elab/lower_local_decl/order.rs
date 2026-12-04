//! Block-local function zero-capture lifting, intra-block sibling dependency
//! analysis, and callee-first topological ordering for [`ZirLowerer`] and
//! [`KernelLowerer`].

mod def_refs;
mod kernel_order;

pub(super) use self::def_refs::visit_expr_def_refs;
pub(crate) use self::kernel_order::{eval_kpun_arg, order_kblock_chunks, raw_karg_sources};

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{Decl, DeclId, ExprId, Param, Stmt, StmtId};
use zed_zir::ValueId;

use self::def_refs::{
    MSG_MUTUAL_LOCAL, MSG_STMT_FN_CYCLE, build_sibling_sccs, collect_bind_defs,
    collect_expr_def_refs_with_defaults, has_unregistered_local_fn, propagate_capturing_flags,
    stmt_rhs_expr,
};
use super::{allocate_lifted_zir_fn, expr_refs_def};
use crate::elab::ElabError;
use crate::elab::lower_closure::{CaptureInputs, compute_lambda_captures_typed};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::unwrap_annotated;

struct BlockLocalFn {
    def_id: DefId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    item_idx: usize,
}

enum ZirBlockItem {
    LocalFn {
        fn_idx: usize,
        stmt_id: StmtId,
    },
    Stmt {
        stmt_id: StmtId,
        bind_defs: Vec<DefId>,
    },
}

/// Pre-registers and dependency-orders block-local functions once at block entry
/// so earlier ordinary statements (`y = g(2)`) and earlier local functions can
/// call later lifted or capturing local functions without failing with
/// `UnresolvedBinding`.
pub(crate) fn pre_register_zir_block_at_entry(
    ctx: &mut ZirLowerer<'_>,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if !has_unregistered_local_fn(ctx, work) {
        return Ok(());
    }
    let (base, items, fns, pending_binds) = collect_zir_block_items(ctx, work);
    let (capturing, fn_edges, fn_bind_deps) = analyze_zir_block_captures(ctx, &fns, &pending_binds);
    let sccs = build_sibling_sccs(fns.len(), &fn_edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            return Err(ElabError::UnsupportedExpr {
                kind: MSG_MUTUAL_LOCAL,
                span: fns[comp[0].0 as usize].span,
            });
        }
    }
    for (i, f) in fns.iter().enumerate() {
        if capturing[i] {
            ctx.local_fn_params.insert(f.def_id, f.params.clone());
        } else {
            allocate_lifted_zir_fn(ctx, f.def_id, f.name, &f.params, f.body, f.span);
        }
    }
    let by_def = index_zir_block_defs(&items, &fns, &capturing);
    let edges = build_zir_block_edges(
        ctx,
        &items,
        &fns,
        &capturing,
        &fn_edges,
        &fn_bind_deps,
        &by_def,
    );
    let has_fwd = edges
        .iter()
        .enumerate()
        .any(|(i, es)| es.iter().any(|&j| j > i));
    if !has_fwd {
        return Ok(());
    }
    reorder_zir_block_items(ctx, base, &items, &fns, &capturing, &edges, work)
}

type ZirBlockItems = (
    usize,
    Vec<ZirBlockItem>,
    Vec<BlockLocalFn>,
    Vec<(SymId, DefId)>,
);

fn collect_zir_block_items(ctx: &ZirLowerer<'_>, work: &[LowerStep]) -> ZirBlockItems {
    let (mut items, mut fns, mut pending_binds) = (Vec::new(), Vec::new(), Vec::new());
    let mut base = work.len();
    for (pos, step) in work.iter().enumerate().rev() {
        let LowerStep::ExecStmt(sid) = *step else {
            break;
        };
        base = pos;
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match ctx.ast.stmt(sid) {
            Some(Stmt::Decl(raw)) => {
                let did = unwrap_annotated(ctx.ast, *raw);
                push_zir_decl(ctx, did, sid, &mut items, &mut fns, &mut pending_binds);
            }
            Some(Stmt::Bind { targets, .. }) => {
                let mut bdefs = Vec::new();
                collect_bind_defs(ctx, targets, sspan, &mut bdefs, &mut pending_binds);
                items.push(ZirBlockItem::Stmt {
                    stmt_id: sid,
                    bind_defs: bdefs,
                });
            }
            _ => items.push(ZirBlockItem::Stmt {
                stmt_id: sid,
                bind_defs: Vec::new(),
            }),
        }
    }
    (base, items, fns, pending_binds)
}

fn push_zir_decl(
    ctx: &ZirLowerer<'_>,
    decl_id: DeclId,
    stmt_id: StmtId,
    items: &mut Vec<ZirBlockItem>,
    fns: &mut Vec<BlockLocalFn>,
    pending_binds: &mut Vec<(SymId, DefId)>,
) {
    let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
    match ctx.ast.decl(decl_id) {
        Some(Decl::Function {
            name, params, body, ..
        }) if ctx
            .resolved
            .decl_def(decl_id)
            .is_some_and(|d| !ctx.func_meta.contains_key(&d)) =>
        {
            if let Some(def_id) = ctx.resolved.decl_def(decl_id) {
                let item_idx = items.len();
                let fn_idx = fns.len();
                fns.push(BlockLocalFn {
                    def_id,
                    name: *name,
                    params: params.clone(),
                    body: *body,
                    span,
                    item_idx,
                });
                items.push(ZirBlockItem::LocalFn { fn_idx, stmt_id });
            }
        }
        Some(Decl::Bind { targets, .. }) => {
            let mut bdefs = Vec::new();
            collect_bind_defs(ctx, targets, span, &mut bdefs, pending_binds);
            items.push(ZirBlockItem::Stmt {
                stmt_id,
                bind_defs: bdefs,
            });
        }
        _ => items.push(ZirBlockItem::Stmt {
            stmt_id,
            bind_defs: Vec::new(),
        }),
    }
}

fn analyze_zir_block_captures(
    ctx: &mut ZirLowerer<'_>,
    fns: &[BlockLocalFn],
    pending_binds: &[(SymId, DefId)],
) -> (Vec<bool>, Vec<Vec<usize>>, Vec<Vec<DefId>>) {
    let fn_index: FastHashMap<DefId, usize> =
        fns.iter().enumerate().map(|(i, f)| (f.def_id, i)).collect();
    let bind_set: FastHashSet<DefId> = pending_binds.iter().map(|&(_, d)| d).collect();
    let mut temp_keys = Vec::with_capacity(fns.len() + pending_binds.len());
    for &d in bind_set.iter().chain(fn_index.keys()) {
        if let std::collections::hash_map::Entry::Vacant(slot) = ctx.def_values.entry(d) {
            slot.insert(ValueId(u32::MAX));
            temp_keys.push(d);
        }
    }
    let saved_syms: Vec<_> = pending_binds
        .iter()
        .copied()
        .chain(fns.iter().map(|f| (f.name, f.def_id)))
        .map(|(sym, d)| (sym, ctx.scope_syms.insert(sym, d)))
        .collect();
    let (mut capturing, edges, rev_edges, bind_deps) =
        collect_zir_fn_captures(ctx, fns, &fn_index, &bind_set);
    for (sym, prev) in saved_syms.into_iter().rev() {
        match prev {
            Some(old) => {
                ctx.scope_syms.insert(sym, old);
            }
            None => {
                ctx.scope_syms.remove(&sym);
            }
        }
    }
    for d in temp_keys {
        ctx.def_values.remove(&d);
    }
    propagate_capturing_flags(&mut capturing, &rev_edges);
    (capturing, edges, bind_deps)
}

type ZirFnCaptures = (Vec<bool>, Vec<Vec<usize>>, Vec<Vec<usize>>, Vec<Vec<DefId>>);

fn collect_zir_fn_captures(
    ctx: &mut ZirLowerer<'_>,
    fns: &[BlockLocalFn],
    fn_index: &FastHashMap<DefId, usize>,
    bind_set: &FastHashSet<DefId>,
) -> ZirFnCaptures {
    let mut capturing = vec![false; fns.len()];
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
    let mut rev_edges: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
    let mut bind_deps: Vec<Vec<DefId>> = vec![Vec::new(); fns.len()];
    for (i, f) in fns.iter().enumerate() {
        let cap_inputs = CaptureInputs {
            ast: ctx.ast,
            resolved: ctx.resolved,
            binder_defs: &ctx.binder_defs,
            outer_locals: &ctx.def_values,
            outer_scope_syms: &ctx.scope_syms,
            has_this: ctx.this_val.is_some(),
        };
        let caps = compute_lambda_captures_typed(
            &cap_inputs,
            Some(ctx.typed),
            &f.params,
            f.body,
            &mut ctx.capture_scratch,
        );
        if caps.captures_this {
            capturing[i] = true;
        }
        for d in caps.free_defs {
            if let Some(&j) = fn_index.get(&d) {
                if j != i {
                    edges[i].push(j);
                    rev_edges[j].push(i);
                }
            } else {
                capturing[i] = true;
                if bind_set.contains(&d) {
                    bind_deps[i].push(d);
                }
            }
        }
    }
    (capturing, edges, rev_edges, bind_deps)
}

fn index_zir_block_defs(
    items: &[ZirBlockItem],
    fns: &[BlockLocalFn],
    capturing: &[bool],
) -> FastHashMap<DefId, usize> {
    let mut by_def = FastHashMap::default();
    for (idx, item) in items.iter().enumerate() {
        match item {
            ZirBlockItem::LocalFn { fn_idx, .. } if capturing[*fn_idx] => {
                by_def.insert(fns[*fn_idx].def_id, idx);
            }
            ZirBlockItem::Stmt { bind_defs, .. } => {
                by_def.extend(bind_defs.iter().map(|&d| (d, idx)));
            }
            ZirBlockItem::LocalFn { .. } => {}
        }
    }
    by_def
}

fn reorder_zir_block_items(
    ctx: &ZirLowerer<'_>,
    base: usize,
    items: &[ZirBlockItem],
    fns: &[BlockLocalFn],
    capturing: &[bool],
    edges: &[Vec<usize>],
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    let sccs = build_sibling_sccs(items.len(), edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            let mut has_stmt = false;
            let mut err_span: Option<Span> = None;
            for &node in comp {
                match items[node.0 as usize] {
                    ZirBlockItem::LocalFn { fn_idx, .. } => {
                        err_span.get_or_insert(fns[fn_idx].span);
                    }
                    ZirBlockItem::Stmt { .. } => has_stmt = true,
                }
            }
            return Err(ElabError::UnsupportedExpr {
                kind: if has_stmt {
                    MSG_STMT_FN_CYCLE
                } else {
                    MSG_MUTUAL_LOCAL
                },
                span: err_span.unwrap_or(fns[0].span),
            });
        }
        let item_idx = comp[0].0 as usize;
        if let ZirBlockItem::LocalFn { fn_idx, .. } = items[item_idx]
            && capturing[fn_idx]
            && expr_refs_def(
                ctx.ast,
                ctx.resolved,
                ctx.typed,
                fns[fn_idx].body,
                fns[fn_idx].def_id,
            )
        {
            return Err(ElabError::UnsupportedExpr {
                kind: "capturing recursive local function",
                span: fns[fn_idx].span,
            });
        }
    }
    work.truncate(base);
    for comp in sccs.components.iter().rev() {
        let sid = match items[comp[0].0 as usize] {
            ZirBlockItem::LocalFn { stmt_id, .. } | ZirBlockItem::Stmt { stmt_id, .. } => stmt_id,
        };
        work.push(LowerStep::ExecStmt(sid));
    }
    Ok(())
}

fn build_zir_block_edges(
    ctx: &ZirLowerer<'_>,
    items: &[ZirBlockItem],
    fns: &[BlockLocalFn],
    capturing: &[bool],
    fn_edges: &[Vec<usize>],
    fn_bind_deps: &[Vec<DefId>],
    by_def: &FastHashMap<DefId, usize>,
) -> Vec<Vec<usize>> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); items.len()];
    let mut refs = FastHashSet::default();
    let mut prev_stmt: Option<usize> = None;
    for (idx, item) in items.iter().enumerate() {
        match item {
            ZirBlockItem::LocalFn { fn_idx, .. } if capturing[*fn_idx] => {
                for &j in &fn_edges[*fn_idx] {
                    if capturing[j] {
                        edges[idx].push(fns[j].item_idx);
                    }
                }
                for &bd in &fn_bind_deps[*fn_idx] {
                    if let Some(&b_item) = by_def.get(&bd)
                        && b_item != idx
                    {
                        edges[idx].push(b_item);
                    }
                }
            }
            ZirBlockItem::LocalFn { .. } => {}
            ZirBlockItem::Stmt { stmt_id, .. } => {
                if let Some(prev) = prev_stmt {
                    edges[idx].push(prev);
                }
                prev_stmt = Some(idx);
                if let Some(rhs) = stmt_rhs_expr(ctx.ast, *stmt_id) {
                    refs.clear();
                    collect_expr_def_refs_with_defaults(
                        ctx.ast,
                        ctx.resolved,
                        ctx.typed,
                        rhs,
                        &|callee| {
                            ctx.local_fn_params
                                .get(&callee)
                                .map(Vec::as_slice)
                                .or_else(|| {
                                    ctx.func_meta.get(&callee).map(|m| m.ast_params.as_slice())
                                })
                        },
                        &mut refs,
                    );
                    for &target in &refs {
                        if let Some(&j) = by_def.get(&target)
                            && j != idx
                        {
                            edges[idx].push(j);
                        }
                    }
                }
            }
        }
    }
    edges
}
