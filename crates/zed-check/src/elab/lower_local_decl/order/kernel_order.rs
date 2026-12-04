//! Single-pass `O(V + E)` intra-block local-function ordering and punned
//! overload-arm evaluation for [`KernelLowerer`].

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_resolve::{DefId, Resolution, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Expr, ExprId, Param};

use crate::cone_walk::walk_expr_preorder;
use crate::elab::block_plan::BlockStmtSlice;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_flow::{enter_kblock, eval_karg};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::{ArgSource, ElabError};
use crate::env::TypedUnit;

/// Sentinel stored in `KernelLowerer::local_fwd_targets` when a block has at
/// least one satisfied forward local-function reference and needs one `O(V + E)`
/// topological ordering pass right after `enter_kblock` finishes.
pub(crate) const KBLOCK_REORDER_NEEDED: DefId = DefId(u32::MAX);

/// Records forward local sibling references in `O(|body|)` per function and
/// flags the enclosing block for one deferred `O(V + E)` topological ordering
/// pass ([`order_kblock_once`]) once a forward-referenced sibling arrives.
pub(in crate::elab::lower_local_decl) fn reorder_kernel_local_fns(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    params: &[Param],
    body: ExprId,
    _span: Span,
    items: &mut [KBlockItem],
    _stmt_chunks: &mut [Vec<KStep>],
) -> Result<(), ElabError> {
    record_kernel_forward_refs(ctx, def_id, params, body);
    if ctx.local_fwd_targets.remove(&def_id) && items.len() >= 2 {
        ctx.local_fwd_targets.insert(KBLOCK_REORDER_NEEDED);
    }
    Ok(())
}

/// Enters a kernel block and performs at most one `O(V + E)` dependency-first
/// topological ordering pass when forward local-function references were seen.
pub(crate) fn enter_kblock_ordered(
    ctx: &mut KernelLowerer<'_>,
    stmts: BlockStmtSlice,
    tail: Option<ExprId>,
    prefix_discard: Option<ExprId>,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let finish_idx = work.len();
    enter_kblock(ctx, stmts, tail, prefix_discard, span, work)?;
    if ctx.local_fwd_targets.remove(&KBLOCK_REORDER_NEEDED) {
        order_kblock_once(ctx, finish_idx, span, work)?;
    }
    Ok(())
}

/// Performs one `O(V + E)` dependency-first topological ordering pass over all
/// prefix statements pushed onto `work` by `enter_kblock` at `finish_idx`.
pub(crate) fn order_kblock_once(
    ctx: &mut KernelLowerer<'_>,
    finish_idx: usize,
    span: Span,
    work: &mut Vec<KStep>,
) -> Result<(), ElabError> {
    let Some(KStep::FinishBlock { bindings, .. }) = work.get(finish_idx) else {
        return Ok(());
    };
    let has_ret = matches!(bindings.last(), Some(KBlockItem::Return { .. }));
    let prefix_len = bindings.len().saturating_sub(usize::from(has_ret));
    if prefix_len < 2 {
        return Ok(());
    }
    let mut chunks = extract_kblock_chunks(work, prefix_len);
    let KStep::FinishBlock { bindings, .. } = &mut work[finish_idx] else {
        return Ok(());
    };
    let items = &mut bindings[..prefix_len];
    let by_def = index_kernel_block_defs(ctx, items);
    let edges = build_kernel_block_edges(ctx, items, &chunks, &by_def);
    let sccs = build_sibling_sccs(prefix_len, &edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            return Err(ElabError::UnsupportedExpr {
                kind: "mutually recursive local function",
                span,
            });
        }
    }
    let mut old_items: Vec<Option<KBlockItem>> = items
        .iter_mut()
        .map(|it| Some(std::mem::replace(it, KBlockItem::Discard)))
        .collect();
    let mut old_chunks: Vec<Vec<KStep>> = chunks.iter_mut().map(std::mem::take).collect();
    for (dst, comp) in sccs.components.iter().enumerate() {
        let src = comp[0].0 as usize;
        if let Some(it) = old_items[src].take() {
            items[dst] = it;
        }
        chunks[dst] = std::mem::take(&mut old_chunks[src]);
    }
    for chunk in chunks.into_iter().rev() {
        work.extend(chunk);
    }
    Ok(())
}

/// Evaluates a punned argument/field in [`KernelLowerer`], consulting
/// `TypedUnit::selected_pun_entry` and failing closed on multi-arm overloads.
pub(crate) fn eval_kpun_arg(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    let sel = ctx.typed.selected_pun_entry(span);
    if let Some(Some(sel_def)) = sel {
        vals.push(ctx.arena.alloc_spanned(Term::Var(def_sym(sel_def)), span));
        return Ok(());
    }
    let is_ambig = sel == Some(None)
        || ctx.scope_syms.get(&sym).is_some_and(|&s| {
            s.0 & 0x8000_0000 != 0 && ctx.overload_alias_defs.contains(&DefId(s.0 & 0x7FFF_FFFF))
        });
    if is_ambig {
        return Err(ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            span,
        });
    }
    eval_karg(ctx, ArgSource::Pun { sym, span }, work, vals)
}

fn extract_kblock_chunks(work: &mut Vec<KStep>, prefix_len: usize) -> Vec<Vec<KStep>> {
    let mut bounds: Vec<(usize, usize)> = Vec::with_capacity(prefix_len);
    let mut cursor = work.len();
    for _ in 0..prefix_len {
        let end = cursor;
        let base = cursor.saturating_sub(3);
        let start = if base > 0
            && matches!(
                work[base - 1],
                KStep::BindKStmt { .. } | KStep::BindLocalSym { .. }
            ) {
            base - 1
        } else {
            base
        };
        bounds.push((start, end));
        cursor = start;
    }
    let mut tail = work.split_off(cursor);
    let mut chunks = Vec::with_capacity(prefix_len);
    for (start, _end) in bounds {
        chunks.push(tail.split_off(start - cursor));
    }
    chunks
}

fn index_kernel_block_defs(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
) -> FastHashMap<DefId, usize> {
    let mut by_def: FastHashMap<DefId, usize> = FastHashMap::default();
    for (idx, item) in items.iter().enumerate() {
        match item {
            KBlockItem::BindDef { sym, .. } => {
                by_def.insert(DefId(sym.0 & 0x7FFF_FFFF), idx);
            }
            KBlockItem::Bind { targets, span } | KBlockItem::BindGuard { targets, span, .. } => {
                for target in targets {
                    if let BindTarget::Name(sym) = *target
                        && let Some(&d) = ctx.binder_defs.get(&(sym, *span))
                    {
                        by_def.insert(d, idx);
                    }
                }
            }
            _ => {}
        }
    }
    by_def
}

fn build_kernel_block_edges(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    stmt_chunks: &[Vec<KStep>],
    by_def: &FastHashMap<DefId, usize>,
) -> Vec<Vec<usize>> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); items.len()];
    let mut refs = FastHashSet::default();
    let mut prev_stmt: Option<usize> = None;
    for (i, item) in items.iter().enumerate() {
        refs.clear();
        if let KBlockItem::BindDef { sym, .. } = *item {
            let d = DefId(sym.0 & 0x7FFF_FFFF);
            if let Some(info) = ctx.func_infos.get(&d) {
                collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, info.body, &mut refs);
                for p in &info.params {
                    if let Some(de) = p.default {
                        collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, de, &mut refs);
                    }
                }
            }
        } else {
            if let Some(prev) = prev_stmt {
                edges[i].push(prev);
            }
            prev_stmt = Some(i);
            for step in &stmt_chunks[i] {
                if let KStep::EnterExpr(eid) = *step {
                    collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, eid, &mut refs);
                }
            }
        }
        for &target in &refs {
            if let Some(&j) = by_def.get(&target)
                && j != i
            {
                edges[i].push(j);
            }
        }
    }
    edges
}

fn record_kernel_forward_refs(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    params: &[Param],
    body: ExprId,
) {
    let mut refs = FastHashSet::default();
    collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, body, &mut refs);
    for p in params {
        if let Some(de) = p.default {
            collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, de, &mut refs);
        }
    }
    for target in refs {
        if target != def_id
            && !ctx.func_infos.contains_key(&target)
            && ctx.resolved.def(target).is_some_and(|i| !i.is_top)
        {
            ctx.local_fwd_targets.insert(target);
        }
    }
}

pub(super) fn build_sibling_sccs(count: usize, edges: &[Vec<usize>]) -> zed_ds::SccResult {
    let mut gb = DiGraphBuilder::with_nodes(count);
    for (src, dsts) in edges.iter().enumerate() {
        let s = DsNodeId(u32::try_from(src).unwrap_or(u32::MAX));
        for &dst in dsts {
            gb.add_edge(s, DsNodeId(u32::try_from(dst).unwrap_or(u32::MAX)));
        }
    }
    tarjan_scc(&gb.build())
}

pub(super) fn collect_expr_def_refs(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    root: ExprId,
    out: &mut FastHashSet<DefId>,
) {
    walk_expr_preorder(ast, root, |eid| {
        if let Some(Resolution::Single(d)) = resolved.expr_resolution(eid) {
            out.insert(*d);
        }
        if let Some(d) = typed.selected_call(eid) {
            out.insert(d);
        }
        if let Some(hs) = typed.interp_holes(eid) {
            for h in hs {
                if let Some(d) = h.callee {
                    out.insert(d);
                }
            }
        }
        match ast.expr(eid) {
            Some(Expr::Call { args, .. } | Expr::MethodCall { args, .. }) => {
                for (idx, a) in args.iter().enumerate() {
                    if a.value.is_none() {
                        if let Some(d) = typed.selected_pun_entry(a.span).flatten() {
                            out.insert(d);
                        } else if let Some(Resolution::Single(d)) =
                            resolved.call_arg_pun_resolution(eid, idx)
                        {
                            out.insert(*d);
                        }
                    }
                }
            }
            Some(Expr::Record(fields)) => {
                for (idx, f) in fields.iter().enumerate() {
                    if f.value.is_none() {
                        if let Some(d) = typed.selected_pun_entry(f.span).flatten() {
                            out.insert(d);
                        } else if let Some(Resolution::Single(d)) =
                            resolved.record_field_pun_resolution(eid, idx)
                        {
                            out.insert(*d);
                        }
                    }
                }
            }
            _ => {}
        }
        true
    });
}
