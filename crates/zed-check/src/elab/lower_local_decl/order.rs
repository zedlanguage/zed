//! Block-local function zero-capture lifting, intra-block sibling dependency
//! analysis, and callee-first topological ordering for [`ZirLowerer`] and
//! [`KernelLowerer`] (`R5-05a`, `R5-05c`).

use std::collections::VecDeque;

use zed_ds::{DiGraphBuilder, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::{DefId, Resolution};
use zed_span::Span;
use zed_syntax::ast::{BindTarget, Decl, DeclId, ExprId, Param, Stmt};
use zed_zir::ValueId;

use super::{allocate_lifted_zir_fn, expr_refs_def};
use crate::cone_walk::walk_expr_preorder;
use crate::elab::ElabError;
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::lower_closure::{CaptureInputs, compute_lambda_captures_typed};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer};
use crate::elab::unwrap_annotated;

struct BlockLocalFn {
    def_id: DefId,
    name: SymId,
    params: Vec<Param>,
    body: ExprId,
    span: Span,
    cluster_id: u32,
    work_idx: Option<usize>,
}

/// Scans same-block `Decl::Function`s once when the first local function is
/// reached: lifts all provably zero-capture local functions into `ctx.func_meta`,
/// rejects mutual-recursion cycles cleanly, and reorders every forward-dependent
/// contiguous capturing cluster into callee-first topological order.
///
/// Returns `Ok(true)` when `first_decl_id` was eagerly scheduled as part of its
/// reordered capturing cluster.
pub(super) fn pre_register_zir_block_local_fns(
    ctx: &mut ZirLowerer<'_>,
    first_decl_id: DeclId,
    first_def_id: DefId,
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    if ctx.func_meta.contains_key(&first_def_id) || ctx.local_fn_params.contains_key(&first_def_id)
    {
        return Ok(false);
    }
    let (fns, pending_binds) = collect_zir_block_fns(ctx, first_decl_id, work);
    if fns.is_empty() {
        return Ok(false);
    }
    let (capturing, edges) = analyze_zir_block_captures(ctx, &fns, &pending_binds);
    let sccs = build_sibling_sccs(fns.len(), &edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            let span = fns[comp[0].0 as usize].span;
            return Err(ElabError::UnsupportedExpr {
                kind: "mutually recursive local function",
                span,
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
    reorder_zir_capturing_clusters(ctx, &fns, &capturing, &edges, &sccs.components, work)
}

fn collect_zir_block_fns(
    ctx: &ZirLowerer<'_>,
    first_decl_id: DeclId,
    work: &[LowerStep],
) -> (Vec<BlockLocalFn>, Vec<DefId>) {
    let mut fns = Vec::new();
    let mut pending_binds = Vec::new();
    let mut cluster_id = 0u32;
    push_decl_item(
        ctx,
        first_decl_id,
        None,
        &mut fns,
        &mut pending_binds,
        &mut cluster_id,
    );
    for (pos, step) in work.iter().enumerate().rev() {
        let LowerStep::ExecStmt(sid) = *step else {
            break;
        };
        let sspan = ctx.ast.stmt_span(sid).unwrap_or_else(Span::synthetic);
        match ctx.ast.stmt(sid) {
            Some(Stmt::Decl(raw)) => {
                let did = unwrap_annotated(ctx.ast, *raw);
                push_decl_item(
                    ctx,
                    did,
                    Some(pos),
                    &mut fns,
                    &mut pending_binds,
                    &mut cluster_id,
                );
            }
            Some(Stmt::Bind { targets, .. }) => {
                cluster_id += 1;
                collect_bind_defs(ctx, targets, sspan, &mut pending_binds);
            }
            _ => cluster_id += 1,
        }
    }
    (fns, pending_binds)
}

fn push_decl_item(
    ctx: &ZirLowerer<'_>,
    decl_id: DeclId,
    work_idx: Option<usize>,
    fns: &mut Vec<BlockLocalFn>,
    pending_binds: &mut Vec<DefId>,
    cluster_id: &mut u32,
) {
    let span = ctx.ast.decl_span(decl_id).unwrap_or_else(Span::synthetic);
    match ctx.ast.decl(decl_id) {
        Some(Decl::Function {
            name, params, body, ..
        }) => {
            if let Some(def_id) = ctx.resolved.decl_def(decl_id)
                && !ctx.func_meta.contains_key(&def_id)
            {
                fns.push(BlockLocalFn {
                    def_id,
                    name: *name,
                    params: params.clone(),
                    body: *body,
                    span,
                    cluster_id: *cluster_id,
                    work_idx,
                });
            }
        }
        Some(Decl::Bind { targets, .. }) => {
            *cluster_id += 1;
            collect_bind_defs(ctx, targets, span, pending_binds);
        }
        Some(
            Decl::TypeAlias { .. }
            | Decl::Struct { .. }
            | Decl::Signature { .. }
            | Decl::Import { .. }
            | Decl::UnitAnnot(_),
        ) => {}
        _ => *cluster_id += 1,
    }
}

fn collect_bind_defs(
    ctx: &ZirLowerer<'_>,
    targets: &[BindTarget],
    span: Span,
    out: &mut Vec<DefId>,
) {
    for target in targets {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            out.push(d);
        }
    }
}

fn analyze_zir_block_captures(
    ctx: &mut ZirLowerer<'_>,
    fns: &[BlockLocalFn],
    pending_binds: &[DefId],
) -> (Vec<bool>, Vec<Vec<usize>>) {
    let fn_index: FastHashMap<DefId, usize> =
        fns.iter().enumerate().map(|(i, f)| (f.def_id, i)).collect();
    let mut temp_keys = Vec::with_capacity(fns.len() + pending_binds.len());
    for &d in pending_binds.iter().chain(fn_index.keys()) {
        if let std::collections::hash_map::Entry::Vacant(slot) = ctx.def_values.entry(d) {
            slot.insert(ValueId(u32::MAX));
            temp_keys.push(d);
        }
    }
    let mut capturing = vec![false; fns.len()];
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
    let mut rev_edges: Vec<Vec<usize>> = vec![Vec::new(); fns.len()];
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
            }
        }
    }
    for d in temp_keys {
        ctx.def_values.remove(&d);
    }
    let mut queue: VecDeque<usize> = capturing
        .iter()
        .enumerate()
        .filter_map(|(i, &c)| c.then_some(i))
        .collect();
    while let Some(j) = queue.pop_front() {
        for &caller in &rev_edges[j] {
            if !capturing[caller] {
                capturing[caller] = true;
                queue.push_back(caller);
            }
        }
    }
    (capturing, edges)
}

fn build_sibling_sccs(count: usize, edges: &[Vec<usize>]) -> zed_ds::SccResult {
    let mut gb = DiGraphBuilder::with_nodes(count);
    for (src, dsts) in edges.iter().enumerate() {
        let s = DsNodeId(u32::try_from(src).unwrap_or(u32::MAX));
        for &dst in dsts {
            gb.add_edge(s, DsNodeId(u32::try_from(dst).unwrap_or(u32::MAX)));
        }
    }
    tarjan_scc(&gb.build())
}

fn reorder_zir_capturing_clusters(
    ctx: &mut ZirLowerer<'_>,
    fns: &[BlockLocalFn],
    capturing: &[bool],
    edges: &[Vec<usize>],
    components: &[Vec<DsNodeId>],
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let mut first_cluster_ordered: Option<Vec<usize>> = None;
    let mut lo = 0usize;
    while lo < fns.len() {
        let cid = fns[lo].cluster_id;
        let mut hi = lo + 1;
        while hi < fns.len() && fns[hi].cluster_id == cid {
            hi += 1;
        }
        let has_fwd = (lo..hi)
            .any(|i| capturing[i] && edges[i].iter().any(|&j| j > i && j < hi && capturing[j]));
        if has_fwd {
            let mut ordered = Vec::new();
            for comp in components {
                let idx = comp[0].0 as usize;
                if idx >= lo && idx < hi && capturing[idx] {
                    if expr_refs_def(
                        ctx.ast,
                        ctx.resolved,
                        ctx.typed,
                        fns[idx].body,
                        fns[idx].def_id,
                    ) {
                        return Err(ElabError::UnsupportedExpr {
                            kind: "capturing recursive local function",
                            span: fns[idx].span,
                        });
                    }
                    ordered.push(idx);
                }
            }
            if ordered.contains(&0) {
                first_cluster_ordered = Some(ordered);
            } else {
                let positions: Vec<usize> = (lo..hi)
                    .filter(|&i| capturing[i])
                    .filter_map(|i| fns[i].work_idx)
                    .collect();
                let mut reordered_steps: Vec<LowerStep> = Vec::with_capacity(ordered.len());
                for &idx in &ordered {
                    if let Some(pos) = fns[idx].work_idx {
                        let dummy = LowerStep::PopDiscard;
                        reordered_steps.push(std::mem::replace(&mut work[pos], dummy));
                    }
                }
                for (pos, step) in positions.into_iter().zip(reordered_steps) {
                    work[pos] = step;
                }
            }
        }
        lo = hi;
    }
    if let Some(ordered) = first_cluster_ordered {
        for idx in ordered.into_iter().rev() {
            let f = &fns[idx];
            let fn_fact = ctx.def_fact(f.def_id);
            work.push(LowerStep::BindLocalDef {
                def_id: f.def_id,
                name: f.name,
            });
            work.push(LowerStep::EnterLambda {
                params: f.params.clone(),
                body: f.body,
                fn_fact,
                span: f.span,
            });
        }
        return Ok(true);
    }
    Ok(false)
}

/// Tracks forward local sibling calls in `O(|body|)` per function and, when a
/// forward-referenced sibling arrives, reorders all current-block items into
/// exact dependency-first topological order (across intervening `Stmt::Bind`s
/// for lifted zero-capture siblings) and rejects mutual local cycles.
pub(super) fn reorder_kernel_local_fns(
    ctx: &mut KernelLowerer<'_>,
    def_id: DefId,
    params: &[Param],
    body: ExprId,
    span: Span,
    items: &mut [KBlockItem],
    stmt_chunks: &mut [Vec<KStep>],
) -> Result<(), ElabError> {
    record_kernel_forward_refs(ctx, def_id, params, body);
    if !ctx.local_fwd_targets.remove(&def_id) || items.len() < 2 {
        return Ok(());
    }
    let n = items.len();
    let by_def = index_kernel_block_defs(ctx, items);
    let edges = build_kernel_block_edges(ctx, items, stmt_chunks, &by_def);
    let sccs = build_sibling_sccs(n, &edges);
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
    let mut old_chunks: Vec<Vec<KStep>> = stmt_chunks.iter_mut().map(std::mem::take).collect();
    for (dst, comp) in sccs.components.iter().enumerate() {
        let src = comp[0].0 as usize;
        if let Some(it) = old_items[src].take() {
            items[dst] = it;
        }
        stmt_chunks[dst] = std::mem::take(&mut old_chunks[src]);
    }
    let _ = def_sym(def_id);
    Ok(())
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
                collect_expr_def_refs(ctx, info.body, &mut refs);
                for p in &info.params {
                    if let Some(de) = p.default {
                        collect_expr_def_refs(ctx, de, &mut refs);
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
                    collect_expr_def_refs(ctx, eid, &mut refs);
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
    collect_expr_def_refs(ctx, body, &mut refs);
    for p in params {
        if let Some(de) = p.default {
            collect_expr_def_refs(ctx, de, &mut refs);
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

fn collect_expr_def_refs(ctx: &KernelLowerer<'_>, root: ExprId, out: &mut FastHashSet<DefId>) {
    walk_expr_preorder(ctx.ast, root, |eid| {
        if let Some(Resolution::Single(d)) = ctx.resolved.expr_resolution(eid) {
            out.insert(*d);
        }
        if let Some(d) = ctx.typed.selected_call(eid) {
            out.insert(d);
        }
        if let Some(hs) = ctx.typed.interp_holes(eid) {
            for h in hs {
                if let Some(d) = h.callee {
                    out.insert(d);
                }
            }
        }
        true
    });
}
