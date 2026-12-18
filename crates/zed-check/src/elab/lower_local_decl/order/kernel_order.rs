//! Single-pass `O(V + E)` intra-block local-function ordering and punned
//! argument evaluation for [`KernelLowerer`].

use zed_ds::NodeId as DsNodeId;
use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_kernel::{Term, TermId};
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{BindTarget, CallArg, ExprId};

use super::def_refs::{
    MSG_STMT_FN_CYCLE, build_sibling_sccs, collect_expr_def_refs_with_defaults,
    expr_has_causal_effect,
};
use crate::elab::kernel_bridge::KernelLowerer;
use crate::elab::kernel_bridge_flow::eval_karg;
use crate::elab::kernel_bridge_step::{KBlockItem, KStep};
use crate::elab::{ArgSource, ElabError};
use crate::infer_step::PunSite;

/// Performs one `O(V + E)` dependency-first topological ordering pass directly
/// over a kernel block's `items` and grouped `stmt_chunks` before flattening
/// onto the lowering work stack.
pub(crate) fn order_kblock_chunks(
    ctx: &KernelLowerer<'_>,
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
    item_ranges: &[(usize, usize)],
    span: Span,
) -> Result<(), ElabError> {
    if stmt_chunks.len() < 2 || stmt_chunks.len() != item_ranges.len() {
        return Ok(());
    }
    let has_local_fn = items.iter().any(|it| {
        matches!(
            it,
            KBlockItem::BindDef { sym, .. }
                if sym.0 & 0x8000_0000 != 0
                    && ctx.func_infos.contains_key(&DefId(sym.0 & 0x7FFF_FFFF))
        )
    });
    if !has_local_fn {
        return Ok(());
    }
    let by_def = index_kernel_block_defs(ctx, items, item_ranges);
    let edges = build_kernel_block_edges(ctx, items, stmt_chunks, item_ranges, &by_def);
    let has_fwd = edges
        .iter()
        .enumerate()
        .any(|(i, es)| es.iter().any(|&j| j > i));
    if !has_fwd {
        return Ok(());
    }
    let sccs = build_sibling_sccs(stmt_chunks.len(), &edges);
    for comp in &sccs.components {
        if comp.len() >= 2
            && let Some(err) = kernel_stmt_cycle_error(ctx, items, item_ranges, comp, span)
        {
            return Err(err);
        }
    }
    let mut old_items: Vec<Option<KBlockItem>> = items.drain(..).map(Some).collect();
    let mut old_chunks: Vec<Vec<KStep>> = stmt_chunks.iter_mut().map(std::mem::take).collect();
    stmt_chunks.clear();
    for comp in &sccs.components {
        if comp.len() == 1 {
            let src = comp[0].0 as usize;
            let (lo, hi) = item_ranges[src];
            for slot in &mut old_items[lo..hi] {
                if let Some(it) = slot.take() {
                    items.push(it);
                }
            }
            stmt_chunks.push(std::mem::take(&mut old_chunks[src]));
        } else {
            emit_kmutual_fn_scc(
                ctx,
                comp,
                item_ranges,
                &mut old_items,
                items,
                stmt_chunks,
                span,
            );
        }
    }
    Ok(())
}

fn emit_kmutual_fn_scc(
    ctx: &KernelLowerer<'_>,
    comp: &[DsNodeId],
    item_ranges: &[(usize, usize)],
    old_items: &mut [Option<KBlockItem>],
    items: &mut Vec<KBlockItem>,
    stmt_chunks: &mut Vec<Vec<KStep>>,
    block_span: Span,
) {
    let mut nodes: Vec<usize> = comp.iter().map(|n| n.0 as usize).collect();
    nodes.sort_unstable();
    let mut members = Vec::with_capacity(nodes.len());
    for src in nodes {
        let (lo, _) = item_ranges[src];
        if let Some(item @ KBlockItem::BindDef { sym, span }) = old_items[lo].take() {
            let def_id = DefId(sym.0 & 0x7FFF_FFFF);
            if let Some(info) = ctx.func_infos.get(&def_id) {
                members.push((
                    sym,
                    span,
                    info.name,
                    info.params.clone(),
                    info.body,
                    info.is_method,
                ));
                items.push(item);
            }
        }
    }
    let k = members.len();
    if k == 0 {
        return;
    }
    // Chunk 0 (executes first in forward order): bind all surface names, build all k
    // raw lambdas, and pack into `Term::Tuple([lam_0, ..., lam_{k-1}])` for `wrap_kdef_let`.
    let mut chunk0 = Vec::with_capacity(k * 2 + 4);
    chunk0.push(KStep::PopNonTail);
    chunk0.push(KStep::FinishTuple {
        count: k,
        span: block_span,
    });
    for &(_, span, _, ref params, body, is_method) in members.iter().rev() {
        chunk0.push(KStep::EnterKLambda {
            params: params.clone(),
            body,
            self_rec_sym: None,
            is_method,
            span,
        });
    }
    chunk0.push(KStep::PushNonTail);
    for &(sym, _, name, _, _, _) in members.iter().rev() {
        chunk0.push(KStep::BindLocalSym { name, synth: sym });
    }
    stmt_chunks.push(chunk0);
    for &(_, span, _, _, _, _) in members.iter().skip(1) {
        stmt_chunks.push(vec![KStep::FinishTuple { count: 0, span }]);
    }
}

fn kernel_stmt_cycle_error(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    item_ranges: &[(usize, usize)],
    comp: &[DsNodeId],
    block_span: Span,
) -> Option<ElabError> {
    let mut has_stmt = false;
    let mut err_span: Option<Span> = None;
    for &node in comp {
        let idx = node.0 as usize;
        let (lo, hi) = item_ranges[idx];
        let is_local_fn = hi == lo + 1
            && matches!(
                items[lo],
                KBlockItem::BindDef { sym, .. }
                    if sym.0 & 0x8000_0000 != 0
                        && ctx.func_infos.contains_key(&DefId(sym.0 & 0x7FFF_FFFF))
            );
        if !is_local_fn {
            has_stmt = true;
        } else if err_span.is_none()
            && let KBlockItem::BindDef { span, .. } = items[lo]
        {
            err_span = Some(span);
        }
    }
    has_stmt.then_some(ElabError::UnsupportedExpr {
        kind: MSG_STMT_FN_CYCLE,
        span: err_span.unwrap_or(block_span),
    })
}

/// Evaluates a punned argument/field in [`KernelLowerer`], consulting
/// `TypedUnit::selected_pun_entry` keyed by [`PunSite`] and failing closed on
/// multi-arm overloads.
pub(crate) fn eval_kpun_arg(
    ctx: &mut KernelLowerer<'_>,
    sym: SymId,
    span: Span,
    site: Option<PunSite>,
    work: &mut Vec<KStep>,
    vals: &mut Vec<TermId>,
) -> Result<(), ElabError> {
    match site.and_then(|st| ctx.typed.selected_pun_entry(st)) {
        Some(Some(sel_def)) if !ctx.overload_alias_defs.contains(&sel_def) => {
            let arity = site
                .and_then(|st| ctx.typed.rec_summary.selected_pun_arities.get(&st).copied())
                .map(|a| a as usize);
            let term = crate::elab::lower_overload_val::eta_wrap_kfunc(ctx, sel_def, arity, span)?;
            vals.push(term);
            Ok(())
        }
        Some(_) => Err(ElabError::UnsupportedExpr {
            kind: "multi-arm overload value",
            span,
        }),
        None => eval_karg(ctx, ArgSource::Pun { sym, span, site }, work, vals),
    }
}

/// Builds raw positional/punned [`ArgSource`] items tagged with exact [`PunSite`]s.
pub(crate) fn raw_karg_sources(
    call_id: ExprId,
    arg_offset: usize,
    args: &[CallArg],
) -> Vec<ArgSource> {
    args.iter()
        .enumerate()
        .filter_map(|(idx, a)| {
            if let Some(e) = a.value {
                Some(ArgSource::Expr(e))
            } else {
                a.label.map(|sym| ArgSource::Pun {
                    sym,
                    span: a.span,
                    site: Some(PunSite::CallArg(
                        call_id,
                        u32::try_from(idx + arg_offset).unwrap_or(u32::MAX),
                    )),
                })
            }
        })
        .collect()
}

fn index_kernel_block_defs(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    item_ranges: &[(usize, usize)],
) -> FastHashMap<DefId, usize> {
    let mut by_def: FastHashMap<DefId, usize> = FastHashMap::default();
    for (group_idx, &(lo, hi)) in item_ranges.iter().enumerate() {
        for item in &items[lo..hi] {
            match item {
                KBlockItem::BindDef { sym, .. } if sym.0 & 0x8000_0000 != 0 => {
                    by_def.insert(DefId(sym.0 & 0x7FFF_FFFF), group_idx);
                }
                KBlockItem::Bind { targets, span }
                | KBlockItem::BindGuard { targets, span, .. } => {
                    for target in targets {
                        if let BindTarget::Name(sym) = *target
                            && let Some(&d) = ctx.binder_defs.get(&(sym, *span))
                        {
                            by_def.insert(d, group_idx);
                        }
                    }
                }
                _ => {}
            }
        }
    }
    by_def
}

fn build_kernel_block_edges(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    stmt_chunks: &[Vec<KStep>],
    item_ranges: &[(usize, usize)],
    by_def: &FastHashMap<DefId, usize>,
) -> Vec<Vec<usize>> {
    let mut edges: Vec<Vec<usize>> = vec![Vec::new(); item_ranges.len()];
    let mut refs = FastHashSet::default();
    let mut prev_barrier: Option<usize> = None;
    let mut last_indexed: FastHashMap<SymId, usize> = FastHashMap::default();
    let (final_indexed, def_family) = collect_kernel_indexed_families(ctx, items, item_ranges);
    for (i, &(lo, hi)) in item_ranges.iter().enumerate() {
        refs.clear();
        let bind_def = single_bind_def(items, lo, hi);
        let mut cur_fam: Option<SymId> = None;
        if let Some(d) = bind_def
            && let Some(info) = ctx.func_infos.get(&d)
        {
            collect_expr_def_refs_with_defaults(
                ctx.ast,
                ctx.resolved,
                ctx.typed,
                info.body,
                &|callee| ctx.func_infos.get(&callee).map(|fi| fi.params.as_slice()),
                &mut refs,
            );
        } else if let Some(d) = bind_def
            && let Some(&term_id) = ctx.def_terms.get(d)
        {
            if let Some(info) = ctx.resolved.defs.get(d) {
                cur_fam = Some(info.name);
                if let Some(prev_idx) = last_indexed.insert(info.name, i) {
                    edges[i].push(prev_idx);
                }
            }
            collect_kterm_def_refs(ctx, term_id, &mut refs);
        } else {
            if kchunk_is_barrier(ctx, &items[lo..hi], &stmt_chunks[i]) {
                if let Some(prev) = prev_barrier {
                    edges[i].push(prev);
                }
                prev_barrier = Some(i);
            }
            for step in &stmt_chunks[i] {
                if let KStep::EnterExpr(eid) = *step {
                    collect_expr_def_refs_with_defaults(
                        ctx.ast,
                        ctx.resolved,
                        ctx.typed,
                        eid,
                        &|callee| ctx.func_infos.get(&callee).map(|fi| fi.params.as_slice()),
                        &mut refs,
                    );
                }
            }
        }
        for &target in &refs {
            let resolved_idx = if let Some(&fam) = def_family.get(&target) {
                (cur_fam != Some(fam))
                    .then(|| final_indexed.get(&fam).copied())
                    .flatten()
            } else {
                by_def.get(&target).copied()
            };
            if let Some(j) = resolved_idx
                && j != i
            {
                edges[i].push(j);
            }
        }
    }
    edges
}

fn single_bind_def(items: &[KBlockItem], lo: usize, hi: usize) -> Option<DefId> {
    if hi == lo + 1
        && let KBlockItem::BindDef { sym, .. } = items[lo]
        && sym.0 & 0x8000_0000 != 0
    {
        return Some(DefId(sym.0 & 0x7FFF_FFFF));
    }
    None
}

fn collect_kernel_indexed_families(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    item_ranges: &[(usize, usize)],
) -> (FastHashMap<SymId, usize>, FastHashMap<DefId, SymId>) {
    let (mut final_idx, mut def_fam) = (FastHashMap::default(), FastHashMap::default());
    for (i, &(lo, hi)) in item_ranges.iter().enumerate() {
        if let Some(d) = single_bind_def(items, lo, hi)
            && !ctx.func_infos.contains_key(&d)
            && ctx.def_terms.get(d).is_some()
            && let Some(info) = ctx.resolved.defs.get(d)
        {
            final_idx.insert(info.name, i);
            def_fam.insert(d, info.name);
        }
    }
    (final_idx, def_fam)
}

fn kchunk_is_barrier(ctx: &KernelLowerer<'_>, items: &[KBlockItem], chunk: &[KStep]) -> bool {
    items.iter().any(|it| {
        matches!(
            it,
            KBlockItem::DiscardGuard { .. }
                | KBlockItem::Return { .. }
                | KBlockItem::BindGuard { .. }
        )
    }) || chunk.iter().any(|step| {
        matches!(step, KStep::EnterExpr(eid)
            if expr_has_causal_effect(ctx.ast, ctx.resolved, ctx.typed, *eid))
    })
}

fn collect_kterm_def_refs(ctx: &KernelLowerer<'_>, root: TermId, refs: &mut FastHashSet<DefId>) {
    let mut stack = vec![root];
    while let Some(tid) = stack.pop() {
        match ctx.arena.get(tid) {
            Some(Term::Var(sym)) if sym.0 & 0x8000_0000 != 0 => {
                refs.insert(DefId(sym.0 & 0x7FFF_FFFF));
            }
            Some(
                Term::Let {
                    value: a, body: b, ..
                }
                | Term::Else {
                    expr: a,
                    fallback: b,
                    ..
                },
            ) => {
                stack.push(*a);
                stack.push(*b);
            }
            Some(Term::Lambda { body: a, .. } | Term::Field { target: a, .. }) => stack.push(*a),
            Some(Term::App { callee, args }) => {
                stack.push(*callee);
                stack.extend(args.iter().copied());
            }
            Some(
                Term::Prim { args: xs, .. }
                | Term::Tuple(xs)
                | Term::Atom { payload: xs, .. }
                | Term::KeyPath(xs)
                | Term::ParBool { operands: xs, .. },
            ) => stack.extend(xs.iter().copied()),
            Some(Term::If {
                cond,
                then_br,
                else_br,
            }) => {
                stack.push(*cond);
                stack.push(*then_br);
                stack.push(*else_br);
            }
            _ => {}
        }
    }
}
