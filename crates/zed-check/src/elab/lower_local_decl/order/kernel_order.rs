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
    MSG_MUTUAL_LOCAL, MSG_STMT_FN_CYCLE, build_sibling_sccs, collect_expr_def_refs_with_defaults,
};
use crate::elab::kernel_bridge::{KernelLowerer, def_sym};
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
        if comp.len() >= 2 {
            return Err(kernel_cycle_error(ctx, items, item_ranges, comp, span));
        }
    }
    let mut old_items: Vec<Option<KBlockItem>> = items.drain(..).map(Some).collect();
    let mut old_chunks: Vec<Vec<KStep>> = stmt_chunks.iter_mut().map(std::mem::take).collect();
    stmt_chunks.clear();
    for comp in &sccs.components {
        let src = comp[0].0 as usize;
        let (lo, hi) = item_ranges[src];
        for slot in &mut old_items[lo..hi] {
            if let Some(it) = slot.take() {
                items.push(it);
            }
        }
        stmt_chunks.push(std::mem::take(&mut old_chunks[src]));
    }
    Ok(())
}

fn kernel_cycle_error(
    ctx: &KernelLowerer<'_>,
    items: &[KBlockItem],
    item_ranges: &[(usize, usize)],
    comp: &[DsNodeId],
    block_span: Span,
) -> ElabError {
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
    ElabError::UnsupportedExpr {
        kind: if has_stmt {
            MSG_STMT_FN_CYCLE
        } else {
            MSG_MUTUAL_LOCAL
        },
        span: err_span.unwrap_or(block_span),
    }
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
            vals.push(ctx.arena.alloc_spanned(Term::Var(def_sym(sel_def)), span));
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
    let mut prev_stmt: Option<usize> = None;
    for (i, &(lo, hi)) in item_ranges.iter().enumerate() {
        refs.clear();
        let fn_def = (hi == lo + 1)
            .then(|| match items[lo] {
                KBlockItem::BindDef { sym, .. } if sym.0 & 0x8000_0000 != 0 => {
                    let d = DefId(sym.0 & 0x7FFF_FFFF);
                    ctx.func_infos.contains_key(&d).then_some(d)
                }
                _ => None,
            })
            .flatten();
        if let Some(d) = fn_def {
            if let Some(info) = ctx.func_infos.get(&d) {
                collect_expr_def_refs_with_defaults(
                    ctx.ast,
                    ctx.resolved,
                    ctx.typed,
                    info.body,
                    &|callee| ctx.func_infos.get(&callee).map(|fi| fi.params.as_slice()),
                    &mut refs,
                );
            }
        } else {
            if let Some(prev) = prev_stmt {
                edges[i].push(prev);
            }
            prev_stmt = Some(i);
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
            if let Some(&j) = by_def.get(&target)
                && j != i
            {
                edges[i].push(j);
            }
        }
    }
    edges
}
