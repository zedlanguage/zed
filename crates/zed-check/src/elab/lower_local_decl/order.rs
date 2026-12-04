//! Block-local function zero-capture lifting, intra-block sibling dependency
//! analysis, and callee-first topological ordering for [`ZirLowerer`] and
//! [`KernelLowerer`].

mod kernel_order;

pub(super) use self::kernel_order::reorder_kernel_local_fns;
pub(crate) use self::kernel_order::{enter_kblock_ordered, eval_kpun_arg};

use std::collections::VecDeque;

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, ExprId, Param, Stmt, StmtId};
use zed_zir::ValueId;

use self::kernel_order::{build_sibling_sccs, collect_expr_def_refs};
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
        stmt_id: Option<StmtId>,
    },
    Stmt {
        stmt_id: StmtId,
        bind_defs: Vec<DefId>,
    },
}

/// Scans same-block statements once when the first local function is reached:
/// lifts all provably zero-capture local functions into `ctx.func_meta`,
/// rejects mutual-recursion cycles cleanly, and topologically orders capturing
/// forward declarations across any unrelated intervening statements in `O(V + E)`.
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
    let (base, items, fns, pending_binds) = collect_zir_block_items(ctx, first_decl_id, work);
    if fns.is_empty() {
        return Ok(false);
    }
    let (capturing, fn_edges, fn_bind_deps) = analyze_zir_block_captures(ctx, &fns, &pending_binds);
    let sccs = build_sibling_sccs(fns.len(), &fn_edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            return Err(ElabError::UnsupportedExpr {
                kind: "mutually recursive local function",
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
    let has_fwd =
        (0..fns.len()).any(|i| capturing[i] && fn_edges[i].iter().any(|&j| j > i && capturing[j]));
    if !has_fwd {
        return Ok(false);
    }
    reorder_zir_block_items(
        ctx,
        base,
        &items,
        &fns,
        &capturing,
        &fn_edges,
        &fn_bind_deps,
        work,
    )
}

type ZirBlockItems = (
    usize,
    Vec<ZirBlockItem>,
    Vec<BlockLocalFn>,
    Vec<(SymId, DefId)>,
);

fn collect_zir_block_items(
    ctx: &ZirLowerer<'_>,
    first_decl_id: DeclId,
    work: &[LowerStep],
) -> ZirBlockItems {
    let (mut items, mut fns, mut pending_binds) = (Vec::new(), Vec::new(), Vec::new());
    push_zir_decl(
        ctx,
        first_decl_id,
        None,
        &mut items,
        &mut fns,
        &mut pending_binds,
    );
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
                push_zir_decl(
                    ctx,
                    did,
                    Some(sid),
                    &mut items,
                    &mut fns,
                    &mut pending_binds,
                );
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
    stmt_id: Option<StmtId>,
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
            if let Some(sid) = stmt_id {
                items.push(ZirBlockItem::Stmt {
                    stmt_id: sid,
                    bind_defs: bdefs,
                });
            }
        }
        _ => {
            if let Some(sid) = stmt_id {
                items.push(ZirBlockItem::Stmt {
                    stmt_id: sid,
                    bind_defs: Vec::new(),
                });
            }
        }
    }
}

fn collect_bind_defs(
    ctx: &ZirLowerer<'_>,
    targets: &[BindTarget],
    span: Span,
    out_defs: &mut Vec<DefId>,
    pending: &mut Vec<(SymId, DefId)>,
) {
    for target in targets {
        if let BindTarget::Name(sym) = *target
            && let Some(&d) = ctx.binder_defs.get(&(sym, span))
        {
            out_defs.push(d);
            pending.push((sym, d));
        }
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

fn propagate_capturing_flags(capturing: &mut [bool], rev_edges: &[Vec<usize>]) {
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
}

#[expect(
    clippy::too_many_arguments,
    reason = "block-wide ZIR reordering combines collected items, local fns, capture flags, edges, bind deps, and work stack"
)]
fn reorder_zir_block_items(
    ctx: &ZirLowerer<'_>,
    base: usize,
    items: &[ZirBlockItem],
    fns: &[BlockLocalFn],
    capturing: &[bool],
    fn_edges: &[Vec<usize>],
    fn_bind_deps: &[Vec<DefId>],
    work: &mut Vec<LowerStep>,
) -> Result<bool, ElabError> {
    let mut by_def: FastHashMap<DefId, usize> = FastHashMap::default();
    for (idx, item) in items.iter().enumerate() {
        match item {
            ZirBlockItem::LocalFn { fn_idx, .. } if capturing[*fn_idx] => {
                by_def.insert(fns[*fn_idx].def_id, idx);
            }
            ZirBlockItem::Stmt { bind_defs, .. } => {
                for &d in bind_defs {
                    by_def.insert(d, idx);
                }
            }
            ZirBlockItem::LocalFn { .. } => {}
        }
    }
    let edges = build_zir_block_edges(ctx, items, fns, capturing, fn_edges, fn_bind_deps, &by_def);
    let sccs = build_sibling_sccs(items.len(), &edges);
    for comp in &sccs.components {
        if comp.len() >= 2 {
            return Err(ElabError::UnsupportedExpr {
                kind: "mutually recursive local function",
                span: fns[0].span,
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
    Ok(push_reordered_zir_steps(
        ctx, items, fns, capturing, &sccs, work,
    ))
}

fn push_reordered_zir_steps(
    ctx: &ZirLowerer<'_>,
    items: &[ZirBlockItem],
    fns: &[BlockLocalFn],
    capturing: &[bool],
    sccs: &zed_ds::SccResult,
    work: &mut Vec<LowerStep>,
) -> bool {
    let mut first_scheduled = false;
    for comp in sccs.components.iter().rev() {
        let item_idx = comp[0].0 as usize;
        match &items[item_idx] {
            ZirBlockItem::LocalFn {
                fn_idx,
                stmt_id: None,
            } if capturing[*fn_idx] => {
                let f = &fns[*fn_idx];
                work.push(LowerStep::BindLocalDef {
                    def_id: f.def_id,
                    name: f.name,
                });
                work.push(LowerStep::EnterLambda {
                    params: f.params.clone(),
                    body: f.body,
                    fn_fact: ctx.def_fact(f.def_id),
                    span: f.span,
                });
                first_scheduled = true;
            }
            ZirBlockItem::LocalFn {
                stmt_id: Some(sid), ..
            }
            | ZirBlockItem::Stmt { stmt_id: sid, .. } => work.push(LowerStep::ExecStmt(*sid)),
            ZirBlockItem::LocalFn { stmt_id: None, .. } => {}
        }
    }
    first_scheduled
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
                    collect_expr_def_refs(ctx.ast, ctx.resolved, ctx.typed, rhs, &mut refs);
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

fn stmt_rhs_expr(ast: &AstArena, sid: StmtId) -> Option<ExprId> {
    match ast.stmt(sid)? {
        Stmt::Bind { value, .. } | Stmt::Expr(value) | Stmt::Push { value, .. } => Some(*value),
        Stmt::Decl(raw) => match ast.decl(unwrap_annotated(ast, *raw))? {
            Decl::Bind { value, .. } | Decl::Expr(value) | Decl::Push { value, .. } => Some(*value),
            _ => None,
        },
        _ => None,
    }
}
