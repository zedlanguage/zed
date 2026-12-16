//! Iterative ZIR lowering for grouped functional `with` record updates (`R2-01`).

use zed_ds::DenseMap;
use zed_intern::{Interner, SymId};
use zed_resolve::{DefId, ResolvedUnit};
use zed_span::Span;
use zed_syntax::ast::{AstArena, DeclId, ExprId, FieldUpdate};
use zed_types::TypeId;
use zed_zir::{EdgeFact, FuncId, PrimOp, ValueId, ZirModule, ZirType};

use crate::elab::ElabError;
use crate::elab::lower_expr_decl::{lower_registered_decls_filtered, register_top_decls_filtered};
use crate::elab::lower_expr_step::{LowerStep, ZirLowerer, drain_vals, pop_val};
use crate::elab::lower_ty::{lower_type_to_edge_fact, readonly_record_field_type};
use crate::elab::reach::{ElabReachRoots, compute_live_top_decls};
use crate::env::TypedUnit;
use crate::ports_consume::{must_consume_site_tag, parse_must_consume_facet, unwrap_facet_chain};
use crate::record::WithNode;
use crate::record_ctor::build_with_tree;

struct WithFrame<'a> {
    cur_val: ValueId,
    cur_ty: Option<TypeId>,
    nodes: &'a [(SymId, WithNode)],
    next_idx: usize,
    parent_field: Option<SymId>,
}

pub(crate) fn finish_with(
    ctx: &mut ZirLowerer<'_>,
    base_expr: ExprId,
    updates: &[FieldUpdate],
    fact: EdgeFact,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let rhs_vals = drain_vals(vals, updates.len());
    let base_val = pop_val(vals);
    let tree = build_with_tree(updates, ctx.interner).unwrap_or_default();
    let mut frames = vec![WithFrame {
        cur_val: base_val,
        cur_ty: ctx.typed.expr_type(base_expr),
        nodes: &tree,
        next_idx: 0,
        parent_field: None,
    }];

    let out_val = loop {
        let last = frames.len() - 1;
        let top = &mut frames[last];
        if top.next_idx < top.nodes.len() {
            let (fname, node) = &top.nodes[top.next_idx];
            top.next_idx += 1;
            let is_final_root = frames.len() == 1 && top.next_idx == top.nodes.len();
            if let Some(child) = step_with_node(
                ctx,
                top,
                (*fname, node),
                &rhs_vals,
                is_final_root,
                &fact,
                span,
            ) {
                frames.push(child);
            }
            continue;
        }
        let Some(done) = frames.pop() else {
            break base_val;
        };
        let Some(pfield) = done.parent_field else {
            break done.cur_val;
        };
        let is_final_root = frames.len() == 1 && frames[0].next_idx == frames[0].nodes.len();
        if let Some(parent) = frames.last_mut() {
            let step_fact = if is_final_root {
                fact.clone()
            } else {
                intermediate_record_fact(ctx, parent.cur_val, pfield, done.cur_val)
            };
            parent.cur_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordWith(pfield),
                &[parent.cur_val, done.cur_val],
                step_fact,
                span,
            );
        }
    };

    vals.push(out_val);
    Ok(())
}

/// Preserves an intermediate `RecordWith` value's `ZirType::Record` edge fact
/// only when `cur_val` already carries a concrete `ZirType::Record` whose
/// `fname` slot has the exact same `ZirType` as `rhs_val`.
///
/// This inductively preserves `AggregateOwnershipLayout` (slot counts, field
/// masks, and `full_mask`) across every hop of a multi-field `RecordWith`
/// chain so residual-shell dismantling verification matches `base` identically,
/// while still surfacing flat-struct record facts to downstream SLP planning.
fn intermediate_record_fact(
    ctx: &ZirLowerer<'_>,
    cur_val: ValueId,
    fname: SymId,
    rhs_val: ValueId,
) -> EdgeFact {
    let module = ctx.builder.module();
    let Some(ZirType::Record(fields)) = module.edge_fact(cur_val).map(|f| &f.ty) else {
        return EdgeFact::unknown();
    };
    let Some(rhs_ty) = module.edge_fact(rhs_val).map(|f| &f.ty) else {
        return EdgeFact::unknown();
    };
    if fields.iter().any(|(s, t)| *s == fname && t == rhs_ty) {
        EdgeFact::typed(ZirType::Record(fields.clone()))
    } else {
        EdgeFact::unknown()
    }
}

fn step_with_node<'a>(
    ctx: &mut ZirLowerer<'_>,
    top: &mut WithFrame<'a>,
    entry: (SymId, &'a WithNode),
    rhs_vals: &[ValueId],
    is_final_root: bool,
    fact: &EdgeFact,
    span: Span,
) -> Option<WithFrame<'a>> {
    let (fname, node) = entry;
    match node {
        WithNode::Leaf { val_idx, .. } => {
            let rhs_v = rhs_vals.get(*val_idx).copied().unwrap_or(ValueId(0));
            let step_fact = if is_final_root {
                fact.clone()
            } else {
                intermediate_record_fact(ctx, top.cur_val, fname, rhs_v)
            };
            top.cur_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordWith(fname),
                &[top.cur_val, rhs_v],
                step_fact,
                span,
            );
            None
        }
        WithNode::Branch { children, .. } => {
            let sub_ty = top
                .cur_ty
                .and_then(|t| readonly_record_field_type(&ctx.typed.arena, t, fname));
            let sub_fact = sub_ty.map_or_else(EdgeFact::unknown, |t| {
                lower_type_to_edge_fact(&ctx.typed.arena, t)
            });
            let sub_val = ctx.emit_prim(
                ctx.cur_region,
                PrimOp::RecordGet(fname),
                &[top.cur_val],
                sub_fact,
                span,
            );
            Some(WithFrame {
                cur_val: sub_val,
                cur_ty: sub_ty,
                nodes: children,
                next_idx: 0,
                parent_field: Some(fname),
            })
        }
    }
}

/// Lowered ZIR module, function map, and per-site `mustConsume` value seeds.
pub(crate) type LoweredZirWithSeeds = (ZirModule, DenseMap<DefId, FuncId>, Vec<(ValueId, SymId)>);

/// Lowers a typechecked compilation unit into a canonical RVSDG [`ZirModule`],
/// returning `(module, def_id_to_func_id, must_consume_seeds)` where each seed
/// pairs a linear resource [`ValueId`] with its per-site synthetic tag (`F-11`).
///
/// Unreachable private declarations and dead-branch-only callees are skipped
/// during IR generation under [`ElabReachRoots::EntryAndExported`].
pub(crate) fn lower_unit_to_zir_with_seeds(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<LoweredZirWithSeeds, ElabError> {
    lower_unit_to_zir_with_seeds_and_roots(
        ast,
        top_decls,
        resolved,
        typed,
        &ElabReachRoots::EntryAndExported,
        interner,
    )
}

/// Lowers a typechecked compilation unit into a canonical RVSDG [`ZirModule`],
/// returning `(module, def_id_to_func_id)`.
pub fn lower_unit_to_zir(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<(ZirModule, DenseMap<DefId, FuncId>), ElabError> {
    let (module, func_ids, _) =
        lower_unit_to_zir_with_seeds(ast, top_decls, resolved, typed, interner)?;
    Ok((module, func_ids))
}

/// Lowers a typechecked compilation unit into a canonical RVSDG [`ZirModule`]
/// filtering top-level callables against `roots` before ZIR emission.
pub(crate) fn lower_unit_to_zir_with_seeds_and_roots(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    roots: &ElabReachRoots,
    interner: &Interner,
) -> Result<LoweredZirWithSeeds, ElabError> {
    let reach = compute_live_top_decls(ast, top_decls, resolved, typed, interner, roots);
    let live_filter = (!reach.kept_all_fallback).then_some(&reach.live_defs);
    let mut ctx = ZirLowerer::new(ast, resolved, typed, interner);
    register_top_decls_filtered(&mut ctx, top_decls, live_filter)?;
    crate::elab::lower_ffi::register_ffi_decls_and_exports(&mut ctx, top_decls, live_filter)?;
    lower_registered_decls_filtered(&mut ctx, top_decls, live_filter)?;
    crate::elab::lower_ad::lower_pending_ad_inline_lambdas(&mut ctx)?;
    ctx.take_err()?;
    let pending_ad = std::mem::take(&mut ctx.pending_ad.entries);
    let seeds = std::mem::take(&mut ctx.must_consume_seeds);
    let (mut module, func_ids) = ctx.finish();
    crate::elab::lower_ad_fin::finalize_pending_ad_sites(
        &mut module,
        &pending_ad,
        typed.linalg_ad.not_diff_sym,
        interner,
    )?;
    Ok((module, func_ids, seeds))
}

fn unwrap_must_consume_facet(
    ast: &AstArena,
    eid: ExprId,
    interner: &Interner,
) -> Option<(SymId, ExprId)> {
    let tag = must_consume_site_tag(eid);
    let Ok(Some(decl)) = parse_must_consume_facet(ast, eid, tag, interner) else {
        return None;
    };
    let mut ignored = Vec::new();
    let base = unwrap_facet_chain(ast, eid, &mut ignored);
    Some((decl.resource_tag, base))
}

pub(crate) fn enter_must_consume_expr(
    ctx: &ZirLowerer<'_>,
    eid: ExprId,
    span: Span,
    work: &mut Vec<LowerStep>,
) -> Result<(), ElabError> {
    if let Some((tag, base)) = unwrap_must_consume_facet(ctx.ast, eid, ctx.interner) {
        work.push(LowerStep::FinishMustConsume(tag, span));
        work.push(LowerStep::EnterExpr(base));
        return Ok(());
    }
    if let Some(zed_syntax::ast::Expr::WithFacet { base, facet, .. }) = ctx.ast.expr(eid)
        && (matches!(
            ctx.interner.resolve(*facet),
            Some(
                "units"
                    | "assumedUnits"
                    | "names"
                    | "order"
                    | "taint"
                    | "secret"
                    | "inexact"
                    | "precision"
                    | "approx"
                    | "layout"
                    | "nonblocking"
                    | "store"
                    | "commit"
                    | "commitMode"
                    | "check"
            )
        ) || ctx.typed.user_facets.contains(facet))
    {
        work.push(LowerStep::EnterExpr(*base));
        return Ok(());
    }
    Err(ElabError::UnsupportedExpr {
        kind: "non-R1 expression",
        span,
    })
}

pub(crate) fn finish_must_consume(
    ctx: &mut ZirLowerer<'_>,
    tag: SymId,
    span: Span,
    vals: &mut Vec<ValueId>,
) -> Result<(), ElabError> {
    let inner = pop_val(vals);
    let inner_fact = ctx
        .builder
        .module()
        .edge_fact(inner)
        .cloned()
        .unwrap_or_else(EdgeFact::unknown);
    let tup = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::TupleMake,
        &[inner],
        EdgeFact::typed(ZirType::Tuple(vec![inner_fact.ty.clone()])),
        span,
    );
    let tagged = ctx.emit_prim(
        ctx.cur_region,
        PrimOp::TupleGet(0),
        &[tup],
        inner_fact,
        span,
    );
    if ctx
        .must_consume_seeds
        .last()
        .is_some_and(|&(v, _)| v == inner)
    {
        let _ = ctx.must_consume_seeds.pop();
    }
    ctx.must_consume_seeds.push((tagged, tag));
    vals.push(tagged);
    Ok(())
}
