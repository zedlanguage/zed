//! 1D and multi-dimensional boundary coverage and self-read extraction helpers
//! backing [`super::indexed_check`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId, IndexKey, RangeKind};

use crate::env::{FnSig, ParamSig, TypeEnv, TypedUnit};
use crate::gen_check::boundary::{
    Boundary1D, BoundaryCoverageResult, BoundaryReadReason, MultiDimBoundary, MultiDimObligation,
    MultiDimRead, SelfRead1D, check_1d_boundary_collisions, check_1d_boundary_coverage,
    check_multi_dim_boundaries,
};
use crate::gen_check::boundary_expr::{
    RelativeOffset, classify_relative_offset, extract_const_i64, extract_index_key_const_interval,
    extract_index_key_start_const, push_expr_children,
};
use crate::gen_check::state::IndexedDefState;
use crate::gen_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_UNBOUNDED_LOOKBACK,
    emit_gen_error,
};
use crate::infer::CheckInputs;

/// Checks 1D (`O((R + B) log B)`) or multi-dimensional (UTVPI `#assertEmpty`)
/// boundaries for a single `IndexedDef`.
pub(crate) fn check_indexed_def_boundaries(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
    bound_keys: &[SymId],
) -> (Option<BoundaryCoverageResult>, Vec<MultiDimObligation>) {
    if state.keys.len() >= 2 {
        return (
            None,
            check_indexed_def_multi_dim(env, inputs, state, bound_keys),
        );
    }
    let idx_var = bound_keys.first().copied();
    let domain_lo = state
        .keys
        .first()
        .and_then(|&k| extract_index_key_start_const(inputs.ast, inputs.interner, k))
        .unwrap_or(0);

    let mut boundaries = Vec::new();
    for b in &state.boundaries {
        if let Some(&first_key) = b.keys.first()
            && let Some((lo, hi)) =
                extract_index_key_const_interval(inputs.ast, inputs.interner, first_key)
        {
            boundaries.push(Boundary1D::range(lo, hi, b.span));
        }
    }
    for col in check_1d_boundary_collisions(&boundaries) {
        let name = inputs.interner.resolve(state.name).unwrap_or("?");
        emit_gen_error(
            env,
            E_GEN_BOUNDARY_COLLISION,
            col.second_span,
            format!(
                "duplicate boundary entry for `{name}` at index `{}`",
                col.witness
            ),
        );
    }

    let reads =
        collect_indexed_self_reads_1d(env, inputs, state.name, state.value, idx_var, domain_lo);
    let cov = check_1d_boundary_coverage(&boundaries, &reads);
    if let Some(first) = cov.uncovered.first() {
        let name = inputs.interner.resolve(state.name).unwrap_or("?");
        emit_gen_error(
            env,
            E_GEN_MISSING_BOUNDARY,
            first.read.span,
            format!("missing boundary for `{name}` at index `{}`", first.witness),
        );
    }
    (Some(cov), Vec::new())
}

fn collect_indexed_self_reads_1d(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    root: ExprId,
    idx_var: Option<SymId>,
    domain_lo: i64,
) -> Vec<SelfRead1D> {
    let mut reads = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        let span = inputs.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Index { receiver, index } if matches!(inputs.ast.expr(*receiver), Some(Expr::Name(s)) if *s == family) =>
            {
                classify_1d_family_read(env, inputs, *index, idx_var, domain_lo, span, &mut reads);
                stack.push(*index);
            }
            _ => push_expr_children(inputs.ast, expr, &mut stack),
        }
    }
    reads
}

fn classify_1d_family_read(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    index: ExprId,
    idx_var: Option<SymId>,
    domain_lo: i64,
    span: Span,
    reads: &mut Vec<SelfRead1D>,
) {
    match classify_relative_offset(inputs.ast, inputs.interner, index, idx_var) {
        RelativeOffset::NegativeLookback(k) => reads.push(SelfRead1D {
            lo: domain_lo.saturating_sub(k),
            hi: domain_lo.saturating_sub(1),
            span,
            reason: BoundaryReadReason::ExplicitRead,
        }),
        RelativeOffset::ForwardRead(_) => emit_gen_error(
            env,
            E_GEN_FORWARD_READ,
            span,
            "forward self-read in indexed definition is forbidden".to_owned(),
        ),
        RelativeOffset::UnboundedLookback => emit_gen_error(
            env,
            E_GEN_UNBOUNDED_LOOKBACK,
            span,
            "unbounded data-dependent lookback in indexed definition is forbidden".to_owned(),
        ),
        RelativeOffset::Constant(c) if c < domain_lo => reads.push(SelfRead1D {
            lo: c,
            hi: c,
            span,
            reason: BoundaryReadReason::ExplicitRead,
        }),
        _ => {}
    }
}

/// Large sentinel representing an unbounded positive symbolic upper bound `n`
/// on a multi-dimensional axis (`Below` maps to `SYM_UB - 1`, `Through` to
/// `SYM_UB`). Concrete boundary constants on a symbolic axis are capped strictly
/// below `SYM_UB - 1` so no finite constant can discharge an unbounded tail.
const SYM_UB: i64 = 1_000_000_000;

fn check_indexed_def_multi_dim(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
    bound_keys: &[SymId],
) -> Vec<MultiDimObligation> {
    let mut domain = Vec::with_capacity(state.keys.len());
    let mut domain_sym_ub = Vec::with_capacity(state.keys.len());
    for &k in &state.keys {
        let Some((iv, sym_ub)) = extract_axis_interval(inputs, k, None) else {
            return Vec::new();
        };
        domain.push(iv);
        domain_sym_ub.push(sym_ub);
    }
    let mut md_bounds = Vec::new();
    for b in &state.boundaries {
        let mut box_bounds = Vec::with_capacity(b.keys.len());
        let mut ok = b.keys.len() == domain.len();
        for (&k, &dom_sym) in b.keys.iter().zip(&domain_sym_ub) {
            if let Some((iv, _)) = extract_axis_interval(inputs, k, Some(dom_sym)) {
                box_bounds.push(iv);
            } else {
                ok = false;
            }
        }
        if ok {
            md_bounds.push(MultiDimBoundary {
                box_bounds,
                span: b.span,
            });
        }
    }
    check_multi_dim_boundary_collisions(env, inputs, state.name, &md_bounds);
    let reads =
        collect_multi_dim_self_reads(env, inputs, state.name, state.value, bound_keys, &domain);
    let obligations = check_multi_dim_boundaries(&md_bounds, &reads);
    for ob in &obligations {
        if !ob.discharged {
            let name = inputs.interner.resolve(state.name).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_MISSING_BOUNDARY,
                ob.span,
                format!(
                    "multi-dimensional boundary for `{name}` leaves uncovered coordinate {:?}",
                    ob.counterexample
                ),
            );
        }
    }
    obligations
}

fn extract_axis_interval(
    inputs: &CheckInputs<'_>,
    key: IndexKey,
    expected_sym: Option<Option<SymId>>,
) -> Option<((i64, i64), Option<SymId>)> {
    if let Some((lo, hi)) = extract_index_key_const_interval(inputs.ast, inputs.interner, key) {
        let capped = if matches!(expected_sym, Some(Some(_))) {
            hi.min(SYM_UB - 2)
        } else {
            hi
        };
        return (lo <= capped).then_some(((lo, capped), None));
    }
    if let IndexKey::Bound { iter, .. } = key
        && let Some(Expr::Range {
            start,
            kind,
            end: Some(end_e),
        }) = inputs.ast.expr(iter)
        && let Some(lo) = extract_const_i64(inputs.ast, inputs.interner, *start)
        && let Some(Expr::Name(ub_sym)) = inputs.ast.expr(*end_e)
        && expected_sym.is_none_or(|dom_sym| dom_sym == Some(*ub_sym))
    {
        let hi = match kind {
            RangeKind::Below => SYM_UB - 1,
            RangeKind::Through => SYM_UB,
            RangeKind::Open => return None,
        };
        if lo <= hi {
            return Some(((lo, hi), Some(*ub_sym)));
        }
    }
    None
}

fn check_multi_dim_boundary_collisions(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    bounds: &[MultiDimBoundary],
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    for (i, a) in bounds.iter().enumerate() {
        for b in bounds.iter().skip(i + 1) {
            if a.box_bounds.len() != b.box_bounds.len() {
                continue;
            }
            let mut witness = Vec::with_capacity(a.box_bounds.len());
            let mut overlaps = true;
            for (&(alo, ahi), &(blo, bhi)) in a.box_bounds.iter().zip(&b.box_bounds) {
                let lo = alo.max(blo);
                let hi = ahi.min(bhi);
                if lo > hi {
                    overlaps = false;
                    break;
                }
                witness.push(lo);
            }
            if overlaps {
                emit_gen_error(
                    env,
                    E_GEN_BOUNDARY_COLLISION,
                    b.span,
                    format!("duplicate multi-dimensional boundary for `{name}` at {witness:?}"),
                );
            }
        }
    }
}

fn collect_multi_dim_self_reads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    root: ExprId,
    bound_keys: &[SymId],
    domain: &[(i64, i64)],
) -> Vec<MultiDimRead> {
    let dims = domain.len();
    let mut reads = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        if let Some((indices, span)) = match_nested_family_index(inputs.ast, eid, family, dims) {
            let mut offsets = Vec::with_capacity(dims);
            let mut valid = true;
            for (axis, idx_expr) in indices.into_iter().enumerate() {
                let iv = bound_keys.get(axis).copied();
                match classify_relative_offset(inputs.ast, inputs.interner, idx_expr, iv) {
                    RelativeOffset::NegativeLookback(k) => offsets.push(-k),
                    RelativeOffset::ZeroOffset => offsets.push(0),
                    RelativeOffset::ForwardRead(k) => offsets.push(k),
                    RelativeOffset::UnboundedLookback => {
                        emit_gen_error(
                            env,
                            E_GEN_UNBOUNDED_LOOKBACK,
                            span,
                            "unbounded data-dependent lookback in multi-dimensional indexed definition is forbidden".to_owned(),
                        );
                        valid = false;
                    }
                    _ => valid = false,
                }
            }
            if valid {
                reads.push(MultiDimRead {
                    domain: domain.to_vec(),
                    offsets,
                    span,
                });
            }
            continue;
        }
        push_expr_children(inputs.ast, expr, &mut stack);
    }
    reads
}

fn match_nested_family_index(
    arena: &AstArena,
    root: ExprId,
    family: SymId,
    dims: usize,
) -> Option<(Vec<ExprId>, Span)> {
    let span = arena.expr_span(root)?;
    let mut cur = root;
    let mut rev_indices = Vec::with_capacity(dims);
    for _ in 0..dims {
        let Expr::Index { receiver, index } = arena.expr(cur)? else {
            return None;
        };
        rev_indices.push(*index);
        cur = *receiver;
    }
    if matches!(arena.expr(cur), Some(Expr::Name(s)) if *s == family) {
        rev_indices.reverse();
        Some((rev_indices, span))
    } else {
        None
    }
}

/// Swaps all checking tables between a [`TypedUnit`] and temporary [`TypeEnv`]
/// when checking top-level `Decl::IndexedDef` items after `infer_decl::check_unit`.
pub(crate) fn swap_typed_unit_tables(typed: &mut TypedUnit, env: &mut TypeEnv) {
    std::mem::swap(&mut env.arena, &mut typed.arena);
    std::mem::swap(&mut env.def_types, &mut typed.def_types);
    std::mem::swap(&mut env.expr_types, &mut typed.expr_types);
    std::mem::swap(&mut env.selected_calls, &mut typed.selected_calls);
    std::mem::swap(&mut env.struct_defs, &mut typed.structs);
    std::mem::swap(&mut env.ctor_arg_bubbles, &mut typed.ctor_arg_bubbles);
    std::mem::swap(&mut env.call_arg_bubbles, &mut typed.call_arg_bubbles);
    std::mem::swap(&mut env.interp_holes, &mut typed.interp_holes);
    std::mem::swap(&mut env.pat_guard_plans, &mut typed.pat_guard_plans);
    std::mem::swap(&mut env.coll_ops, &mut typed.coll_ops);
    std::mem::swap(&mut env.remaps.plans, &mut typed.remaps);
    std::mem::swap(&mut env.orders, &mut typed.orders);
    std::mem::swap(&mut env.scans, &mut typed.scans);
    std::mem::swap(&mut env.joins, &mut typed.joins);
    std::mem::swap(&mut env.gen_plans, &mut typed.gen_plans);
    std::mem::swap(
        &mut env.resolved_builtin_spans,
        &mut typed.resolved_builtin_spans,
    );
}

/// Re-registers lowered top-level function and method [`FnSig`] entries from
/// `env.def_types` so top-level `Decl::IndexedDef` expressions can resolve
/// overloaded calls and UFCS methods.
pub(crate) fn seed_top_fn_sigs(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    top_decls: &[zed_syntax::ast::DeclId],
) {
    for &raw_id in top_decls {
        let mut did = raw_id;
        while let Some(zed_syntax::ast::Decl::Annotated { decl, .. }) = inputs.ast.decl(did) {
            did = *decl;
        }
        let Some(def_id) = inputs.resolved.decl_def(did) else {
            continue;
        };
        let Some(&fn_ty) = env.def_types.get(def_id) else {
            continue;
        };
        let Some(zed_types::TypeNode::Fn { params: ptys, ret }) = env.arena.get(fn_ty).cloned()
        else {
            continue;
        };
        let span = inputs.ast.decl_span(did).unwrap_or_else(Span::synthetic);
        let (name, ast_params, is_method) = match inputs.ast.decl(did) {
            Some(zed_syntax::ast::Decl::Function { name, params, .. }) => (*name, params, false),
            Some(zed_syntax::ast::Decl::Method { name, params, .. }) => (*name, params, true),
            _ => continue,
        };
        let params: Vec<ParamSig> = ptys
            .iter()
            .enumerate()
            .map(|(i, &ty)| {
                let p_idx = if is_method { i.checked_sub(1) } else { Some(i) };
                let p_ast = p_idx.and_then(|idx| ast_params.get(idx));
                ParamSig {
                    name: p_ast.map_or(name, |p| p.name),
                    positional: p_ast.is_none_or(|p| p.positional),
                    ty,
                    has_default: p_ast.is_some_and(|p| p.default.is_some()),
                    span: p_ast.map_or(span, |p| p.span),
                }
            })
            .collect();
        env.fn_sigs.insert(
            def_id,
            FnSig {
                def_id,
                name,
                params,
                ret_ty: ret,
                is_method,
                is_prelude: false,
                span,
                ret_span: None,
            },
        );
        env.ufcs_by_name.entry(name).or_default().push(def_id);
    }
}
