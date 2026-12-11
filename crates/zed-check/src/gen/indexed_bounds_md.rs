//! Multi-dimensional boundary coverage, lexicographic causality, `O(B log^d B)`
//! collision reporting, and top-level `IndexedDef` table swap helpers backing
//! [`super`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};

use crate::env::TypeEnv;
use crate::gen_check::boundary::boundary_sym::{
    SymBoundaryBox, SymReadDemand, check_sym_box_overlap, check_sym_read_obligation,
    extract_index_key_sym_interval, extract_sym_endpoint,
};
use crate::gen_check::boundary::hyperplane::{HyperplaneOutcome, solve_hyperplane_wavefront};
use crate::gen_check::boundary::{
    MultiDimBoundary, MultiDimObligation, MultiDimRead, check_multi_dim_boundaries,
    check_multi_dim_boundary_collisions,
};
use crate::gen_check::boundary_expr::{
    E_GEN_SELF_CYCLE, E_GEN_UNVERSIONED_SELF_READ, RelativeOffset, SymAxisInterval, SymEndpoint,
    classify_relative_offset_typed, extract_index_key_const_interval, push_expr_children,
};
use crate::gen_check::state::IndexedDefState;
use crate::gen_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_UNBOUNDED_LOOKBACK,
    emit_gen_error,
};
use crate::infer::CheckInputs;

use super::piecewise_domain_to_sym_interval;

#[derive(Clone, Copy)]
enum AxisReadKind {
    Rel(i64),
    BoundedDyn(i64),
    Fixed(SymEndpoint),
    Unversioned,
}

pub(super) fn check_indexed_def_multi_dim(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
    bound_keys: &[SymId],
) -> Vec<MultiDimObligation> {
    let dims = state.keys.len();
    let dom_axes: Vec<Option<SymAxisInterval>> = state
        .keys
        .iter()
        .map(|&k| extract_index_key_sym_interval(inputs.ast, inputs.interner, k))
        .collect();
    let full_dom: Option<Vec<SymAxisInterval>> = dom_axes.iter().copied().collect();

    let (const_bounds, sym_bounds) = collect_md_boundaries(inputs, state, dims);
    let dom = full_dom.as_deref();
    report_md_collisions(env, inputs, state.name, dom, &const_bounds, &sym_bounds);
    if !state.self_recursive {
        return Vec::new();
    }
    let prior_sym = collect_prior_md_pieces(env, state.name, dims);

    let raw_reads = scan_md_self_reads(env, inputs, state.name, state.value, bound_keys, dims);
    let mut obligations = Vec::new();
    let mut dep_vecs: Vec<Vec<i64>> = Vec::new();
    let mut dep_spans: Vec<Span> = Vec::new();
    let mut valid_reads: Vec<(Vec<AxisReadKind>, Span)> = Vec::new();

    for (kinds, span) in raw_reads {
        if let Some(ref domain) = full_dom
            && domain.iter().any(|d| d.is_statically_empty())
        {
            obligations.push(MultiDimObligation {
                span,
                discharged: true,
                counterexample: None,
            });
            continue;
        }
        match classify_md_read_causality(env, &kinds, full_dom.as_deref(), span) {
            MdCausal::StrictBoundary => valid_reads.push((kinds, span)),
            MdCausal::Dependences(vecs) => {
                for v in vecs {
                    dep_vecs.push(v);
                    dep_spans.push(span);
                }
                valid_reads.push((kinds, span));
            }
            MdCausal::Rejected => {}
        }
    }

    if !check_md_wavefront(env, dims, &dep_vecs, &dep_spans) {
        return obligations;
    }

    for (kinds, span) in valid_reads {
        let Some(ref domain) = full_dom else {
            emit_missing_md_boundary(env, inputs, state.name, span, &None);
            obligations.push(MultiDimObligation {
                span,
                discharged: false,
                counterexample: None,
            });
            continue;
        };
        let ob =
            evaluate_md_obligation(domain, &kinds, span, &const_bounds, &sym_bounds, &prior_sym);
        if !ob.discharged {
            emit_missing_md_boundary(env, inputs, state.name, ob.span, &ob.counterexample);
        }
        obligations.push(ob);
    }
    obligations
}

fn check_md_wavefront(
    env: &mut TypeEnv,
    dims: usize,
    dep_vecs: &[Vec<i64>],
    dep_spans: &[Span],
) -> bool {
    if dep_vecs.is_empty() {
        return true;
    }
    match solve_hyperplane_wavefront(dims, dep_vecs) {
        HyperplaneOutcome::Acyclic(_) => true,
        HyperplaneOutcome::ZeroSelfCycle { read_idx } => {
            let sp = dep_spans
                .get(read_idx)
                .copied()
                .unwrap_or_else(Span::synthetic);
            emit_gen_error(
                env,
                E_GEN_SELF_CYCLE,
                sp,
                "zero-offset self-cycle in multi-dimensional indexed definition is forbidden"
                    .to_owned(),
            );
            false
        }
        HyperplaneOutcome::Infeasible { conflict_reads } => {
            let sp = conflict_reads
                .last()
                .and_then(|&idx| dep_spans.get(idx).copied())
                .or_else(|| dep_spans.first().copied())
                .unwrap_or_else(Span::synthetic);
            emit_gen_error(
                env,
                E_GEN_FORWARD_READ,
                sp,
                "no causal hyperplane wavefront exists for multi-dimensional self-reads".to_owned(),
            );
            false
        }
    }
}

fn collect_md_boundaries(
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
    dims: usize,
) -> (Vec<MultiDimBoundary>, Vec<SymBoundaryBox>) {
    let (mut const_bounds, mut sym_bounds) = (Vec::new(), Vec::new());
    for b in &state.boundaries {
        if b.keys.len() != dims {
            continue;
        }
        if let Some(box_bounds) = b
            .keys
            .iter()
            .map(|&k| extract_index_key_const_interval(inputs.ast, inputs.interner, k))
            .collect::<Option<Vec<_>>>()
            && box_bounds.iter().all(|&(lo, hi)| lo <= hi)
        {
            const_bounds.push(MultiDimBoundary {
                box_bounds,
                span: b.span,
            });
        }
        if let Some(axes) = b
            .keys
            .iter()
            .map(|&k| extract_index_key_sym_interval(inputs.ast, inputs.interner, k))
            .collect::<Option<Vec<_>>>()
            && !axes.iter().any(|a| a.is_statically_empty())
        {
            sym_bounds.push(SymBoundaryBox { axes, span: b.span });
        }
    }
    (const_bounds, sym_bounds)
}

fn report_md_collisions(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    full_dom: Option<&[SymAxisInterval]>,
    const_bounds: &[MultiDimBoundary],
    sym_bounds: &[SymBoundaryBox],
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    for col in check_multi_dim_boundary_collisions(const_bounds) {
        let msg = format!(
            "duplicate multi-dimensional boundary for `{name}` at {:?}",
            col.witness
        );
        emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, col.second_span, msg);
    }
    for (span, witness) in
        super::indexed_bounds_1d::check_sym_boundary_collisions_env(env, sym_bounds)
    {
        let msg = format!("duplicate multi-dimensional boundary for `{name}` at {witness:?}");
        emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, span, msg);
    }
    if let Some(dom) = full_dom {
        for b in sym_bounds {
            if let Some(witness) = check_sym_box_overlap(dom, &b.axes) {
                let msg = format!(
                    "multi-dimensional boundary for `{name}` overlaps main domain at {witness:?}"
                );
                emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, b.span, msg);
            }
        }
    }
}

fn collect_prior_md_pieces(env: &TypeEnv, family: SymId, dims: usize) -> Vec<SymBoundaryBox> {
    let scope = env.gen_plans.current_block();
    let mut out = Vec::new();
    if let Some(pieces) = env.gen_plans.family_pieces.get(&(scope, family)) {
        for p in pieces {
            if p.axes.len() == dims
                && let Some(axes) = p
                    .axes
                    .iter()
                    .map(|&d| piecewise_domain_to_sym_interval(d))
                    .collect::<Option<Vec<_>>>()
                && !axes.iter().any(|a| a.is_statically_empty())
            {
                out.push(SymBoundaryBox {
                    axes,
                    span: Span::synthetic(),
                });
            }
        }
    }
    out
}

fn scan_md_self_reads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    root: ExprId,
    bound_keys: &[SymId],
    dims: usize,
) -> Vec<(Vec<AxisReadKind>, Span)> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        if let Some((indices, span)) = match_nested_family_index(inputs.ast, eid, family, dims) {
            let mut kinds = Vec::with_capacity(dims);
            let mut has_unbounded = false;
            for (axis, &idx_expr) in indices.iter().enumerate() {
                stack.push(idx_expr);
                let iv = bound_keys.get(axis).copied();
                let kind = match classify_relative_offset_typed(env, inputs, idx_expr, iv) {
                    RelativeOffset::NegativeLookback(k) => Some(AxisReadKind::Rel(-k)),
                    RelativeOffset::BoundedDynamicLookback { upper } => {
                        Some(AxisReadKind::BoundedDyn(upper))
                    }
                    RelativeOffset::ZeroOffset => Some(AxisReadKind::Rel(0)),
                    RelativeOffset::ForwardRead(k) => Some(AxisReadKind::Rel(k)),
                    RelativeOffset::Constant(c) => {
                        Some(AxisReadKind::Fixed(SymEndpoint::constant(i128::from(c))))
                    }
                    RelativeOffset::Unrelated => Some(
                        extract_sym_endpoint(inputs.ast, inputs.interner, idx_expr)
                            .map_or(AxisReadKind::Unversioned, AxisReadKind::Fixed),
                    ),
                    RelativeOffset::UnboundedLookback => None,
                };
                if let Some(k) = kind {
                    kinds.push(k);
                } else {
                    has_unbounded = true;
                }
            }
            if has_unbounded {
                emit_gen_error(
                    env,
                    E_GEN_UNBOUNDED_LOOKBACK,
                    span,
                    "unbounded data-dependent lookback in multi-dimensional indexed definition is forbidden".to_owned(),
                );
            } else {
                out.push((kinds, span));
            }
            continue;
        }
        if matches!(expr, Expr::Name(s) if *s == family) {
            let span = inputs.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            emit_gen_error(
                env,
                E_GEN_UNBOUNDED_LOOKBACK,
                span,
                "partially indexed or bare self-reference in multi-dimensional indexed definition is forbidden".to_owned(),
            );
            continue;
        }
        push_expr_children(inputs.ast, expr, &mut stack);
    }
    out
}

enum MdCausal {
    StrictBoundary,
    Dependences(Vec<Vec<i64>>),
    Rejected,
}

fn classify_md_read_causality(
    env: &mut TypeEnv,
    kinds: &[AxisReadKind],
    domain: Option<&[SymAxisInterval]>,
    span: Span,
) -> MdCausal {
    let mut has_strict_boundary = false;
    let mut deps: Vec<Vec<i64>> = vec![Vec::with_capacity(kinds.len())];
    for (axis, &k) in kinds.iter().enumerate() {
        let d_iv = domain.and_then(|dom| dom.get(axis).copied());
        match k {
            AxisReadKind::Rel(off) => {
                let d = off.saturating_neg();
                deps.iter_mut().for_each(|v| v.push(d));
            }
            AxisReadKind::BoundedDyn(upper) => {
                if upper <= 1 {
                    deps.iter_mut().for_each(|v| v.push(1));
                } else if deps.len() <= 8 {
                    let mut hi_copies = deps.clone();
                    deps.iter_mut().for_each(|v| v.push(1));
                    hi_copies.iter_mut().for_each(|v| v.push(upper));
                    deps.extend(hi_copies);
                } else {
                    emit_gen_error(
                        env,
                        E_GEN_UNBOUNDED_LOOKBACK,
                        span,
                        "multi-dimensional bounded dynamic lookback exceeds tractable wavefront corner budget".to_owned(),
                    );
                    return MdCausal::Rejected;
                }
            }
            AxisReadKind::Unversioned => {
                emit_gen_error(
                    env,
                    E_GEN_UNVERSIONED_SELF_READ,
                    span,
                    "unversioned dynamic index in multi-dimensional indexed definition is forbidden"
                        .to_owned(),
                );
                return MdCausal::Rejected;
            }
            AxisReadKind::Fixed(ep) => {
                if let Some(iv) = d_iv
                    && ((ep.sym == iv.lo.sym && ep.off < iv.lo.off)
                        || (ep.sym == iv.hi.sym && ep.off > iv.hi.off))
                {
                    has_strict_boundary = true;
                    deps.iter_mut().for_each(|v| v.push(0));
                    continue;
                }
                let (code, msg) = if ep.sym.is_none() || d_iv.is_some_and(|iv| ep.sym == iv.lo.sym)
                {
                    (
                        E_GEN_FORWARD_READ,
                        "in-domain or forward fixed index in multi-dimensional indexed definition is forbidden",
                    )
                } else {
                    (
                        E_GEN_UNVERSIONED_SELF_READ,
                        "unversioned symbolic index in multi-dimensional indexed definition is forbidden",
                    )
                };
                emit_gen_error(env, code, span, msg.to_owned());
                return MdCausal::Rejected;
            }
        }
    }
    if has_strict_boundary {
        MdCausal::StrictBoundary
    } else {
        MdCausal::Dependences(deps)
    }
}

fn evaluate_md_obligation(
    domain: &[SymAxisInterval],
    kinds: &[AxisReadKind],
    span: Span,
    const_bounds: &[MultiDimBoundary],
    sym_bounds: &[SymBoundaryBox],
    prior_sym: &[SymBoundaryBox],
) -> MultiDimObligation {
    let all_const_rel = prior_sym.is_empty()
        && const_bounds.len() == sym_bounds.len()
        && domain
            .iter()
            .all(|d| d.lo.sym.is_none() && d.hi.sym.is_none())
        && kinds.iter().all(|k| matches!(k, AxisReadKind::Rel(_)));

    if all_const_rel
        && let Some(dom64) = domain
            .iter()
            .map(|d| Some((i64::try_from(d.lo.off).ok()?, i64::try_from(d.hi.off).ok()?)))
            .collect::<Option<Vec<_>>>()
    {
        let offsets: Vec<i64> = kinds
            .iter()
            .map(|k| if let AxisReadKind::Rel(o) = *k { o } else { 0 })
            .collect();
        let mut res = check_multi_dim_boundaries(
            const_bounds,
            &[MultiDimRead {
                domain: dom64,
                offsets,
                span,
            }],
        );
        if let Some(ob) = res.pop() {
            return ob;
        }
    }

    let target: Vec<SymAxisInterval> = domain
        .iter()
        .zip(kinds)
        .map(|(&d_iv, &k)| match k {
            AxisReadKind::Rel(off) => SymAxisInterval {
                lo: d_iv.lo.shifted(i128::from(off)),
                hi: d_iv.hi.shifted(i128::from(off)),
            },
            AxisReadKind::BoundedDyn(upper) => SymAxisInterval {
                lo: d_iv.lo.shifted(-i128::from(upper)),
                hi: d_iv.hi.shifted(-1),
            },
            AxisReadKind::Fixed(ep) => SymAxisInterval { lo: ep, hi: ep },
            AxisReadKind::Unversioned => d_iv,
        })
        .collect();
    let demand = SymReadDemand {
        domain: domain.to_vec(),
        target,
        span,
    };
    check_sym_read_obligation(sym_bounds, prior_sym, &demand)
}

fn emit_missing_md_boundary(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    span: Span,
    counterexample: &Option<Vec<i64>>,
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    emit_gen_error(
        env,
        E_GEN_MISSING_BOUNDARY,
        span,
        format!(
            "multi-dimensional boundary for `{name}` leaves uncovered coordinate {counterexample:?}"
        ),
    );
}

fn match_nested_family_index(
    arena: &AstArena,
    root: ExprId,
    family: SymId,
    dims: usize,
) -> Option<(Vec<ExprId>, Span)> {
    let span = arena.expr_span(root)?;
    let (mut cur, mut rev_indices) = (root, Vec::with_capacity(dims));
    for _ in 0..dims {
        let Expr::Index { receiver, index } = arena.expr(cur)? else {
            return None;
        };
        rev_indices.push(*index);
        cur = *receiver;
    }
    matches!(arena.expr(cur), Some(Expr::Name(s)) if *s == family).then(|| {
        rev_indices.reverse();
        (rev_indices, span)
    })
}
