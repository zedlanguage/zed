//! Multi-dimensional boundary coverage, lexicographic causality, `O(B log^d B)`
//! collision reporting, and top-level `IndexedDef` table swap helpers backing
//! [`super`].

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, Expr, ExprId};

use crate::env::TypeEnv;
use crate::gen_check::boundary::boundary_sym::{
    SymBoundaryBox, SymReadDemand, check_sym_boundary_collisions, check_sym_read_obligation,
    extract_index_key_sym_interval, extract_sym_endpoint,
};
use crate::gen_check::boundary::{
    MultiDimBoundary, MultiDimObligation, MultiDimRead, check_multi_dim_boundaries,
    check_multi_dim_boundary_collisions,
};
use crate::gen_check::boundary_expr::{
    RelativeOffset, SymAxisInterval, SymEndpoint, classify_relative_offset,
    extract_index_key_const_interval, push_expr_children,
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
    Fixed(SymEndpoint),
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
    report_md_collisions(env, inputs, state.name, &const_bounds, &sym_bounds);
    let prior_sym = collect_prior_md_pieces(env, state.name, dims);

    let raw_reads = scan_md_self_reads(env, inputs, state.name, state.value, bound_keys, dims);
    let mut obligations = Vec::new();

    for (kinds, span) in raw_reads {
        let Some(ref domain) = full_dom else {
            emit_missing_md_boundary(env, inputs, state.name, span, &None);
            obligations.push(MultiDimObligation {
                span,
                discharged: false,
                counterexample: None,
            });
            continue;
        };
        if domain.iter().any(|d| d.is_statically_empty()) {
            obligations.push(MultiDimObligation {
                span,
                discharged: true,
                counterexample: None,
            });
            continue;
        }
        if !validate_md_causality(env, &kinds, domain, span) {
            continue;
        }
        let ob =
            evaluate_md_obligation(domain, &kinds, span, &const_bounds, &sym_bounds, &prior_sym);
        if !ob.discharged {
            emit_missing_md_boundary(env, inputs, state.name, ob.span, &ob.counterexample);
        }
        obligations.push(ob);
    }
    obligations
}

fn collect_md_boundaries(
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
    dims: usize,
) -> (Vec<MultiDimBoundary>, Vec<SymBoundaryBox>) {
    let mut const_bounds = Vec::new();
    let mut sym_bounds = Vec::new();
    for b in &state.boundaries {
        if b.keys.len() != dims {
            continue;
        }
        let c_axes: Option<Vec<(i64, i64)>> = b
            .keys
            .iter()
            .map(|&k| extract_index_key_const_interval(inputs.ast, inputs.interner, k))
            .collect();
        if let Some(box_bounds) = c_axes
            && box_bounds.iter().all(|&(lo, hi)| lo <= hi)
        {
            const_bounds.push(MultiDimBoundary {
                box_bounds,
                span: b.span,
            });
        }
        let s_axes: Option<Vec<SymAxisInterval>> = b
            .keys
            .iter()
            .map(|&k| extract_index_key_sym_interval(inputs.ast, inputs.interner, k))
            .collect();
        if let Some(axes) = s_axes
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
    const_bounds: &[MultiDimBoundary],
    sym_bounds: &[SymBoundaryBox],
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    for col in check_multi_dim_boundary_collisions(const_bounds) {
        emit_gen_error(
            env,
            E_GEN_BOUNDARY_COLLISION,
            col.second_span,
            format!(
                "duplicate multi-dimensional boundary for `{name}` at {:?}",
                col.witness
            ),
        );
    }
    for (span, witness) in check_sym_boundary_collisions(sym_bounds) {
        emit_gen_error(
            env,
            E_GEN_BOUNDARY_COLLISION,
            span,
            format!("duplicate multi-dimensional boundary for `{name}` at {witness:?}"),
        );
    }
}

fn collect_prior_md_pieces(env: &TypeEnv, family: SymId, dims: usize) -> Vec<SymBoundaryBox> {
    let scope = env.gen_plans.current_block();
    let Some(pieces) = env.gen_plans.family_pieces.get(&(scope, family)) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    for p in pieces {
        if p.len() != dims {
            continue;
        }
        let axes: Option<Vec<SymAxisInterval>> = p
            .iter()
            .map(|&d| piecewise_domain_to_sym_interval(d))
            .collect();
        if let Some(axes) = axes
            && !axes.iter().any(|a| a.is_statically_empty())
        {
            out.push(SymBoundaryBox {
                axes,
                span: Span::synthetic(),
            });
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
                let kind = match classify_relative_offset(inputs.ast, inputs.interner, idx_expr, iv)
                {
                    RelativeOffset::NegativeLookback(k) => Some(AxisReadKind::Rel(-k)),
                    RelativeOffset::ZeroOffset => Some(AxisReadKind::Rel(0)),
                    RelativeOffset::ForwardRead(k) => Some(AxisReadKind::Rel(k)),
                    RelativeOffset::Constant(c) => {
                        Some(AxisReadKind::Fixed(SymEndpoint::constant(i128::from(c))))
                    }
                    RelativeOffset::Unrelated => {
                        extract_sym_endpoint(inputs.ast, inputs.interner, idx_expr)
                            .map(AxisReadKind::Fixed)
                    }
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

fn validate_md_causality(
    env: &mut TypeEnv,
    kinds: &[AxisReadKind],
    domain: &[SymAxisInterval],
    span: Span,
) -> bool {
    for (&k, &d_iv) in kinds.iter().zip(domain) {
        match k {
            AxisReadKind::Rel(0) => continue,
            AxisReadKind::Rel(off) if off < 0 => {
                for &rem in kinds {
                    if let AxisReadKind::Fixed(ep) = rem
                        && ep.sym.is_some()
                        && !domain
                            .iter()
                            .any(|d| d.lo.sym == ep.sym || d.hi.sym == ep.sym)
                    {
                        emit_gen_error(
                            env,
                            E_GEN_UNBOUNDED_LOOKBACK,
                            span,
                            "unbounded symbolic index in multi-dimensional indexed definition is forbidden".to_owned(),
                        );
                        return false;
                    }
                }
                return true;
            }
            AxisReadKind::Rel(_) => {
                emit_gen_error(
                    env,
                    E_GEN_FORWARD_READ,
                    span,
                    "forward self-read in multi-dimensional indexed definition is forbidden"
                        .to_owned(),
                );
                return false;
            }
            AxisReadKind::Fixed(ep) => {
                if ep.sym == d_iv.lo.sym && ep.off < d_iv.lo.off {
                    return true;
                }
                if ep.sym == d_iv.lo.sym || ep.sym.is_none() {
                    emit_gen_error(
                        env,
                        E_GEN_FORWARD_READ,
                        span,
                        "in-domain or forward self-read in multi-dimensional indexed definition is forbidden".to_owned(),
                    );
                } else {
                    emit_gen_error(
                        env,
                        E_GEN_UNBOUNDED_LOOKBACK,
                        span,
                        "unbounded symbolic index in multi-dimensional indexed definition is forbidden".to_owned(),
                    );
                }
                return false;
            }
        }
    }
    emit_gen_error(
        env,
        E_GEN_FORWARD_READ,
        span,
        "zero-offset self-read in multi-dimensional indexed definition is forbidden".to_owned(),
    );
    false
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

    if all_const_rel {
        let dom64: Option<Vec<(i64, i64)>> = domain
            .iter()
            .map(|d| Some((i64::try_from(d.lo.off).ok()?, i64::try_from(d.hi.off).ok()?)))
            .collect();
        if let Some(dom64) = dom64 {
            let offsets: Vec<i64> = kinds
                .iter()
                .map(|k| match *k {
                    AxisReadKind::Rel(o) => o,
                    _ => 0,
                })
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
    }

    let target: Vec<SymAxisInterval> = domain
        .iter()
        .zip(kinds)
        .map(|(&d_iv, &k)| match k {
            AxisReadKind::Rel(off) => SymAxisInterval {
                lo: d_iv.lo.shifted(i128::from(off)),
                hi: d_iv.hi.shifted(i128::from(off)),
            },
            AxisReadKind::Fixed(ep) => SymAxisInterval { lo: ep, hi: ep },
        })
        .collect();
    check_sym_read_obligation(
        sym_bounds,
        prior_sym,
        &SymReadDemand {
            domain: domain.to_vec(),
            target,
            span,
        },
    )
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
