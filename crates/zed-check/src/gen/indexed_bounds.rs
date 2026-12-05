//! 1D and multi-dimensional boundary coverage, causality enforcement, and
//! self-read extraction helpers backing [`super::indexed_check`].

#[path = "indexed_bounds_md.rs"]
mod indexed_bounds_md;

use zed_intern::SymId;
use zed_span::Span;
use zed_syntax::ast::{Expr, ExprId};

use crate::env::TypeEnv;
use crate::gen_check::boundary::boundary_sym::{
    SymBoundaryBox, SymReadDemand, check_sym_boundary_collisions, check_sym_box_overlap,
    check_sym_read_obligation, extract_index_key_sym_interval, extract_sym_endpoint,
    is_1d_sym_point_covered,
};
use crate::gen_check::boundary::{
    Boundary1D, BoundaryCoverageResult, BoundaryReadReason, MultiDimObligation, SelfRead1D,
    check_1d_boundary_collisions, check_1d_boundary_coverage,
};
use crate::gen_check::boundary_expr::{
    E_GEN_SELF_CYCLE, E_GEN_UNVERSIONED_SELF_READ, RelativeOffset, SymAxisInterval, SymEndpoint,
    classify_relative_offset_typed, extract_index_key_const_interval, push_expr_children,
};
use crate::gen_check::disjoint::PiecewiseDomain;
use crate::gen_check::state::IndexedDefState;
use crate::gen_check::{
    E_GEN_BOUNDARY_COLLISION, E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, E_GEN_UNBOUNDED_LOOKBACK,
    emit_gen_error,
};
use crate::infer::CheckInputs;

use self::indexed_bounds_md::check_indexed_def_multi_dim;

/// Checks 1D (`O((R + B) log B)` + symbolic UTVPI) or multi-dimensional
/// (UTVPI `#assertEmpty`) boundaries and causality for a single `IndexedDef`.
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
    let dom_iv = state
        .keys
        .first()
        .and_then(|&k| extract_index_key_sym_interval(inputs.ast, inputs.interner, k));
    let dom_lo = dom_iv.map(|iv| iv.lo).or_else(|| {
        state
            .keys
            .first()
            .and_then(|&k| extract_open_range_lo(inputs, k))
    });
    let (const_bounds, sym_bounds) = collect_1d_boundaries(inputs, state);
    report_1d_boundary_collisions(env, inputs, state.name, dom_iv, &const_bounds, &sym_bounds);
    if !state.self_recursive {
        return (Some(check_1d_boundary_coverage(&[], &[])), Vec::new());
    }
    let (prior_const, prior_sym) = collect_prior_1d_pieces(env, state.name);
    let mut all_const_cov = const_bounds;
    all_const_cov.extend(prior_const);
    let all_const_sym = |bs: &[SymBoundaryBox]| {
        bs.iter()
            .all(|b| b.axes[0].lo.sym.is_none() && b.axes[0].hi.sym.is_none())
    };
    let use_const_fast = dom_iv.is_some_and(|iv| iv.lo.sym.is_none())
        && all_const_sym(&sym_bounds)
        && all_const_sym(&prior_sym);
    let (const_reads, sym_demands) = scan_1d_self_reads(
        env,
        inputs,
        (
            state.name,
            state.value,
            idx_var,
            dom_iv,
            dom_lo,
            use_const_fast,
        ),
        (&sym_bounds, &prior_sym),
    );
    let cov = check_1d_boundary_coverage(&all_const_cov, &const_reads);
    if let Some(first) = cov.uncovered.first() {
        let name = inputs.interner.resolve(state.name).unwrap_or("?");
        emit_gen_error(
            env,
            E_GEN_MISSING_BOUNDARY,
            first.read.span,
            format!("missing boundary for `{name}` at index `{}`", first.witness),
        );
    }
    report_uncovered_1d_sym(
        env,
        inputs,
        state.name,
        &sym_bounds,
        &prior_sym,
        &sym_demands,
    );
    (Some(cov), Vec::new())
}

fn report_uncovered_1d_sym(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    sym_bounds: &[SymBoundaryBox],
    prior_sym: &[SymBoundaryBox],
    sym_demands: &[SymReadDemand],
) {
    for demand in sym_demands {
        let ob = check_sym_read_obligation(sym_bounds, prior_sym, demand);
        if !ob.discharged {
            let name = inputs.interner.resolve(family).unwrap_or("?");
            let w = ob
                .counterexample
                .as_ref()
                .and_then(|v| v.first())
                .copied()
                .unwrap_or(-1);
            emit_gen_error(
                env,
                E_GEN_MISSING_BOUNDARY,
                ob.span,
                format!("missing boundary for `{name}` at index `{w}`"),
            );
        }
    }
}

fn scan_1d_self_reads(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    meta: (
        SymId,
        ExprId,
        Option<SymId>,
        Option<SymAxisInterval>,
        Option<SymEndpoint>,
        bool,
    ),
    covers: (&[SymBoundaryBox], &[SymBoundaryBox]),
) -> (Vec<SelfRead1D>, Vec<SymReadDemand>) {
    let (family, root, idx_var, dom_iv, dom_lo, use_const_fast) = meta;
    let mut const_reads = Vec::new();
    let mut sym_demands = Vec::new();
    let mut stack = vec![root];
    while let Some(eid) = stack.pop() {
        let Some(expr) = inputs.ast.expr(eid) else {
            continue;
        };
        let span = inputs.ast.expr_span(eid).unwrap_or_else(Span::synthetic);
        match expr {
            Expr::Index { receiver, index } if matches!(inputs.ast.expr(*receiver), Some(Expr::Name(s)) if *s == family) =>
            {
                classify_1d_self_read(
                    env,
                    inputs,
                    (
                        family,
                        *index,
                        idx_var,
                        dom_iv,
                        dom_lo,
                        use_const_fast,
                        span,
                    ),
                    covers,
                    &mut const_reads,
                    &mut sym_demands,
                );
                stack.push(*index);
            }
            Expr::Name(s) if *s == family => emit_gen_error(
                env,
                E_GEN_UNBOUNDED_LOOKBACK,
                span,
                "unindexed self-reference in indexed definition is forbidden".to_owned(),
            ),
            _ => push_expr_children(inputs.ast, expr, &mut stack),
        }
    }
    (const_reads, sym_demands)
}

fn collect_1d_boundaries(
    inputs: &CheckInputs<'_>,
    state: &IndexedDefState,
) -> (Vec<Boundary1D>, Vec<SymBoundaryBox>) {
    let (mut const_bounds, mut sym_bounds) = (Vec::new(), Vec::new());
    for b in &state.boundaries {
        let Some(&k) = b.keys.first() else { continue };
        if let Some((lo, hi)) = extract_index_key_const_interval(inputs.ast, inputs.interner, k) {
            const_bounds.push(Boundary1D::range(lo, hi, b.span));
        }
        if let Some(iv) = extract_index_key_sym_interval(inputs.ast, inputs.interner, k) {
            sym_bounds.push(SymBoundaryBox {
                axes: vec![iv],
                span: b.span,
            });
        }
    }
    (const_bounds, sym_bounds)
}

fn report_1d_boundary_collisions(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    dom_iv: Option<SymAxisInterval>,
    const_bounds: &[Boundary1D],
    sym_bounds: &[SymBoundaryBox],
) {
    let name = inputs.interner.resolve(family).unwrap_or("?");
    for col in check_1d_boundary_collisions(const_bounds) {
        let msg = format!(
            "duplicate boundary entry for `{name}` at index `{}`",
            col.witness
        );
        emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, col.second_span, msg);
    }
    for (span, witness) in check_sym_boundary_collisions(sym_bounds) {
        let w = witness.first().copied().unwrap_or(0);
        let msg = format!("duplicate boundary entry for `{name}` at index `{w}`");
        emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, span, msg);
    }
    if let Some(d_iv) = dom_iv {
        let dom_box = [d_iv];
        for b in sym_bounds {
            if let Some(witness) = check_sym_box_overlap(&dom_box, &b.axes) {
                let w = witness.first().copied().unwrap_or(0);
                let msg =
                    format!("boundary entry for `{name}` overlaps main domain at index `{w}`");
                emit_gen_error(env, E_GEN_BOUNDARY_COLLISION, b.span, msg);
            }
        }
    }
}

fn collect_prior_1d_pieces(env: &TypeEnv, family: SymId) -> (Vec<Boundary1D>, Vec<SymBoundaryBox>) {
    let scope = env.gen_plans.current_block();
    let (mut const_p, mut sym_p) = (Vec::new(), Vec::new());
    let Some(pieces) = env.gen_plans.family_pieces.get(&(scope, family)) else {
        return (const_p, sym_p);
    };
    for piece in pieces {
        let [first] = piece.axes.as_slice() else {
            continue;
        };
        if let Some(iv) = piecewise_domain_to_sym_interval(*first) {
            if iv.lo.sym.is_none()
                && iv.hi.sym.is_none()
                && let (Ok(lo), Ok(hi)) = (i64::try_from(iv.lo.off), i64::try_from(iv.hi.off))
            {
                const_p.push(Boundary1D::range(lo, hi, Span::synthetic()));
            }
            sym_p.push(SymBoundaryBox {
                axes: vec![iv],
                span: Span::synthetic(),
            });
        }
    }
    (const_p, sym_p)
}

pub(super) fn piecewise_domain_to_sym_interval(dom: PiecewiseDomain) -> Option<SymAxisInterval> {
    match dom {
        PiecewiseDomain::Interval {
            lo, hi, arm: None, ..
        } if lo <= hi => Some(SymAxisInterval {
            lo: SymEndpoint::constant(i128::from(lo)),
            hi: SymEndpoint::constant(i128::from(hi)),
        }),
        PiecewiseDomain::SymbolicSplit {
            lo_sym,
            lo_off,
            hi_sym,
            hi_off,
            arm: None,
            ..
        } => Some(SymAxisInterval {
            lo: SymEndpoint {
                sym: lo_sym,
                off: i128::from(lo_off),
            },
            hi: SymEndpoint {
                sym: hi_sym,
                off: i128::from(hi_off),
            },
        }),
        _ => None,
    }
}

fn classify_1d_self_read(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    ctx: (
        SymId,
        ExprId,
        Option<SymId>,
        Option<SymAxisInterval>,
        Option<SymEndpoint>,
        bool,
        Span,
    ),
    covers: (&[SymBoundaryBox], &[SymBoundaryBox]),
    const_reads: &mut Vec<SelfRead1D>,
    sym_demands: &mut Vec<SymReadDemand>,
) {
    let (family, index, idx_var, dom_iv, dom_lo, use_const_fast, span) = ctx;
    match classify_relative_offset_typed(env, inputs, index, idx_var) {
        RelativeOffset::ZeroOffset => emit_gen_error(
            env,
            E_GEN_SELF_CYCLE,
            span,
            "same-index self-cycle in indexed definition is forbidden".to_owned(),
        ),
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
        RelativeOffset::NegativeLookback(k) => push_1d_lookback_demand(
            env,
            inputs,
            (family, dom_iv, use_const_fast, span, k, false),
            const_reads,
            sym_demands,
        ),
        RelativeOffset::BoundedDynamicLookback { upper } => push_1d_lookback_demand(
            env,
            inputs,
            (family, dom_iv, use_const_fast, span, upper, true),
            const_reads,
            sym_demands,
        ),
        RelativeOffset::Constant(c) => {
            classify_1d_const_read(env, inputs, family, c, dom_iv, dom_lo, span, covers)
        }
        RelativeOffset::Unrelated => {
            classify_1d_unrelated_read(env, inputs, family, index, dom_lo, span, covers)
        }
    }
}

fn push_1d_lookback_demand(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    meta: (SymId, Option<SymAxisInterval>, bool, Span, i64, bool),
    const_reads: &mut Vec<SelfRead1D>,
    sym_demands: &mut Vec<SymReadDemand>,
) {
    let (family, dom_iv, use_const_fast, span, k, is_dynamic_upper) = meta;
    let Some(iv) = dom_iv else {
        let name = inputs.interner.resolve(family).unwrap_or("?");
        emit_gen_error(
            env,
            E_GEN_MISSING_BOUNDARY,
            span,
            format!("missing boundary for `{name}` at index `-1`"),
        );
        return;
    };
    if iv.is_statically_empty() {
        return;
    }
    if use_const_fast && let Ok(lo64) = i64::try_from(iv.lo.off) {
        let req_lo = lo64.saturating_sub(k);
        let req_hi = if is_dynamic_upper || iv.hi.sym.is_some() {
            lo64.saturating_sub(1)
        } else {
            let sh = i64::try_from(iv.hi.off - i128::from(k)).unwrap_or(lo64 - 1);
            sh.min(lo64.saturating_sub(1))
        };
        if req_lo <= req_hi {
            const_reads.push(SelfRead1D {
                lo: req_lo,
                hi: req_hi,
                span,
                reason: BoundaryReadReason::ExplicitRead,
            });
        }
    } else {
        let target_hi = if is_dynamic_upper {
            iv.hi.shifted(-1)
        } else {
            iv.hi.shifted(-i128::from(k))
        };
        sym_demands.push(SymReadDemand {
            domain: vec![iv],
            target: vec![SymAxisInterval {
                lo: iv.lo.shifted(-i128::from(k)),
                hi: target_hi,
            }],
            span,
        });
    }
}

fn extract_open_range_lo(
    inputs: &CheckInputs<'_>,
    key: zed_syntax::ast::IndexKey,
) -> Option<SymEndpoint> {
    if let zed_syntax::ast::IndexKey::Bound { iter, .. } = key
        && let Some(Expr::Range { start, .. }) = inputs.ast.expr(iter)
    {
        extract_sym_endpoint(inputs.ast, inputs.interner, *start)
    } else {
        None
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "1D constant self-read classification threads domain bounds, span, and coverage tables"
)]
fn classify_1d_const_read(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    c: i64,
    dom_iv: Option<SymAxisInterval>,
    dom_lo: Option<SymEndpoint>,
    span: Span,
    covers: (&[SymBoundaryBox], &[SymBoundaryBox]),
) {
    let (sym_bounds, prior_sym) = covers;
    let c128 = i128::from(c);
    let ep = SymEndpoint::constant(c128);
    let Some(lo) = dom_lo else {
        let msg = format!("constant self-read at index `{c}` without proved strictly prior domain");
        emit_gen_error(env, E_GEN_FORWARD_READ, span, msg);
        return;
    };
    let strictly_outside = (lo.sym.is_none() && c128 < lo.off)
        || dom_iv.is_some_and(|iv| iv.hi.sym.is_none() && c128 > iv.hi.off);
    if strictly_outside {
        if !is_1d_sym_point_covered(ep, sym_bounds, prior_sym) {
            let name = inputs.interner.resolve(family).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_MISSING_BOUNDARY,
                span,
                format!("missing boundary for `{name}` at index `{c}`"),
            );
        }
        return;
    }
    let msg =
        "in-domain or forward constant self-read in indexed definition is forbidden".to_owned();
    emit_gen_error(env, E_GEN_FORWARD_READ, span, msg);
}

fn classify_1d_unrelated_read(
    env: &mut TypeEnv,
    inputs: &CheckInputs<'_>,
    family: SymId,
    index: ExprId,
    dom_lo: Option<SymEndpoint>,
    span: Span,
    covers: (&[SymBoundaryBox], &[SymBoundaryBox]),
) {
    let (sym_bounds, prior_sym) = covers;
    let unv = "unversioned dynamic self-read in indexed definition is forbidden";
    let (Some(ep), Some(lo)) = (
        extract_sym_endpoint(inputs.ast, inputs.interner, index),
        dom_lo,
    ) else {
        emit_gen_error(env, E_GEN_UNVERSIONED_SELF_READ, span, unv.to_owned());
        return;
    };
    if ep.sym == lo.sym && ep.off < lo.off {
        if !is_1d_sym_point_covered(ep, sym_bounds, prior_sym) {
            let name = inputs.interner.resolve(family).unwrap_or("?");
            emit_gen_error(
                env,
                E_GEN_MISSING_BOUNDARY,
                span,
                format!("missing boundary for `{name}` at index `{}`", ep.off),
            );
        }
        return;
    }
    emit_gen_error(env, E_GEN_UNVERSIONED_SELF_READ, span, unv.to_owned());
}
