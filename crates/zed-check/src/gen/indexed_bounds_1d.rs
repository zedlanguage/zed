//! 1D constant and symbolic-unrelated self-read boundary checks backing
//! [`super::classify_1d_self_read`].

use zed_domains::{Bound, UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_intern::SymId;
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::ExprId;

use crate::env::TypeEnv;
use crate::gen_check::boundary::boundary_sym::{
    SymBoundaryBox, extract_sym_endpoint, is_1d_sym_point_covered,
};
use crate::gen_check::boundary_expr::{E_GEN_UNVERSIONED_SELF_READ, SymAxisInterval, SymEndpoint};
use crate::gen_check::{E_GEN_FORWARD_READ, E_GEN_MISSING_BOUNDARY, emit_gen_error};
use crate::infer::CheckInputs;
use crate::ops::extract_int_domain;

#[expect(
    clippy::too_many_arguments,
    reason = "1D constant self-read classification threads domain bounds, span, and coverage tables"
)]
pub(super) fn classify_1d_const_read(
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

pub(super) fn classify_1d_unrelated_read(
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

/// Checks pairwise symbolic multi-dimensional boundary collisions while seeding
/// each free symbolic parameter's statically proved `Interval` bounds from `env`.
pub(super) fn check_sym_boundary_collisions_env(
    env: &TypeEnv,
    boundaries: &[SymBoundaryBox],
) -> Vec<(Span, Vec<i64>)> {
    let has_sym = |axes: &[SymAxisInterval]| {
        axes.iter()
            .any(|a| a.lo.sym.is_some() || a.hi.sym.is_some())
    };
    if !boundaries.iter().any(|b| has_sym(&b.axes)) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (j, cur) in boundaries.iter().enumerate() {
        let cur_sym = has_sym(&cur.axes);
        for prev in &boundaries[..j] {
            if !cur_sym && !has_sym(&prev.axes) {
                continue;
            }
            if let Some(witness) = check_sym_box_overlap_env(env, &prev.axes, &cur.axes) {
                out.push((cur.span, witness));
                break;
            }
        }
    }
    out
}

fn check_sym_box_overlap_env(
    env: &TypeEnv,
    a: &[SymAxisInterval],
    b: &[SymAxisInterval],
) -> Option<Vec<i64>> {
    let dims = a.len();
    if dims == 0
        || dims != b.len()
        || a.iter().any(|x| x.is_statically_empty())
        || b.iter().any(|x| x.is_statically_empty())
    {
        return None;
    }
    let mut syms: Vec<SymId> = Vec::new();
    for iv in a.iter().chain(b.iter()) {
        for ep in [iv.lo, iv.hi] {
            if let Some(s) = ep.sym
                && !syms.contains(&s)
            {
                syms.push(s);
            }
        }
    }
    let mut solver = UtvpiSolver::new(dims + syms.len());
    for (i, &s) in syms.iter().enumerate() {
        let v = VarId(u32::try_from(dims + i).unwrap_or(u32::MAX));
        if let Some(d) = env.lookup_scope_sym(s)
            && let Some(ty) = env.effective_type(d)
            && let Some(dom) = extract_int_domain(&env.arena, ty)
        {
            let iv = dom.interval();
            if let Some(Bound::Finite(lo)) = iv.lo() {
                let _ = solver.add(UtvpiConstraint::Lower {
                    var: v,
                    bound: lo.clone(),
                });
            }
            if let Some(Bound::Finite(hi)) = iv.hi() {
                let _ = solver.add(UtvpiConstraint::Upper {
                    var: v,
                    bound: hi.clone(),
                });
            }
        }
    }
    for (axis, (&pa, &pb)) in a.iter().zip(b).enumerate() {
        let y = VarId(u32::try_from(axis).unwrap_or(u32::MAX));
        for (ep, is_lo) in [(pa.lo, true), (pa.hi, false), (pb.lo, true), (pb.hi, false)] {
            add_ep_constraint(&mut solver, y, ep, is_lo, dims, &syms);
        }
    }
    match solver.solve() {
        Ok(UtvpiSolution::Sat { model, .. }) => Some(
            model[..dims]
                .iter()
                .map(|v| v.to_i64().unwrap_or(i64::MAX))
                .collect(),
        ),
        _ => None,
    }
}

fn add_ep_constraint(
    solver: &mut UtvpiSolver,
    y: VarId,
    ep: SymEndpoint,
    is_lower: bool,
    dims: usize,
    syms: &[SymId],
) {
    let c = match (ep.sym, is_lower) {
        (Some(s), true) => {
            let sv = VarId(
                u32::try_from(dims + syms.iter().position(|&x| x == s).unwrap_or(0))
                    .unwrap_or(u32::MAX),
            );
            UtvpiConstraint::Diff {
                x: sv,
                y,
                bound: Int::from(-ep.off),
            }
        }
        (Some(s), false) => {
            let sv = VarId(
                u32::try_from(dims + syms.iter().position(|&x| x == s).unwrap_or(0))
                    .unwrap_or(u32::MAX),
            );
            UtvpiConstraint::Diff {
                x: y,
                y: sv,
                bound: Int::from(ep.off),
            }
        }
        (None, true) => UtvpiConstraint::Lower {
            var: y,
            bound: Int::from(ep.off),
        },
        (None, false) => UtvpiConstraint::Upper {
            var: y,
            bound: Int::from(ep.off),
        },
    };
    let _ = solver.add(c);
}
