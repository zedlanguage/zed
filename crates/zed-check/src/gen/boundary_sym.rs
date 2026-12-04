//! Symbolic 1D and multi-dimensional UTVPI `#assertEmpty` boundary coverage
//! and symbolic boundary-collision verification (`design/03-04 §4.1–§4.2`).
//!
//! Replaces fixed `SYM_UB` sentinels with exact `zed-domains` [`UtvpiSolver`]
//! constraints over target coordinates `(y_0, ..., y_{d-1})` and free symbolic
//! parameters `(n, m, lo, hi, ...)`.

use zed_domains::{UtvpiConstraint, UtvpiSolution, UtvpiSolver, VarId};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_syntax::ast::{AstArena, BinOp, Expr, ExprId, IndexKey, RangeKind, UnaryOp};

use crate::gen_check::boundary::MultiDimObligation;
use crate::gen_check::boundary_expr::{SymAxisInterval, SymEndpoint};
use crate::lit::parse_int_lexeme;

/// Multi-dimensional (or 1D symbolic) boundary box with [`SymAxisInterval`] bounds.
#[derive(Clone, Debug)]
pub struct SymBoundaryBox {
    /// Inclusive symbolic bounds per axis.
    pub axes: Vec<SymAxisInterval>,
    /// Source span of the boundary declaration.
    pub span: Span,
}

/// Shifted target box `S_0 x ... x S_{d-1}` demanded by a self-read over domain `D`.
#[derive(Clone, Debug)]
pub struct SymReadDemand {
    /// Domain box `D`.
    pub domain: Vec<SymAxisInterval>,
    /// Shifted target box `φ(D)`.
    pub target: Vec<SymAxisInterval>,
    /// Source span of the read.
    pub span: Span,
}

#[derive(Clone, Debug)]
struct SymPieceAxis {
    los: Vec<SymEndpoint>,
    his: Vec<SymEndpoint>,
}

impl SymPieceAxis {
    fn new(iv: SymAxisInterval) -> Self {
        Self {
            los: vec![iv.lo],
            his: vec![iv.hi],
        }
    }

    fn add_lo(&mut self, ep: SymEndpoint) -> bool {
        if self.his.iter().any(|h| h.sym == ep.sym && ep.off > h.off) {
            return false;
        }
        if let Some(existing) = self.los.iter_mut().find(|l| l.sym == ep.sym) {
            existing.off = existing.off.max(ep.off);
        } else {
            self.los.push(ep);
        }
        true
    }

    fn add_hi(&mut self, ep: SymEndpoint) -> bool {
        if self.los.iter().any(|l| l.sym == ep.sym && l.off > ep.off) {
            return false;
        }
        if let Some(existing) = self.his.iter_mut().find(|h| h.sym == ep.sym) {
            existing.off = existing.off.min(ep.off);
        } else {
            self.his.push(ep);
        }
        true
    }

    fn disjoint_from(&self, cut: SymAxisInterval) -> bool {
        self.los
            .iter()
            .any(|l| l.sym == cut.hi.sym && l.off > cut.hi.off)
            || self
                .his
                .iter()
                .any(|h| h.sym == cut.lo.sym && cut.lo.off > h.off)
    }
}

/// Checks symbolic multi-dimensional read obligation `target \ (domain ∪ boundaries ∪ prior) == ∅`
/// using syntactic same-symbol tightening and `UtvpiSolver` over coordinates and symbols.
#[must_use]
pub fn check_sym_read_obligation(
    boundaries: &[SymBoundaryBox],
    prior_pieces: &[SymBoundaryBox],
    read: &SymReadDemand,
) -> MultiDimObligation {
    let dims = read.domain.len();
    if dims == 0 || dims != read.target.len() {
        return MultiDimObligation {
            span: read.span,
            discharged: false,
            counterexample: None,
        };
    }
    let base_piece: Vec<SymPieceAxis> = read
        .target
        .iter()
        .map(|&iv| SymPieceAxis::new(iv))
        .collect();
    for (axis, &d_ax) in read.domain.iter().enumerate() {
        for (is_add_lo, ep) in [(false, d_ax.lo.shifted(-1)), (true, d_ax.hi.shifted(1))] {
            let mut face = base_piece.clone();
            let ok = if is_add_lo {
                face[axis].add_lo(ep)
            } else {
                face[axis].add_hi(ep)
            };
            if ok
                && let Some(witness) =
                    find_uncovered_sym_point(face, &read.domain, boundaries, prior_pieces)
            {
                return MultiDimObligation {
                    span: read.span,
                    discharged: false,
                    counterexample: Some(witness),
                };
            }
        }
    }
    MultiDimObligation {
        span: read.span,
        discharged: true,
        counterexample: None,
    }
}

fn find_uncovered_sym_point(
    initial: Vec<SymPieceAxis>,
    domain: &[SymAxisInterval],
    boundaries: &[SymBoundaryBox],
    prior_pieces: &[SymBoundaryBox],
) -> Option<Vec<i64>> {
    let dims = initial.len();
    let mut cuts: Vec<&[SymAxisInterval]> = boundaries
        .iter()
        .chain(prior_pieces.iter())
        .filter(|c| c.axes.len() == dims && !c.axes.iter().any(|a| a.is_statically_empty()))
        .map(|c| c.axes.as_slice())
        .collect();
    cuts.sort_by(|a, b| {
        a.iter()
            .zip(*b)
            .map(|(x, y)| (x.lo.sym.map(|s| s.0), x.lo.off).cmp(&(y.lo.sym.map(|s| s.0), y.lo.off)))
            .find(|&ord| ord != std::cmp::Ordering::Equal)
            .unwrap_or(std::cmp::Ordering::Equal)
    });

    let mut pending = vec![initial];
    for cut in cuts {
        let mut next = Vec::new();
        for piece in pending {
            if next.len() >= 256 {
                next.push(piece);
                continue;
            }
            subtract_sym_box(piece, cut, &mut next);
        }
        pending = next;
        if pending.is_empty() {
            return None;
        }
    }
    pending
        .iter()
        .find_map(|p| solve_sym_piece_utvpi(p, domain))
}

fn subtract_sym_box(
    piece: Vec<SymPieceAxis>,
    cut: &[SymAxisInterval],
    out: &mut Vec<Vec<SymPieceAxis>>,
) {
    if piece
        .iter()
        .zip(cut)
        .any(|(p_ax, &c_ax)| p_ax.disjoint_from(c_ax))
    {
        out.push(piece);
        return;
    }
    let mut rem = piece;
    for (d, &c_ax) in cut.iter().enumerate() {
        let mut left = rem.clone();
        if left[d].add_hi(c_ax.lo.shifted(-1)) {
            out.push(left);
        }
        let mut right = rem.clone();
        if right[d].add_lo(c_ax.hi.shifted(1)) {
            out.push(right);
        }
        let _ = rem[d].add_lo(c_ax.lo);
        let _ = rem[d].add_hi(c_ax.hi);
    }
}

fn solve_sym_piece_utvpi(piece: &[SymPieceAxis], domain: &[SymAxisInterval]) -> Option<Vec<i64>> {
    let dims = piece.len();
    let mut syms: Vec<SymId> = Vec::new();
    let mut push_sym = |ep: SymEndpoint| {
        if let Some(s) = ep.sym
            && !syms.contains(&s)
        {
            syms.push(s);
        }
    };
    for ax in piece {
        ax.los.iter().chain(&ax.his).for_each(|&ep| push_sym(ep));
    }
    for &d_ax in domain {
        push_sym(d_ax.lo);
        push_sym(d_ax.hi);
    }
    let mut solver = UtvpiSolver::new(dims + syms.len());
    for (axis, ax) in piece.iter().enumerate() {
        let y_var = VarId(u32::try_from(axis).unwrap_or(u32::MAX));
        ax.los
            .iter()
            .for_each(|&lo| add_bound_ep(&mut solver, y_var, lo, true, dims, &syms));
        ax.his
            .iter()
            .for_each(|&hi| add_bound_ep(&mut solver, y_var, hi, false, dims, &syms));
    }
    if domain
        .iter()
        .any(|&iv| !add_sym_interval_non_empty(&mut solver, iv, dims, &syms))
    {
        return None;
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

fn sym_var_id(dims: usize, syms: &[SymId], s: SymId) -> VarId {
    let pos = syms.iter().position(|&x| x == s).unwrap_or(0);
    VarId(u32::try_from(dims + pos).unwrap_or(u32::MAX))
}

fn add_sym_interval_non_empty(
    solver: &mut UtvpiSolver,
    iv: SymAxisInterval,
    dims: usize,
    syms: &[SymId],
) -> bool {
    let diff = Int::from(iv.hi.off - iv.lo.off);
    let c = match (iv.lo.sym, iv.hi.sym) {
        (None, None) => return iv.lo.off <= iv.hi.off,
        (Some(a), Some(b)) if a == b => return iv.lo.off <= iv.hi.off,
        (Some(a), Some(b)) => UtvpiConstraint::Diff {
            x: sym_var_id(dims, syms, a),
            y: sym_var_id(dims, syms, b),
            bound: diff,
        },
        (None, Some(b)) => UtvpiConstraint::Lower {
            var: sym_var_id(dims, syms, b),
            bound: Int::from(iv.lo.off - iv.hi.off),
        },
        (Some(a), None) => UtvpiConstraint::Upper {
            var: sym_var_id(dims, syms, a),
            bound: diff,
        },
    };
    let _ = solver.add(c);
    true
}

fn add_bound_ep(
    solver: &mut UtvpiSolver,
    y_var: VarId,
    ep: SymEndpoint,
    is_lower: bool,
    dims: usize,
    syms: &[SymId],
) {
    let c = match (ep.sym, is_lower) {
        (Some(s), true) => UtvpiConstraint::Diff {
            x: sym_var_id(dims, syms, s),
            y: y_var,
            bound: Int::from(-ep.off),
        },
        (Some(s), false) => UtvpiConstraint::Diff {
            x: y_var,
            y: sym_var_id(dims, syms, s),
            bound: Int::from(ep.off),
        },
        (None, true) => UtvpiConstraint::Lower {
            var: y_var,
            bound: Int::from(ep.off),
        },
        (None, false) => UtvpiConstraint::Upper {
            var: y_var,
            bound: Int::from(ep.off),
        },
    };
    let _ = solver.add(c);
}

/// Returns a witness coordinate if symbolic boxes `a` and `b` can intersect.
pub(crate) fn check_sym_box_overlap(
    a: &[SymAxisInterval],
    b: &[SymAxisInterval],
) -> Option<Vec<i64>> {
    if a.is_empty()
        || a.len() != b.len()
        || a.iter().any(|x| x.is_statically_empty())
        || b.iter().any(|x| x.is_statically_empty())
    {
        return None;
    }
    let mut inter = Vec::with_capacity(a.len());
    for (&pa, &ca) in a.iter().zip(b) {
        let mut ax = SymPieceAxis::new(pa);
        if ax.add_lo(ca.lo) && ax.add_hi(ca.hi) {
            inter.push(ax);
        } else {
            return None;
        }
    }
    solve_sym_piece_utvpi(&inter, &[])
}

fn has_sym_axis(axes: &[SymAxisInterval]) -> bool {
    axes.iter()
        .any(|a| a.lo.sym.is_some() || a.hi.sym.is_some())
}

/// Checks whether any symbolic boundary box overlaps another boundary box
/// (constant-only lists are handled by the `O(B log^d B)` constant sweep).
pub(crate) fn check_sym_boundary_collisions(
    boundaries: &[SymBoundaryBox],
) -> Vec<(Span, Vec<i64>)> {
    if !boundaries.iter().any(|b| has_sym_axis(&b.axes)) {
        return Vec::new();
    }
    let mut out = Vec::new();
    for (j, cur) in boundaries.iter().enumerate() {
        let cur_sym = has_sym_axis(&cur.axes);
        for prev in &boundaries[..j] {
            if !cur_sym && !has_sym_axis(&prev.axes) {
                continue;
            }
            if let Some(witness) = check_sym_box_overlap(&prev.axes, &cur.axes) {
                out.push((cur.span, witness));
                break;
            }
        }
    }
    out
}

/// Checks whether single-point `pt` (1D) is guaranteed covered by `boundaries` or `prior_pieces`.
pub(crate) fn is_1d_sym_point_covered(
    pt: SymEndpoint,
    boundaries: &[SymBoundaryBox],
    prior_pieces: &[SymBoundaryBox],
) -> bool {
    let ax = SymPieceAxis::new(SymAxisInterval { lo: pt, hi: pt });
    find_uncovered_sym_point(vec![ax], &[], boundaries, prior_pieces).is_none()
}

enum EpOp {
    Eval(ExprId),
    Neg,
    Add,
    Sub,
}

/// Iteratively extracts a [`SymEndpoint`] (`c`, `sym`, `sym + c`, `c + sym`,
/// `sym - c`, and nested constant/affine combinations) with zero recursion.
#[must_use]
pub fn extract_sym_endpoint(
    arena: &AstArena,
    interner: &Interner,
    root: ExprId,
) -> Option<SymEndpoint> {
    let mut ops = vec![EpOp::Eval(root)];
    let mut vals: Vec<SymEndpoint> = Vec::new();
    while let Some(op) = ops.pop() {
        eval_sym_ep_op(arena, interner, op, &mut ops, &mut vals)?;
    }
    vals.pop()
}

fn eval_sym_ep_op(
    arena: &AstArena,
    interner: &Interner,
    op: EpOp,
    ops: &mut Vec<EpOp>,
    vals: &mut Vec<SymEndpoint>,
) -> Option<()> {
    match op {
        EpOp::Eval(id) => match arena.expr(id)? {
            Expr::Int(sym) => {
                let v = parse_int_lexeme(interner.resolve(*sym)?, false)?.to_i64()?;
                vals.push(SymEndpoint::constant(i128::from(v)));
            }
            Expr::Name(sym) => vals.push(SymEndpoint {
                sym: Some(*sym),
                off: 0,
            }),
            Expr::Unary {
                op: UnaryOp::Neg,
                operand,
            } => ops.extend([EpOp::Neg, EpOp::Eval(*operand)]),
            Expr::Binary {
                op: op_k @ (BinOp::Add | BinOp::Sub),
                lhs,
                rhs,
            } => {
                let tag = if *op_k == BinOp::Add {
                    EpOp::Add
                } else {
                    EpOp::Sub
                };
                ops.extend([tag, EpOp::Eval(*rhs), EpOp::Eval(*lhs)]);
            }
            _ => return None,
        },
        EpOp::Neg => {
            let v = vals.pop()?;
            if v.sym.is_some() {
                return None;
            }
            vals.push(SymEndpoint::constant(v.off.saturating_neg()));
        }
        EpOp::Add => {
            let (rhs, lhs) = (vals.pop()?, vals.pop()?);
            let sym = match (lhs.sym, rhs.sym) {
                (None, s) | (s, None) => s,
                (Some(_), Some(_)) => return None,
            };
            vals.push(SymEndpoint {
                sym,
                off: lhs.off.saturating_add(rhs.off),
            });
        }
        EpOp::Sub => {
            let (rhs, lhs) = (vals.pop()?, vals.pop()?);
            if rhs.sym.is_some() {
                return None;
            }
            vals.push(SymEndpoint {
                sym: lhs.sym,
                off: lhs.off.saturating_sub(rhs.off),
            });
        }
    }
    Some(())
}

/// Extracts an inclusive [`SymAxisInterval`] from an [`IndexKey`] (`expr` point
/// or `start..<end` / `start..=end` finite range).
#[must_use]
pub fn extract_index_key_sym_interval(
    arena: &AstArena,
    interner: &Interner,
    key: IndexKey,
) -> Option<SymAxisInterval> {
    match key {
        IndexKey::Expr { expr, .. } => {
            let pt = extract_sym_endpoint(arena, interner, expr)?;
            Some(SymAxisInterval { lo: pt, hi: pt })
        }
        IndexKey::Bound { iter, .. } => {
            let Expr::Range {
                start,
                kind,
                end: Some(end_e),
            } = arena.expr(iter)?
            else {
                return None;
            };
            let lo = extract_sym_endpoint(arena, interner, *start)?;
            let raw_hi = extract_sym_endpoint(arena, interner, *end_e)?;
            let hi = if *kind == RangeKind::Below {
                raw_hi.shifted(-1)
            } else {
                raw_hi
            };
            Some(SymAxisInterval { lo, hi })
        }
    }
}
