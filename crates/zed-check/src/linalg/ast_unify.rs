//! Isolated `O(rank)` per-call shape unification plus single-pass end-of-body
//! `O((V + E) log V)` cross-call constraint tracking for [`super::ast_eval`].

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::shapes::{AffineSize, ShapeAxis, ShapeUnifier, SizeExpr, SizeVarId, TensorShape};
use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_span::Span;

use crate::tensor::ops::shape_error_to_diag;
use crate::tensor::units::TensorType;

use super::einsum::EinsumSpec;

/// Isolated `O(rank)` per-call shape unifier preventing `O(n^2)` constraint
/// re-solving across repeated calls while preserving exact single-call soundness.
pub(super) struct CallUnifierMap {
    pub(super) local: ShapeUnifier,
    to_local: FastHashMap<SizeVarId, SizeVarId>,
    to_orig: Vec<SizeVarId>,
}

impl CallUnifierMap {
    pub(super) fn new() -> Self {
        Self {
            local: ShapeUnifier::new(),
            to_local: FastHashMap::default(),
            to_orig: Vec::new(),
        }
    }

    fn intern_local(&mut self, orig: SizeVarId) -> SizeVarId {
        if let Some(&loc) = self.to_local.get(&orig) {
            return loc;
        }
        let loc = self.local.fresh_var();
        self.to_local.insert(orig, loc);
        self.to_orig.push(orig);
        loc
    }

    pub(super) fn remap_expr(
        &mut self,
        expr: &SizeExpr,
        resolved: &FastHashMap<SizeVarId, Int>,
    ) -> SizeExpr {
        match expr {
            SizeExpr::Affine(aff) => {
                let mut constant = aff.constant.clone();
                let mut terms = Vec::with_capacity(aff.terms.len());
                for (v, c) in &aff.terms {
                    if let Some(val) = resolved.get(v) {
                        constant = constant.add(&c.mul(val));
                    } else {
                        terms.push((self.intern_local(*v), c.clone()));
                    }
                }
                SizeExpr::Affine(AffineSize::new(constant, terms))
            }
            SizeExpr::Wildcard(v) => match resolved.get(v) {
                Some(val) => SizeExpr::Affine(AffineSize::constant(val.clone())),
                None => SizeExpr::Wildcard(self.intern_local(*v)),
            },
            SizeExpr::NonLinear(nl) => SizeExpr::NonLinear(nl.clone()),
        }
    }

    pub(super) fn remap_tensor(
        &mut self,
        t: &TensorType,
        resolved: &FastHashMap<SizeVarId, Int>,
    ) -> TensorType {
        let axes = t
            .shape
            .axes
            .iter()
            .map(|a| ShapeAxis {
                name: a.name,
                extent: self.remap_expr(&a.extent, resolved),
            })
            .collect();
        TensorType {
            carrier: t.carrier,
            shape: TensorShape { axes },
            leaf_unit: t.leaf_unit.clone(),
            level_units: t.level_units.clone(),
        }
    }

    pub(super) fn commit_solution(
        &self,
        sol: &zed_domains::shapes::ShapeSolution,
        out: &mut TensorType,
        resolved: &mut FastHashMap<SizeVarId, Int>,
    ) {
        for (idx, &orig) in self.to_orig.iter().enumerate() {
            let loc = SizeVarId(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(val) = sol.resolved_const(&SizeExpr::var(loc)) {
                resolved.insert(orig, val);
            }
        }
        for axis in &mut out.shape.axes {
            axis.extent = unmap_expr(&axis.extent, &self.to_orig, resolved);
        }
    }

    /// Solves the local call constraints, propagating any contradiction (`2*n == 3`,
    /// `m + 5 == 2`, `m == n && m == n + 1`, etc.), caches newly resolved constants,
    /// and unmaps local variable IDs back to the declaration's variable namespace.
    pub(super) fn commit_and_unmap(
        &self,
        out: &mut TensorType,
        resolved: &mut FastHashMap<SizeVarId, Int>,
        span: Span,
    ) -> Result<(), Box<DiagDoc>> {
        if self.to_orig.is_empty() {
            return Ok(());
        }
        let sol = self
            .local
            .solve()
            .map_err(|e| Box::new(shape_error_to_diag(e, span)))?;
        self.commit_solution(&sol, out, resolved);
        Ok(())
    }
}

fn unmap_expr(
    expr: &SizeExpr,
    to_orig: &[SizeVarId],
    resolved: &FastHashMap<SizeVarId, Int>,
) -> SizeExpr {
    match expr {
        SizeExpr::Affine(aff) => {
            let mut constant = aff.constant.clone();
            let mut terms = Vec::with_capacity(aff.terms.len());
            for (loc, c) in &aff.terms {
                let orig = to_orig.get(loc.0 as usize).copied().unwrap_or(*loc);
                if let Some(val) = resolved.get(&orig) {
                    constant = constant.add(&c.mul(val));
                } else {
                    terms.push((orig, c.clone()));
                }
            }
            SizeExpr::Affine(AffineSize::new(constant, terms))
        }
        SizeExpr::Wildcard(loc) => {
            let orig = to_orig.get(loc.0 as usize).copied().unwrap_or(*loc);
            match resolved.get(&orig) {
                Some(val) => SizeExpr::Affine(AffineSize::constant(val.clone())),
                None => SizeExpr::Wildcard(orig),
            }
        }
        SizeExpr::NonLinear(nl) => SizeExpr::NonLinear(nl.clone()),
    }
}

/// Deduplicated cross-call symbolic constraint recorder solved once at the end
/// of each declaration in `O((V + E) log V)`.
#[derive(Default)]
pub(super) struct ConstraintTracker {
    pub(super) resolved_consts: FastHashMap<SizeVarId, Int>,
    seen_eqs: FastHashSet<(SizeExpr, SizeExpr)>,
    last_span: Option<Span>,
}

impl ConstraintTracker {
    pub(super) fn record_eq(
        &mut self,
        unifier: &mut ShapeUnifier,
        lhs: &SizeExpr,
        rhs: &SizeExpr,
        span: Span,
    ) {
        if lhs == rhs {
            return;
        }
        if self.seen_eqs.insert((lhs.clone(), rhs.clone())) {
            self.last_span = Some(span);
            let _ = unifier.unify_size(0, lhs, rhs);
        }
    }

    pub(super) fn record_binary_eqs(
        &mut self,
        unifier: &mut ShapeUnifier,
        name: &str,
        a: &TensorType,
        b: &TensorType,
        span: Span,
    ) {
        let (ar, br) = (a.shape.rank(), b.shape.rank());
        match name {
            "matmul" if ar >= 2 && br == ar => {
                for i in 0..(ar - 2) {
                    self.record_eq(
                        unifier,
                        &a.shape.axes[i].extent,
                        &b.shape.axes[i].extent,
                        span,
                    );
                }
                self.record_eq(
                    unifier,
                    &a.shape.axes[ar - 1].extent,
                    &b.shape.axes[br - 2].extent,
                    span,
                );
            }
            "matvec" if ar >= 2 && br + 1 == ar => {
                for i in 0..(ar - 2) {
                    self.record_eq(
                        unifier,
                        &a.shape.axes[i].extent,
                        &b.shape.axes[i].extent,
                        span,
                    );
                }
                self.record_eq(
                    unifier,
                    &a.shape.axes[ar - 1].extent,
                    &b.shape.axes[br - 1].extent,
                    span,
                );
            }
            "dot" if ar == br => {
                for (la, ra) in a.shape.axes.iter().zip(&b.shape.axes) {
                    self.record_eq(unifier, &la.extent, &ra.extent, span);
                }
            }
            "cross" if ar == 1 && br == 1 => {
                self.record_eq(
                    unifier,
                    &a.shape.axes[0].extent,
                    &b.shape.axes[0].extent,
                    span,
                );
            }
            "cross3" | "cross7" if ar == 1 && br == 1 => {
                let dim = SizeExpr::from_usize(if name == "cross7" { 7 } else { 3 });
                self.record_eq(unifier, &a.shape.axes[0].extent, &dim, span);
                self.record_eq(unifier, &b.shape.axes[0].extent, &dim, span);
            }
            "solve" if ar >= 2 && ar.is_multiple_of(2) && br >= ar / 2 => {
                let half = ar / 2;
                for i in 0..half {
                    self.record_eq(
                        unifier,
                        &a.shape.axes[i].extent,
                        &a.shape.axes[i + half].extent,
                        span,
                    );
                    self.record_eq(
                        unifier,
                        &a.shape.axes[i].extent,
                        &b.shape.axes[i].extent,
                        span,
                    );
                }
            }
            _ => {}
        }
    }

    pub(super) fn record_unary_eqs(
        &mut self,
        unifier: &mut ShapeUnifier,
        name: &str,
        a: &TensorType,
        span: Span,
    ) {
        let r = a.shape.rank();
        if name == "inv" && r >= 2 && r.is_multiple_of(2) {
            let half = r / 2;
            for i in 0..half {
                self.record_eq(
                    unifier,
                    &a.shape.axes[i].extent,
                    &a.shape.axes[i + half].extent,
                    span,
                );
            }
        } else if matches!(name, "cholesky" | "trace" | "det") && r == 2 {
            self.record_eq(
                unifier,
                &a.shape.axes[0].extent,
                &a.shape.axes[1].extent,
                span,
            );
        }
    }

    pub(super) fn record_einsum_eqs(
        &mut self,
        unifier: &mut ShapeUnifier,
        spec: &EinsumSpec,
        ops: &[&TensorType],
        span: Span,
    ) {
        let mut first: FastHashMap<u8, SizeExpr> = FastHashMap::default();
        for (op, labels) in ops.iter().zip(&spec.input_labels) {
            for (axis_i, &lbl) in labels.iter().enumerate() {
                let ext = &op.shape.axes[axis_i].extent;
                if let Some(prev) = first.get(&lbl) {
                    self.record_eq(unifier, prev, ext, span);
                } else {
                    first.insert(lbl, ext.clone());
                }
            }
        }
    }

    pub(super) fn record_entrywise_eqs(
        &mut self,
        unifier: &mut ShapeUnifier,
        lhs: &TensorType,
        rhs: &TensorType,
        span: Span,
    ) {
        for (la, ra) in lhs.shape.axes.iter().zip(&rhs.shape.axes) {
            self.record_eq(unifier, &la.extent, &ra.extent, span);
        }
    }

    /// Runs a single `O((V + E) log V)` global solve over accumulated cross-call
    /// equalities.
    pub(super) fn finalize(&self, unifier: &ShapeUnifier, diags: &mut Vec<DiagDoc>) {
        if self.seen_eqs.is_empty() {
            return;
        }
        let span = self.last_span.unwrap_or_else(Span::synthetic);
        if let Err(err) = unifier.solve() {
            diags.push(shape_error_to_diag(err, span));
        }
    }
}
