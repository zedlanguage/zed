//! Turns the unit checker's side tables for one body into runtime rewrites
//! of AST expressions (`design/04-04 §4.7`, `§4.9`, `§4.10`, `§4.11`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units_affine::{CmpStrategy, NumericKind};
use zed_hash::FastHashMap;
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId};
use zed_types::TypeArena;

use super::plan::{cmp_prog, compose, conversion_prog, point_scale_prog};
use super::sigs::carrier_ty;
use super::walk::Site;
use crate::unit_check::{CheckedUnitExpr, E_UNIT_COMPARISON_REJECTED};
use crate::unit_rewrite::{RwConst, RwNode, RwProgram, UnitRewrite};

/// Rewrites, carrier widenings, and diagnostics collected over all bodies.
#[derive(Default)]
pub(super) struct Outcome {
    pub(super) diags: Vec<DiagDoc>,
    pub(super) rewrites: FastHashMap<ExprId, UnitRewrite>,
    /// Expressions whose value a rewrite replaces, with the new carrier.
    pub(super) widen: Vec<(ExprId, NumericKind)>,
}

fn identity() -> RwProgram {
    RwProgram {
        nodes: vec![RwNode::Input(0)],
    }
}

impl Outcome {
    /// Applies `prog` to the value of `eid`, after any rewrite already there.
    fn add_value(&mut self, types: &TypeArena, eid: ExprId, numeric: NumericKind, prog: RwProgram) {
        let carrier = carrier_ty(types, numeric);
        self.widen.push((eid, numeric));
        let next = match self.rewrites.remove(&eid) {
            None => UnitRewrite::Value { carrier, prog },
            Some(mut prev) => {
                let composed = compose(prev.prog(), &prog);
                *prev.prog_mut() = composed;
                prev
            }
        };
        self.rewrites.insert(eid, next);
    }

    fn reject(&mut self, code: &'static str, span: Span, msg: &str) {
        self.diags.push(DiagDoc::error(code, span, msg.to_owned()));
    }
}

/// Records the rewrites one checked body needs.
pub(super) fn translate(
    ast: &AstArena,
    types: &TypeArena,
    sites: &FastHashMap<u32, Site>,
    c: &CheckedUnitExpr,
    out: &mut Outcome,
) {
    for (id, conv) in &c.conversions {
        if let Some(&Site::To { eid, recv }) = sites.get(&id.0) {
            record_conv(types, out, eid, recv, &conv.plan);
        }
    }
    for (id, cmp) in &c.comparisons {
        if let Some(&Site::Cmp { eid, lhs, rhs, op }) = sites.get(&id.0) {
            record_cmp(ast, types, out, (eid, lhs, rhs, op), cmp);
        }
    }
    for (id, scale) in &c.point_scales {
        if let Some(&Site::Bin { eid, numeric: n }) = sites.get(&id.0)
            && let Some(prog) = point_scale_prog(scale, n)
        {
            out.add_value(types, eid, n, prog);
        }
    }
    for (id, text) in &c.unit_reads {
        if let Some(&Site::Units { eid }) = sites.get(&id.0) {
            record_unit_read(types, out, eid, text);
        }
    }
    let mut nth: FastHashMap<u32, usize> = FastHashMap::default();
    for (id, resc) in &c.rescales {
        let k = nth.entry(id.0).or_insert(0);
        let idx = *k;
        *k += 1;
        let conv = &resc.plan.conversion;
        let n = conv.numeric_kind;
        if let Some(Site::Call(args)) = sites.get(&id.0)
            && let Some(&Some(x)) = args.get(idx)
            && let Some(prog) = conversion_prog(&conv.transform, resc.plan.folded_const.as_ref(), n)
        {
            out.add_value(types, x, n, prog);
        }
    }
}

fn record_conv(
    types: &TypeArena,
    out: &mut Outcome,
    eid: ExprId,
    receiver: ExprId,
    plan: &zed_domains::units_affine::ConversionPlan,
) {
    let n = plan.numeric_kind;
    let prog = conversion_prog(&plan.transform, None, n).unwrap_or_else(identity);
    let carrier = carrier_ty(types, n);
    let rw = UnitRewrite::Receiver {
        receiver,
        carrier,
        prog,
    };
    out.rewrites.insert(eid, rw);
}

fn record_cmp(
    ast: &AstArena,
    types: &TypeArena,
    out: &mut Outcome,
    (eid, lhs, rhs, op): (ExprId, ExprId, ExprId, zed_domains::units_affine::CmpKind),
    cmp: &crate::unit_check::CheckedComparison,
) {
    let cross = !matches!(cmp.plan.strategy, CmpStrategy::SameUnit);
    match cmp_prog(&cmp.plan, cmp.folded_bool.filter(|_| cross), op) {
        Ok(Some(prog)) => {
            let carrier = carrier_ty(types, cmp.plan.numeric_kind);
            let rw = UnitRewrite::Compare {
                lhs,
                rhs,
                carrier,
                prog,
            };
            out.rewrites.insert(eid, rw);
        }
        Ok(None) => {}
        Err(msg) => {
            let span = ast.expr_span(eid).unwrap_or_else(Span::synthetic);
            out.reject(E_UNIT_COMPARISON_REJECTED, span, msg);
        }
    }
}

fn record_unit_read(types: &TypeArena, out: &mut Outcome, eid: ExprId, text: &str) {
    let mut prog = RwProgram::default();
    prog.konst(RwConst::Str(text.to_owned()));
    let carrier = types.str_ty;
    out.rewrites
        .insert(eid, UnitRewrite::Static { carrier, prog });
}
