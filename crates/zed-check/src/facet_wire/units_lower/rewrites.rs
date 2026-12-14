//! Turns the unit checker's side tables for one body into runtime rewrites
//! of AST expressions (`design/04-04 §4.7`, `§4.9`, `§4.10`, `§4.11`).

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_domains::units::UnitForm;
use zed_domains::units_affine::{CmpStrategy, NumericKind};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::DefId;
use zed_span::Span;
use zed_syntax::ast::{AstArena, ExprId};
use zed_types::TypeArena;

use super::plan::{cmp_prog, compose, conversion_prog, point_scale_prog};
use super::sigs::{Shared, TupleElemUnit, UnitCallee, carrier_ty};
use super::walk::{Lowered, Site};
use crate::env::TypedUnit;
use crate::unit_check::{CheckedUnitExpr, E_UNIT_COMPARISON_REJECTED, QuantityType, UnitCheckEnv};
use crate::unit_rewrite::{RwConst, RwNode, RwProgram, UnitRewrite};

/// Rewrites, carrier widenings, and diagnostics collected over all bodies.
#[derive(Default)]
pub(super) struct Outcome {
    pub(super) diags: Vec<DiagDoc>,
    pub(super) rewrites: FastHashMap<ExprId, UnitRewrite>,
    /// Expressions whose value a rewrite replaces, with the new carrier.
    pub(super) widen: Vec<(ExprId, NumericKind)>,
    pub(super) def_units: FastHashMap<DefId, String>,
    pub(super) expr_units: FastHashMap<ExprId, String>,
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

pub(super) fn format_qty_unit(
    env: &UnitCheckEnv,
    q: &QuantityType,
    interner: &Interner,
) -> Option<String> {
    let u = q.effective_unit();
    if u.is_dimensionless_unkinded() {
        return None;
    }
    let base = env.format_unit_diag(&u, interner);
    match u.form {
        UnitForm::Point { .. } => Some(format!("{base} (affine)")),
        UnitForm::Linear | UnitForm::Log { .. } => Some(base),
    }
}

fn format_tuple_elem(
    env: &UnitCheckEnv,
    elem: &Option<TupleElemUnit>,
    interner: &Interner,
) -> (String, bool) {
    match elem {
        Some(TupleElemUnit::Scalar(q) | TupleElemUnit::CotangentScaled { base: q, .. }) => {
            match format_qty_unit(env, q, interner) {
                Some(s) => (s, true),
                None => ("1".to_owned(), false),
            }
        }
        Some(TupleElemUnit::Nested(inner)) => {
            let mut any = false;
            let parts: Vec<String> = inner
                .iter()
                .map(|e| {
                    let (s, has) = format_tuple_elem(env, e, interner);
                    any |= has;
                    s
                })
                .collect();
            (format!("({})", parts.join(", ")), any)
        }
        None => ("_".to_owned(), false),
    }
}

fn format_callee_unit(env: &UnitCheckEnv, c: &UnitCallee, interner: &Interner) -> Option<String> {
    let mut has_unit = false;
    let params: Vec<String> = c
        .slot_sig
        .iter()
        .map(|slot| {
            let s = slot
                .and_then(|idx| c.param_q.get(idx))
                .and_then(|pq| format_qty_unit(env, pq, interner));
            match s {
                Some(u) => {
                    has_unit = true;
                    u
                }
                None => "_".to_owned(),
            }
        })
        .collect();
    let ret_s = if let Some(rq) = &c.ret {
        match format_qty_unit(env, rq, interner) {
            Some(u) => {
                has_unit = true;
                u
            }
            None => "1".to_owned(),
        }
    } else if let Some(tups) = &c.tuple_ret {
        let mut tparts = Vec::with_capacity(tups.len());
        for t in tups {
            let (s, any) = format_tuple_elem(env, t, interner);
            has_unit |= any;
            tparts.push(s);
        }
        format!("({})", tparts.join(", "))
    } else {
        "1".to_owned()
    };
    has_unit.then(|| format!("({}) -> {ret_s}", params.join(", ")))
}

pub(super) fn record_shared_units(sh: &Shared<'_>, env: &UnitCheckEnv, out: &mut Outcome) {
    for (&def_id, qty) in &sh.param_units {
        if let Some(u) = format_qty_unit(env, qty, sh.interner) {
            out.def_units.insert(def_id, u);
        }
    }
    for (&def_id, qty) in &sh.values {
        if let Some(u) = format_qty_unit(env, qty, sh.interner) {
            out.def_units.insert(def_id, u);
        }
    }
    for (&def_id, callee) in &sh.callees {
        if let Some(u) = format_callee_unit(env, callee, sh.interner) {
            out.def_units.insert(def_id, u);
        }
    }
    for (&eid, callee) in &sh.ad_expr_callees {
        if let Some(u) = format_callee_unit(env, callee, sh.interner) {
            out.expr_units.insert(eid, u);
        }
    }
    for (&def_id, &(init_eid, _, _)) in &sh.local_inits {
        if let Some(u) = out.expr_units.get(&init_eid).cloned() {
            out.def_units.entry(def_id).or_insert(u);
        }
    }
    for &(def_id, init_eid) in &sh.top_fn_bindings {
        if let Some(u) = out.expr_units.get(&init_eid).cloned() {
            out.def_units.entry(def_id).or_insert(u);
        }
    }
}

pub(super) fn record_body_units(
    env: &UnitCheckEnv,
    interner: &Interner,
    low: &Lowered,
    c: &CheckedUnitExpr,
    out: &mut Outcome,
) {
    for &(eid, uid) in &low.expr_nodes {
        if let Some(q) = c.node_quantities.get(&uid)
            && let Some(u) = format_qty_unit(env, q, interner)
        {
            out.expr_units.entry(eid).or_insert(u);
        }
    }
    for &(def_id, sym) in &low.sym_defs {
        if let Some(q) = c.bound_vars.get(&sym)
            && let Some(u) = format_qty_unit(env, q, interner)
        {
            out.def_units.entry(def_id).or_insert(u);
        }
    }
}

impl TypedUnit {
    /// Returns the checked physical unit display string for definition `def`, if non-unitless.
    #[must_use]
    pub fn def_unit(&self, def: DefId) -> Option<&str> {
        self.def_units.get(&def).map(String::as_str)
    }

    /// Returns the checked physical unit display string for expression `expr`, if non-unitless.
    #[must_use]
    pub fn expr_unit(&self, expr: ExprId) -> Option<&str> {
        self.expr_units.get(&expr).map(String::as_str)
    }
}
