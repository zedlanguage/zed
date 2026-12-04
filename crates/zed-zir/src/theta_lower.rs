//! RVSDG `NodeKind::Theta` lowering for validated [`ThetaLoopPlan`] descriptors
//! (`design/03-04 §4.1–§4.4`, `design/05-01`, `R4-01a/gen-zir`).

use zed_ds::Id;
use zed_hash::Digest;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use crate::builder::ParamSpec;
use crate::error::ZirError;
use crate::facts::{CostHint, EdgeFact, Purity, ZirType};
use crate::hash::alpha_hash_module;
use crate::ir::{
    ConstId, ConstVal, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind, PrimOp, Region, RegionId,
    RegionKind, ValueDef, ValueId, ValueOrigin, ZirModule, arena_push, checked_u32,
};
use crate::rc_insert::{ModuleRcPlan, apply_alias_facts, plan_module_rc};
use crate::rc_verify::verify_rc_balance;
use crate::theta::ThetaLoopPlan;
use crate::theta_hash::compute_theta_lowered_digest;
use crate::theta_lower_body::{ThetaFacts, build_driver_body, build_key_only_fam_fn, pure_fact};
use crate::theta_validate::{ThetaError, validate_theta_plan};
use crate::validate::validate_module;

/// Complete lowered RVSDG `Theta` bundle produced by [`lower_theta_plan_to_zir`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThetaLoweredIr {
    /// Original validated `ThetaLoopPlan`.
    pub plan: ThetaLoopPlan,
    /// Driver function executing the structured `Gamma`/`Theta` loop.
    pub driver_fn: FuncId,
    /// Emitted RVSDG `NodeKind::Theta` node handle inside [`Self::driver_fn`].
    pub theta_node: NodeId,
    /// Emitted `RegionKind::ThetaBody` region owned by [`Self::theta_node`].
    pub theta_body: RegionId,
    /// Optional parallel `fam` helper for Law-15 key-only step-locals.
    pub key_only_fam_fn: Option<FuncId>,
    /// Interned `#skippedByBreak` sentinel atom symbol used in checkpoint `Gamma`s.
    pub skipped_atom: SymId,
    /// Interned `#outOfBounds` sentinel atom symbol used on zero-step `while` exits.
    pub oob_atom: SymId,
    /// Verified static Perceus RC plan (`verify_rc_balance == Ok(())`).
    pub rc_plan: ModuleRcPlan,
    /// Framed BLAKE3-256 digest over `(plan.digest, driver_fn, key_only_fam_fn, alpha_hash_module)`.
    pub digest: Digest,
}

impl ThetaLoweredIr {
    /// Returns `true` iff both `plan` and `digest` match recomputed α-invariant hashes.
    #[must_use]
    pub fn verify_digest(&self, module: &ZirModule, interner: &Interner) -> bool {
        self.plan.verify_digest(interner)
            && alpha_hash_module(module, interner).is_ok_and(|h| {
                self.digest
                    == compute_theta_lowered_digest(
                        self.plan.digest,
                        self.driver_fn,
                        self.key_only_fam_fn,
                        h,
                    )
            })
    }
}

/// Validates `plan` and appends a verified RVSDG `NodeKind::Theta` loop (with
/// pre-step `while` guard, ordered `U_1..U_k` checkpoint `Gamma` barriers,
/// `#skippedByBreak` / `#outOfBounds` sentinels, post-step `until` continuation,
/// and optional Law-15 key-only `fam` helper) directly into `module`.
///
/// Guarantees `validate_module`, `plan_module_rc`, `apply_alias_facts`, and
/// `verify_rc_balance` all succeed on `module`.
pub fn lower_theta_plan_to_zir(
    module: &mut ZirModule,
    plan: &ThetaLoopPlan,
    interner: &mut Interner,
) -> Result<ThetaLoweredIr, ThetaError> {
    validate_theta_plan(plan)?;
    if !plan.verify_digest(interner) {
        return Err(ThetaError::DigestMismatch);
    }

    let skipped_atom = interner.intern("skippedByBreak");
    let oob_atom = interner.intern("outOfBounds");
    let facts = ThetaFacts::from_plan(plan, skipped_atom, oob_atom);
    let span = plan.span;

    let key_only_fam_fn = if plan.key_only_split.enabled {
        let mut app = ZirAppender::new(module);
        let fid = build_key_only_fam_fn(&mut app, plan, interner, span);
        app.take_err()?;
        Some(fid)
    } else {
        None
    };

    let (driver_fn, theta_node, theta_body) = {
        let mut app = ZirAppender::new(module);
        let out = build_driver_fn(
            &mut app,
            plan,
            &facts,
            skipped_atom,
            oob_atom,
            interner,
            span,
        );
        app.take_err()?;
        out
    };

    if module.entry.is_none() {
        module.entry = Some(driver_fn);
    }

    validate_module(module)?;
    let rc_plan = plan_module_rc(module)?;
    apply_alias_facts(module, &rc_plan);
    verify_rc_balance(module, &rc_plan)?;

    let mod_hash = alpha_hash_module(module, interner)?;
    let digest = compute_theta_lowered_digest(plan.digest, driver_fn, key_only_fam_fn, mod_hash);

    Ok(ThetaLoweredIr {
        plan: plan.clone(),
        driver_fn,
        theta_node,
        theta_body,
        key_only_fam_fn,
        skipped_atom,
        oob_atom,
        rc_plan,
        digest,
    })
}

fn build_driver_fn(
    a: &mut ZirAppender<'_>,
    plan: &ThetaLoopPlan,
    facts: &ThetaFacts,
    skipped_atom: SymId,
    oob_atom: SymId,
    interner: &mut Interner,
    span: Span,
) -> (FuncId, NodeId, RegionId) {
    let fn_name = interner.intern("__zed_theta_driver");
    let int_f = pure_fact(ZirType::Int, CostHint::Constant(1));
    let mut params = Vec::with_capacity(5 + plan.gen_vars.len());
    for label in [
        "bound",
        "while_limit",
        "until_limit",
        "break_step",
        "break_level",
    ] {
        params.push(ParamSpec::named(interner.intern(label), int_f.clone()));
    }
    for gv in &plan.gen_vars {
        params.push(ParamSpec {
            name: gv.debug_name,
            fact: pure_fact(gv.ty.clone(), CostHint::Constant(1)),
        });
    }
    let (fid, body, pvals) = a.begin_function(fn_name, &params, true, span);
    let ctrl = [pvals[0], pvals[1], pvals[2], pvals[3], pvals[4]];
    let init_gen_vals = &pvals[5..];
    let init_gen_state = if init_gen_vals.is_empty() {
        a.emit_const(body, ConstVal::Unit, facts.gen_state.clone(), span)
    } else {
        a.emit_prim(
            body,
            PrimOp::ArrayMake,
            init_gen_vals,
            facts.gen_state.clone(),
            span,
        )
    };
    let (theta_node, theta_body, result_tuple) = build_driver_body(
        a,
        body,
        plan,
        facts,
        ctrl,
        init_gen_state,
        skipped_atom,
        oob_atom,
        span,
    );
    a.set_region_results(body, &[result_tuple]);
    (fid, theta_node, theta_body)
}

/// Direct flat-arena appender operating on `&mut ZirModule` so `lower_theta_plan_to_zir`
/// can append `Theta` loops directly into any new or existing module.
pub(crate) struct ZirAppender<'a> {
    module: &'a mut ZirModule,
    err: Option<ZirError>,
}

impl<'a> ZirAppender<'a> {
    pub(crate) fn new(module: &'a mut ZirModule) -> Self {
        Self { module, err: None }
    }

    pub(crate) fn take_err(&mut self) -> Result<(), ZirError> {
        match self.err.take() {
            Some(e) => Err(e),
            None => Ok(()),
        }
    }

    fn record<T>(&mut self, res: Result<T, ZirError>, fallback: T) -> T {
        match res {
            Ok(v) => v,
            Err(e) => {
                if self.err.is_none() {
                    self.err = Some(e);
                }
                fallback
            }
        }
    }

    pub(crate) fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let (body, pvals) = self.create_region(RegionKind::Function, params);
        let fid_res = arena_push(
            &mut self.module.funcs,
            FuncDef {
                name,
                body,
                exported,
                span,
            },
            "funcs",
        );
        let fid = self.record(fid_res, FuncId(0));
        (fid, body, pvals)
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let rid_res = arena_push(
            &mut self.module.regions,
            Region {
                kind,
                params: Vec::with_capacity(params.len()),
                nodes: Vec::new(),
                results: Vec::new(),
            },
            "regions",
        );
        let rid = self.record(rid_res, RegionId(0));
        let mut param_ids = Vec::with_capacity(params.len());
        for (idx, spec) in params.iter().enumerate() {
            let slot = self.record(checked_u32(idx, "params"), 0);
            let vid = self.push_value(
                ValueDef {
                    region: rid,
                    origin: ValueOrigin::RegionParam {
                        region: rid,
                        index: slot,
                    },
                    name: spec.name,
                },
                spec.fact.clone(),
            );
            param_ids.push(vid);
        }
        if let Some(reg) = self.module.regions.get_mut(rid) {
            reg.params = param_ids.clone();
        }
        (rid, param_ids)
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        if let Some(reg) = self.module.regions.get_mut(region) {
            reg.results.clear();
            reg.results.extend_from_slice(results);
        }
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let cid_res = arena_push(&mut self.module.consts, val, "consts");
        let cid = self.record(cid_res, ConstId(0));
        self.emit_node(region, NodeKind::Const(cid), &[], &[fact], span)
            .1
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }

    pub(crate) fn emit_int(&mut self, region: RegionId, n: i64, span: Span) -> ValueId {
        self.emit_const(
            region,
            ConstVal::Int(Int::from(n)),
            pure_fact(ZirType::Int, CostHint::Constant(1)),
            span,
        )
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        self.emit_node(region, NodeKind::Prim(op), inputs, &[fact], span)
            .1
            .first()
            .copied()
            .unwrap_or(ValueId(0))
    }

    pub(crate) fn emit_gamma(
        &mut self,
        region: RegionId,
        pred: ValueId,
        forwarded: &[ValueId],
        branches: &[RegionId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let br_span = self.push_region_pool(branches);
        let mut inputs = Vec::with_capacity(1 + forwarded.len());
        inputs.push(pred);
        inputs.extend_from_slice(forwarded);
        self.emit_node(
            region,
            NodeKind::Gamma { branches: br_span },
            &inputs,
            out_facts,
            span,
        )
        .1
    }

    pub(crate) fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        carried: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        self.emit_node(region, NodeKind::Theta { body }, carried, out_facts, span)
    }

    pub(crate) fn emit_apply_direct(
        &mut self,
        region: RegionId,
        func: FuncId,
        args: &[ValueId],
        out_fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        self.emit_node(
            region,
            NodeKind::Apply {
                target: crate::ir::ApplyTarget::Direct(func),
            },
            args,
            &[out_fact],
            span,
        )
        .1
        .first()
        .copied()
        .unwrap_or(ValueId(0))
    }

    fn emit_node(
        &mut self,
        region: RegionId,
        kind: NodeKind,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> (NodeId, Vec<ValueId>) {
        let in_span = self.push_val_pool(inputs);
        let nid = NodeId(self.record(checked_u32(self.module.nodes.len(), "nodes"), 0));
        let mut out_ids = Vec::with_capacity(out_facts.len());
        for (idx, fact) in out_facts.iter().enumerate() {
            let slot = self.record(checked_u32(idx, "outputs"), 0);
            let vid = self.push_value(
                ValueDef {
                    region,
                    origin: ValueOrigin::NodeOutput {
                        node: nid,
                        index: slot,
                    },
                    name: None,
                },
                fact.clone(),
            );
            out_ids.push(vid);
        }
        let out_span = self.push_val_pool(&out_ids);
        let pushed = arena_push(
            &mut self.module.nodes,
            Node {
                region,
                kind,
                inputs: in_span,
                outputs: out_span,
            },
            "nodes",
        );
        let actual_nid = self.record(pushed, NodeId(0));
        self.module.node_spans.push(span);
        if let Some(reg) = self.module.regions.get_mut(region) {
            reg.nodes.push(actual_nid);
        }
        (actual_nid, out_ids)
    }

    fn push_value(&mut self, def: ValueDef, fact: EdgeFact) -> ValueId {
        let vid_res = arena_push(&mut self.module.values, def, "values");
        let vid = self.record(vid_res, ValueId(0));
        if self.module.edge_facts.len() == vid.index() {
            self.module.edge_facts.push(fact);
        }
        vid
    }

    fn push_val_pool(&mut self, items: &[ValueId]) -> IdSpan {
        let start = self.record(checked_u32(self.module.value_pool.len(), "value_pool"), 0);
        let len = self.record(checked_u32(items.len(), "value_pool"), 0);
        self.module.value_pool.extend_from_slice(items);
        IdSpan::new(start, len)
    }

    fn push_region_pool(&mut self, items: &[RegionId]) -> IdSpan {
        let start = self.record(checked_u32(self.module.region_pool.len(), "region_pool"), 0);
        let len = self.record(checked_u32(items.len(), "region_pool"), 0);
        self.module.region_pool.extend_from_slice(items);
        IdSpan::new(start, len)
    }
}

pub(crate) fn pure_bool_fact() -> EdgeFact {
    pure_fact(ZirType::Bool, CostHint::Constant(1))
}

pub(crate) fn pure_int_fact() -> EdgeFact {
    pure_fact(ZirType::Int, CostHint::Constant(1))
}

pub(crate) fn atom_fact(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
        .with_purity(Purity::Pure)
        .with_cost(CostHint::Constant(1))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zir_appender_records_first_error_and_returns_fallback() {
        let mut module = ZirModule::new();
        let mut app = ZirAppender::new(&mut module);
        assert_eq!(app.record(Err(ZirError::EmptyGraph), 42u32), 42);
        assert_eq!(
            app.record(
                Err(ZirError::InvalidResult {
                    region: RegionId(0),
                    result: NodeId(0),
                }),
                7u32,
            ),
            7
        );
        assert!(matches!(app.take_err(), Err(ZirError::EmptyGraph)));
    }
}
