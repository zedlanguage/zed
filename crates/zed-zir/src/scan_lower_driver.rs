//! Driver function (`__zed_scan_driver`) RVSDG `Gamma`/`Theta` emitter and
//! [`ScanEmitter`] wrapper for [`crate::scan_lower`].

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::{CostHint, EdgeFact, Purity, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};
use crate::scan::{ScanDirection, ScanPlan};
use crate::scan_lower_ext::emit_lifted_identity;

/// Thin error-accumulating wrapper around [`ModuleBuilder`] that records any
/// [`ZirError`] once and returns it cleanly from [`Self::finish`].
pub(crate) struct ScanEmitter {
    b: ModuleBuilder,
    err: Option<ZirError>,
}

impl ScanEmitter {
    pub(crate) fn new() -> Self {
        Self {
            b: ModuleBuilder::new(),
            err: None,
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
        let res = self.b.begin_function(name, params, exported, span);
        self.record(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(crate) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, params);
        self.record(res, (RegionId(0), Vec::new()))
    }

    pub(crate) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(region, results);
        self.record(res, ());
    }

    pub(crate) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.b.emit_const(region, val, fact, span).map(|(_, v)| v);
        self.record(res, ValueId(0))
    }

    pub(crate) fn emit_prim(
        &mut self,
        region: RegionId,
        op: PrimOp,
        inputs: &[ValueId],
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self
            .b
            .emit_prim(region, op, inputs, fact, span)
            .map(|(_, v)| v);
        self.record(res, ValueId(0))
    }

    pub(crate) fn emit_apply(
        &mut self,
        region: RegionId,
        target: ApplyTarget,
        inputs: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .b
            .emit_apply(region, target, inputs, out_facts, span)
            .map(|(_, vs)| vs);
        self.record(res, Vec::new())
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
        let res = self
            .b
            .emit_gamma(region, pred, forwarded, branches, out_facts, span)
            .map(|(_, vs)| vs);
        self.record(res, Vec::new())
    }

    pub(crate) fn emit_theta(
        &mut self,
        region: RegionId,
        body: RegionId,
        carried: &[ValueId],
        out_facts: &[EdgeFact],
        span: Span,
    ) -> Vec<ValueId> {
        let res = self
            .b
            .emit_theta(region, body, carried, out_facts, span)
            .map(|(_, vs)| vs);
        self.record(res, Vec::new())
    }

    pub(crate) fn set_entry(&mut self, func: FuncId) {
        self.b.set_entry(func);
    }

    pub(crate) fn finish(self) -> Result<ZirModule, ZirError> {
        if let Some(e) = self.err {
            return Err(e);
        }
        Ok(self.b.finish())
    }
}

pub(crate) fn pure_fact(ty: ZirType, cost: CostHint) -> EdgeFact {
    EdgeFact::typed(ty)
        .with_purity(Purity::Pure)
        .with_cost(cost)
}

pub(crate) fn build_driver_fn(
    e: &mut ScanEmitter,
    plan: &ScanPlan,
    state_ty: &ZirType,
    lifted_ty: &ZirType,
    kernels: (FuncId, FuncId, FuncId),
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let name = interner.intern("__zed_scan_driver");
    let xs_name = interner.intern("xs");
    let seed_name = interner.intern("seed");
    let arr_ty = ZirType::Array(Box::new(state_ty.clone()));
    let arr_f = pure_fact(arr_ty, CostHint::Linear);
    let state_f = pure_fact(state_ty.clone(), CostHint::Constant(1));
    let lifted_f = pure_fact(lifted_ty.clone(), CostHint::Constant(1));
    let int_f = pure_fact(ZirType::Int, CostHint::Constant(1));

    let params = [
        ParamSpec::named(xs_name, arr_f.clone()),
        ParamSpec::named(seed_name, state_f.clone()),
    ];
    let (fid, body, pvals) = e.begin_function(name, &params, true, span);
    let (xs, seed) = (pvals[0], pvals[1]);
    let len = e.emit_prim(body, PrimOp::ArrayLen, &[xs], int_f.clone(), span);
    let zero = e.emit_const(body, ConstVal::Int(Int::from(0)), int_f.clone(), span);
    let empty_out = e.emit_prim(body, PrimOp::ArrayMake, &[], arr_f.clone(), span);
    let non_empty = e.emit_prim(
        body,
        PrimOp::Gt,
        &[len, zero],
        pure_fact(ZirType::Bool, CostHint::Constant(1)),
        span,
    );

    let br_specs = [
        ParamSpec::new(arr_f.clone()),
        ParamSpec::new(state_f.clone()),
        ParamSpec::new(int_f.clone()),
        ParamSpec::new(arr_f.clone()),
    ];
    let (br_empty, pe) = e.create_region(RegionKind::GammaBranch, &br_specs);
    e.set_region_results(br_empty, &[pe[3]]);

    let (br_run, pr) = e.create_region(RegionKind::GammaBranch, &br_specs);
    let init_lifted = emit_lifted_identity(e, br_run, plan, pr[1], span);
    let idx0 = e.emit_const(br_run, ConstVal::Int(Int::from(0)), int_f.clone(), span);
    let loop_facts = [
        int_f,
        lifted_f,
        arr_f.clone(),
        arr_f.clone(),
        pure_fact(ZirType::Int, CostHint::Constant(1)),
        state_f,
    ];
    let loop_body = build_driver_theta_body(e, plan.direction, &loop_facts, kernels, span);
    let loop_init = [idx0, init_lifted, pr[3], pr[0], pr[2], pr[1]];
    let loop_out = e.emit_theta(br_run, loop_body, &loop_init, &loop_facts, span);
    e.set_region_results(br_run, &[loop_out[2]]);

    let res = e.emit_gamma(
        body,
        non_empty,
        &[xs, seed, len, empty_out],
        &[br_empty, br_run],
        &[arr_f],
        span,
    );
    e.set_region_results(body, &[res[0]]);
    fid
}

fn build_driver_theta_body(
    e: &mut ScanEmitter,
    direction: ScanDirection,
    loop_facts: &[EdgeFact; 6],
    kernels: (FuncId, FuncId, FuncId),
    span: Span,
) -> RegionId {
    let (lift_fn, combine_fn, project_fn) = kernels;
    let specs: Vec<ParamSpec> = loop_facts.iter().cloned().map(ParamSpec::new).collect();
    let (body, p) = e.create_region(RegionKind::ThetaBody, &specs);
    let (idx, acc, out, xs, len, seed) = (p[0], p[1], p[2], p[3], p[4], p[5]);
    let elem = e.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[xs, idx],
        loop_facts[5].clone(),
        span,
    );
    let lifted_elem = e.emit_apply(
        body,
        ApplyTarget::Direct(lift_fn),
        &[elem],
        std::slice::from_ref(&loop_facts[1]),
        span,
    );
    let (next_acc, pushed_val) = emit_theta_step_dir(
        e,
        body,
        direction,
        (acc, lifted_elem[0], seed),
        (combine_fn, project_fn),
        (&loop_facts[1], &loop_facts[5]),
        span,
    );
    let next_out = e.emit_prim(
        body,
        PrimOp::ArrayPush,
        &[out, pushed_val],
        loop_facts[2].clone(),
        span,
    );
    let one = e.emit_const(
        body,
        ConstVal::Int(Int::from(1)),
        loop_facts[0].clone(),
        span,
    );
    let next_idx = e.emit_prim(body, PrimOp::Add, &[idx, one], loop_facts[0].clone(), span);
    let cont = e.emit_prim(
        body,
        PrimOp::Lt,
        &[next_idx, len],
        pure_fact(ZirType::Bool, CostHint::Constant(1)),
        span,
    );
    e.set_region_results(body, &[cont, next_idx, next_acc, next_out, xs, len, seed]);
    body
}

fn emit_theta_step_dir(
    e: &mut ScanEmitter,
    body: RegionId,
    direction: ScanDirection,
    vals: (ValueId, ValueId, ValueId),
    fns: (FuncId, FuncId),
    facts: (&EdgeFact, &EdgeFact),
    span: Span,
) -> (ValueId, ValueId) {
    let (acc, lifted, seed) = vals;
    let (combine_fn, project_fn) = fns;
    let (lifted_f, state_f) = facts;
    let combined = e.emit_apply(
        body,
        ApplyTarget::Direct(combine_fn),
        &[acc, lifted],
        std::slice::from_ref(lifted_f),
        span,
    );
    let proj_in = match direction {
        ScanDirection::Inclusive => combined[0],
        ScanDirection::Exclusive => acc,
    };
    let proj = e.emit_apply(
        body,
        ApplyTarget::Direct(project_fn),
        &[seed, proj_in],
        std::slice::from_ref(state_f),
        span,
    );
    (combined[0], proj[0])
}
