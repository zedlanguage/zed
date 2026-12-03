//! Thin error-accumulating RVSDG [`ModuleBuilder`] wrapper, carrier type facts,
//! and constant-stack `Theta`-loop driver emitter backing [`super::lower`].

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;

use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::{CostHint, EdgeFact, Purity, ZirType};
use crate::ir::{ApplyTarget, ConstVal, FuncId, PrimOp, RegionId, RegionKind, ValueId, ZirModule};

use super::{EulerOpKind, EulerTourPlan};

pub(super) struct RecEmitter {
    b: ModuleBuilder,
    err: Option<ZirError>,
}

impl RecEmitter {
    pub(super) fn new() -> Self {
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

    pub(super) fn begin_function(
        &mut self,
        name: SymId,
        params: &[ParamSpec],
        exported: bool,
        span: Span,
    ) -> (FuncId, RegionId, Vec<ValueId>) {
        let res = self.b.begin_function(name, params, exported, span);
        self.record(res, (FuncId(0), RegionId(0), Vec::new()))
    }

    pub(super) fn create_region(
        &mut self,
        kind: RegionKind,
        params: &[ParamSpec],
    ) -> (RegionId, Vec<ValueId>) {
        let res = self.b.create_region(kind, params);
        self.record(res, (RegionId(0), Vec::new()))
    }

    pub(super) fn set_region_results(&mut self, region: RegionId, results: &[ValueId]) {
        let res = self.b.set_region_results(region, results);
        self.record(res, ());
    }

    pub(super) fn emit_const(
        &mut self,
        region: RegionId,
        val: ConstVal,
        fact: EdgeFact,
        span: Span,
    ) -> ValueId {
        let res = self.b.emit_const(region, val, fact, span).map(|(_, v)| v);
        self.record(res, ValueId(0))
    }

    pub(super) fn emit_prim(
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

    pub(super) fn emit_apply(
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

    pub(super) fn emit_gamma(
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

    pub(super) fn emit_theta(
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

    pub(super) fn set_entry(&mut self, func: FuncId) {
        self.b.set_entry(func);
    }

    pub(super) fn finish(self) -> Result<ZirModule, ZirError> {
        if let Some(e) = self.err {
            return Err(e);
        }
        Ok(self.b.finish())
    }
}

pub(super) struct EulerTypes {
    pub(super) node_f: EdgeFact,
    pub(super) res_elem_f: EdgeFact,
    pub(super) frame_f: EdgeFact,
    pub(super) work_f: EdgeFact,
    pub(super) res_stack_f: EdgeFact,
    pub(super) int_f: EdgeFact,
    pub(super) bool_f: EdgeFact,
    pub(super) algs_f: EdgeFact,
    pub(super) mappers_f: EdgeFact,
}

impl EulerTypes {
    pub(super) fn for_plan(plan: &EulerTourPlan) -> Self {
        let node_ty = ZirType::Unknown;
        let uniform_res = plan
            .members
            .first()
            .map(|m| m.result_ty.clone())
            .filter(|first| plan.members.iter().all(|m| &m.result_ty == first))
            .unwrap_or(ZirType::Unknown);
        let frame_ty = ZirType::Tuple(vec![
            ZirType::Int,
            ZirType::Int,
            node_ty.clone(),
            ZirType::Int,
        ]);
        let work_ty = ZirType::Array(Box::new(frame_ty.clone()));
        let res_stack_ty = ZirType::Array(Box::new(uniform_res.clone()));
        let alg_fn_ty = ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![uniform_res.clone()],
        };
        let map_fn_ty = ZirType::Function {
            params: vec![ZirType::Unknown],
            results: vec![ZirType::Unknown],
        };
        Self {
            node_f: pure_fact(node_ty, CostHint::Constant(1)),
            res_elem_f: pure_fact(uniform_res, CostHint::Constant(1)),
            frame_f: pure_fact(frame_ty, CostHint::Constant(1)),
            work_f: pure_fact(work_ty, CostHint::Linear),
            res_stack_f: pure_fact(res_stack_ty, CostHint::Linear),
            int_f: pure_fact(ZirType::Int, CostHint::Constant(1)),
            bool_f: pure_fact(ZirType::Bool, CostHint::Constant(1)),
            algs_f: pure_fact(ZirType::Array(Box::new(alg_fn_ty)), CostHint::Constant(1)),
            mappers_f: pure_fact(ZirType::Array(Box::new(map_fn_ty)), CostHint::Constant(1)),
        }
    }
}

pub(super) fn pure_fact(ty: ZirType, cost: CostHint) -> EdgeFact {
    EdgeFact::typed(ty)
        .with_purity(Purity::Pure)
        .with_cost(cost)
}

/// Named callable-table parameter specs carried into `driver_fn` and `exit_fn`.
pub(super) fn callable_param_specs(
    op: EulerOpKind,
    tys: &EulerTypes,
    interner: &mut Interner,
) -> Vec<ParamSpec> {
    match op {
        EulerOpKind::Fold => vec![ParamSpec::named(
            interner.intern("algs"),
            tys.algs_f.clone(),
        )],
        EulerOpKind::Map => vec![ParamSpec::named(
            interner.intern("mappers"),
            tys.mappers_f.clone(),
        )],
        EulerOpKind::FusedMapFold => vec![
            ParamSpec::named(interner.intern("mappers"), tys.mappers_f.clone()),
            ParamSpec::named(interner.intern("algs"), tys.algs_f.clone()),
        ],
    }
}

/// Anonymous callable-table edge facts carried through `Theta` and `Gamma` regions.
pub(super) fn callable_facts(op: EulerOpKind, tys: &EulerTypes) -> Vec<EdgeFact> {
    match op {
        EulerOpKind::Fold => vec![tys.algs_f.clone()],
        EulerOpKind::Map => vec![tys.mappers_f.clone()],
        EulerOpKind::FusedMapFold => vec![tys.mappers_f.clone(), tys.algs_f.clone()],
    }
}

/// Emits the constant-stack `Theta`-loop driver calling `enter_fn` and `exit_fn`.
pub(super) fn build_driver_fn(
    e: &mut RecEmitter,
    plan: &EulerTourPlan,
    tys: &EulerTypes,
    helpers: (FuncId, FuncId),
    interner: &mut Interner,
    span: Span,
) -> FuncId {
    let fname = interner.intern("__zed_rec_euler_driver");
    let mut params = vec![ParamSpec::named(
        interner.intern("root"),
        tys.node_f.clone(),
    )];
    params.extend(callable_param_specs(plan.op_kind, tys, interner));
    let (fid, body, p) = e.begin_function(fname, &params, true, span);
    let root = p[0];
    let callables = &p[1..];

    let enter_phase = e.emit_const(body, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let root_m = e.emit_const(
        body,
        ConstVal::Int(Int::from(i64::from(plan.root_member))),
        tys.int_f.clone(),
        span,
    );
    let zero = e.emit_const(body, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let init_frame = e.emit_prim(
        body,
        PrimOp::TupleMake,
        &[enter_phase, root_m, root, zero],
        tys.frame_f.clone(),
        span,
    );
    let work0 = e.emit_prim(
        body,
        PrimOp::ArrayMake,
        &[init_frame],
        tys.work_f.clone(),
        span,
    );
    let res0 = e.emit_prim(body, PrimOp::ArrayMake, &[], tys.res_stack_f.clone(), span);

    let theta_body = build_theta_body(e, plan.op_kind, tys, helpers, span);
    let mut carried = vec![work0, res0];
    carried.extend_from_slice(callables);
    let mut loop_facts = vec![tys.work_f.clone(), tys.res_stack_f.clone()];
    loop_facts.extend(callable_facts(plan.op_kind, tys));
    let loop_out = e.emit_theta(body, theta_body, &carried, &loop_facts, span);
    let final_val = e.emit_prim(
        body,
        PrimOp::ArrayGet,
        &[loop_out[1], zero],
        tys.res_elem_f.clone(),
        span,
    );
    e.set_region_results(body, &[final_val]);
    fid
}

fn build_theta_body(
    e: &mut RecEmitter,
    op: EulerOpKind,
    tys: &EulerTypes,
    helpers: (FuncId, FuncId),
    span: Span,
) -> RegionId {
    let mut specs = vec![
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.res_stack_f.clone()),
    ];
    for cf in callable_facts(op, tys) {
        specs.push(ParamSpec::new(cf));
    }
    let (body, p) = e.create_region(RegionKind::ThetaBody, &specs);
    let (work, res_stack) = (p[0], p[1]);
    let callables = &p[2..];

    let pop_pair_f = pure_fact(
        ZirType::Tuple(vec![tys.work_f.ty.clone(), tys.frame_f.ty.clone()]),
        CostHint::Constant(1),
    );
    let popped = e.emit_prim(body, PrimOp::ArrayPop, &[work], pop_pair_f, span);
    let work_rest = e.emit_prim(
        body,
        PrimOp::TupleGet(0),
        &[popped],
        tys.work_f.clone(),
        span,
    );
    let frame = e.emit_prim(
        body,
        PrimOp::TupleGet(1),
        &[popped],
        tys.frame_f.clone(),
        span,
    );
    let phase = e.emit_prim(body, PrimOp::TupleGet(0), &[frame], tys.int_f.clone(), span);
    let member_idx = e.emit_prim(body, PrimOp::TupleGet(1), &[frame], tys.int_f.clone(), span);
    let node = e.emit_prim(
        body,
        PrimOp::TupleGet(2),
        &[frame],
        tys.node_f.clone(),
        span,
    );

    let zero = e.emit_const(body, ConstVal::Int(Int::from(0)), tys.int_f.clone(), span);
    let is_exit = e.emit_prim(body, PrimOp::Ne, &[phase, zero], tys.bool_f.clone(), span);
    let mut forwarded = vec![work_rest, res_stack, node, member_idx];
    forwarded.extend_from_slice(callables);
    let step_out = emit_theta_dispatch_gamma(e, body, op, is_exit, &forwarded, tys, helpers, span);
    let work_len = e.emit_prim(
        body,
        PrimOp::ArrayLen,
        &[step_out[0]],
        tys.int_f.clone(),
        span,
    );
    let cont = e.emit_prim(
        body,
        PrimOp::Gt,
        &[work_len, zero],
        tys.bool_f.clone(),
        span,
    );
    let mut results = vec![cont, step_out[0], step_out[1]];
    results.extend_from_slice(callables);
    e.set_region_results(body, &results);
    body
}

#[expect(
    clippy::too_many_arguments,
    reason = "theta phase dispatch wires enter/exit helpers and loop-invariant callables"
)]
fn emit_theta_dispatch_gamma(
    e: &mut RecEmitter,
    body: RegionId,
    op: EulerOpKind,
    is_exit: ValueId,
    forwarded: &[ValueId],
    tys: &EulerTypes,
    helpers: (FuncId, FuncId),
    span: Span,
) -> Vec<ValueId> {
    let (enter_fn, exit_fn) = helpers;
    let mut fwd_specs = vec![
        ParamSpec::new(tys.work_f.clone()),
        ParamSpec::new(tys.res_stack_f.clone()),
        ParamSpec::new(tys.node_f.clone()),
        ParamSpec::new(tys.int_f.clone()),
    ];
    for cf in callable_facts(op, tys) {
        fwd_specs.push(ParamSpec::new(cf));
    }
    let (br_enter, pe) = e.create_region(RegionKind::GammaBranch, &fwd_specs);
    let enter_work = e.emit_apply(
        br_enter,
        ApplyTarget::Direct(enter_fn),
        &[pe[0], pe[2], pe[3]],
        std::slice::from_ref(&tys.work_f),
        span,
    );
    e.set_region_results(br_enter, &[enter_work[0], pe[1]]);

    let (br_exit, px) = e.create_region(RegionKind::GammaBranch, &fwd_specs);
    let mut exit_args = vec![px[1], px[2], px[3]];
    exit_args.extend_from_slice(&px[4..]);
    let exit_res = e.emit_apply(
        br_exit,
        ApplyTarget::Direct(exit_fn),
        &exit_args,
        std::slice::from_ref(&tys.res_stack_f),
        span,
    );
    e.set_region_results(br_exit, &[px[0], exit_res[0]]);

    e.emit_gamma(
        body,
        is_exit,
        forwarded,
        &[br_enter, br_exit],
        &[tys.work_f.clone(), tys.res_stack_f.clone()],
        span,
    )
}
