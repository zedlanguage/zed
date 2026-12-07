//! Strictly iterative, metered ZIR interpreter backing `verify_mix_equivalence`
//! exhaustive finite-domain certification and concrete counterexample probing.
//!
//! Every primitive evaluation delegates to [`eval_static_prim_via_kernel`] so
//! semantic equivalence checks use the exact same `zed-kernel` semantics and
//! `StageLimits(W, M)` accounting as `mix` itself.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstVal, ElseArm, FuncId, NodeId, NodeKind, ParBoolOp, RegionId, ValueId,
    ZirModule,
};

use crate::StageLimits;
use crate::mix::eval_kernel::{KernelPrimOutcome, eval_static_prim_via_kernel};
use crate::residual_topo::{ModuleTopoDeps, topo_order_region_nodes_with_deps};

/// Explicit non-panicking stop condition from metered ZIR evaluation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum ZirEvalStop {
    WorkLimitExceeded,
    MemoryLimitExceeded,
    UnsupportedOp,
}

struct EvalFrame {
    region: RegionId,
    nodes: Vec<NodeId>,
    cursor: usize,
    locals: FastHashMap<ValueId, ConstVal>,
    kind: FrameKind,
}

enum FrameKind {
    Root,
    WriteOutputs {
        parent_outs: Vec<ValueId>,
    },
    ThetaStep {
        body: RegionId,
        parent_outs: Vec<ValueId>,
    },
    ElseBody {
        arms: Vec<ElseArm>,
        default_arm: Option<RegionId>,
        fwd: Vec<ConstVal>,
        parent_outs: Vec<ValueId>,
    },
    ParBoolStep(ParBoolEvalState),
}

struct ParBoolEvalState {
    op: ParBoolOp,
    full_scan: bool,
    branches: Vec<RegionId>,
    next_idx: usize,
    fwd: Vec<ConstVal>,
    acc_bool: bool,
    first_atom: Option<ConstVal>,
    parent_outs: Vec<ValueId>,
}

struct EvalVm<'a> {
    module: &'a ZirModule,
    deps: ModuleTopoDeps,
    interner: &'a mut Interner,
    limits: StageLimits,
    stack: Vec<EvalFrame>,
    work_used: u64,
    final_vals: Vec<ConstVal>,
    stop: Option<ZirEvalStop>,
}

/// Strictly iterative, metered evaluator for pure scalar/structured ZIR functions
/// returning all region results and delegating every primitive step to `zed-kernel`
/// under exact [`StageLimits`].
pub(crate) fn eval_zir_func_results_metered(
    module: &ZirModule,
    func: FuncId,
    args: &[ConstVal],
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<Vec<ConstVal>, ZirEvalStop> {
    let Some(fdef) = module.funcs.get(func) else {
        return Err(ZirEvalStop::UnsupportedOp);
    };
    let mut vm = EvalVm {
        module,
        deps: ModuleTopoDeps::build(module),
        interner,
        limits,
        stack: Vec::new(),
        work_used: 0,
        final_vals: Vec::new(),
        stop: None,
    };
    vm.push_frame(fdef.body, args, FrameKind::Root);
    vm.run()
}

/// Single-result test helper wrapping [`eval_zir_func_results_metered`].
#[cfg(test)]
pub(crate) fn eval_zir_func_metered(
    module: &ZirModule,
    func: FuncId,
    args: &[ConstVal],
    interner: &mut Interner,
    limits: StageLimits,
) -> Result<ConstVal, ZirEvalStop> {
    eval_zir_func_results_metered(module, func, args, interner, limits)?
        .into_iter()
        .next()
        .ok_or(ZirEvalStop::UnsupportedOp)
}

impl EvalVm<'_> {
    fn fail(&mut self, reason: ZirEvalStop) {
        self.stop.get_or_insert(reason);
    }

    fn require<T>(&mut self, opt: Option<T>) -> Option<T> {
        if opt.is_none() {
            self.fail(ZirEvalStop::UnsupportedOp);
        }
        opt
    }

    fn run(&mut self) -> Result<Vec<ConstVal>, ZirEvalStop> {
        while let Some(mut frame) = self.stack.pop() {
            if let Some(err) = self.stop {
                return Err(err);
            }
            if frame.cursor < frame.nodes.len() {
                self.work_used = self.work_used.saturating_add(1);
                if self.work_used > self.limits.work_limit {
                    return Err(ZirEvalStop::WorkLimitExceeded);
                }
                let nid = frame.nodes[frame.cursor];
                frame.cursor += 1;
                self.step_node(&mut frame, nid);
            } else if let Some(results) = self.collect_region_results(&frame) {
                self.finish_frame(frame.kind, &results);
            }
        }
        if let Some(err) = self.stop {
            return Err(err);
        }
        Ok(std::mem::take(&mut self.final_vals))
    }

    fn push_frame(&mut self, region: RegionId, args: &[ConstVal], kind: FrameKind) {
        let Some(reg) = self.require(self.module.regions.get(region)) else {
            return;
        };
        let mut locals = FastHashMap::default();
        for (&pvid, val) in reg.params.iter().zip(args.iter()) {
            locals.insert(pvid, val.clone());
        }
        let nodes = topo_order_region_nodes_with_deps(self.module, region, &self.deps);
        self.stack.push(EvalFrame {
            region,
            nodes,
            cursor: 0,
            locals,
            kind,
        });
    }

    fn finish_frame(&mut self, kind: FrameKind, results: &[ConstVal]) {
        match kind {
            FrameKind::Root => {
                self.final_vals = results.to_vec();
            }
            FrameKind::WriteOutputs { parent_outs } => {
                self.bind_parent_outs(&parent_outs, results);
            }
            FrameKind::ThetaStep { body, parent_outs } => {
                let Some((ConstVal::Bool(cont), next_carried)) = results.split_first() else {
                    self.fail(ZirEvalStop::UnsupportedOp);
                    return;
                };
                if *cont {
                    self.push_frame(
                        body,
                        next_carried,
                        FrameKind::ThetaStep { body, parent_outs },
                    );
                } else {
                    self.bind_parent_outs(&parent_outs, next_carried);
                }
            }
            FrameKind::ElseBody {
                arms,
                default_arm,
                fwd,
                parent_outs,
            } => self.handle_else_exit(&arms, default_arm, &fwd, &parent_outs, results),
            FrameKind::ParBoolStep(st) => self.finish_par_bool_step(st, results),
        }
    }

    fn finish_par_bool_step(&mut self, mut st: ParBoolEvalState, results: &[ConstVal]) {
        let absorbing = st.op.absorbing_bool();
        match results.first() {
            Some(ConstVal::Bool(b)) => {
                st.acc_bool = match st.op {
                    ParBoolOp::And => st.acc_bool && *b,
                    ParBoolOp::Or => st.acc_bool || *b,
                };
                if !st.full_scan && *b == absorbing {
                    self.bind_parent_outs(&st.parent_outs, &[ConstVal::Bool(absorbing)]);
                    return;
                }
            }
            Some(ConstVal::Atom(sym)) => {
                let atom = ConstVal::Atom(*sym);
                if !st.full_scan {
                    self.bind_parent_outs(&st.parent_outs, &[atom]);
                    return;
                }
                st.first_atom.get_or_insert(atom);
            }
            _ => {
                self.fail(ZirEvalStop::UnsupportedOp);
                return;
            }
        }
        if let Some(&next_br) = st.branches.get(st.next_idx) {
            st.next_idx += 1;
            let fwd = st.fwd.clone();
            self.push_frame(next_br, &fwd, FrameKind::ParBoolStep(st));
        } else {
            let out = st.first_atom.unwrap_or(ConstVal::Bool(st.acc_bool));
            self.bind_parent_outs(&st.parent_outs, &[out]);
        }
    }

    fn step_node(&mut self, frame: &mut EvalFrame, nid: NodeId) {
        let Some(node) = self.require(self.module.nodes.get(nid)) else {
            return;
        };
        let ins = self.module.node_inputs(nid).unwrap_or(&[]);
        let outs = self.module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                if let Some(val) = self.require(self.module.const_val(cid).cloned()) {
                    bind_first_out(frame, outs, val);
                    self.stack.push(std::mem::replace(frame, dummy_frame()));
                }
            }
            NodeKind::LoadParam { index } => {
                let val = self
                    .module
                    .regions
                    .get(frame.region)
                    .and_then(|r| r.params.get(index as usize).copied())
                    .and_then(|id| self.lookup_val(frame, id));
                if let Some(v) = self.require(val) {
                    bind_first_out(frame, outs, v);
                    self.stack.push(std::mem::replace(frame, dummy_frame()));
                }
            }
            NodeKind::Return => self.stack.push(std::mem::replace(frame, dummy_frame())),
            NodeKind::Prim(op) => self.step_prim(frame, op, ins, outs),
            other => self.step_ctrl(frame, other, ins, outs),
        }
    }

    fn step_prim(
        &mut self,
        frame: &mut EvalFrame,
        op: zed_zir::PrimOp,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let Some(arg_vals) = self.collect_vals(frame, ins) else {
            return;
        };
        let rem_work = self.limits.work_limit.saturating_sub(self.work_used);
        match eval_static_prim_via_kernel(
            op,
            &arg_vals,
            self.interner,
            rem_work,
            self.limits.mem_limit_bytes,
        ) {
            KernelPrimOutcome::Evaluated { value, work, .. } => {
                self.work_used = self.work_used.saturating_add(work);
                bind_first_out(frame, outs, value);
                self.stack.push(std::mem::replace(frame, dummy_frame()));
            }
            KernelPrimOutcome::WorkLimitExceeded => self.fail(ZirEvalStop::WorkLimitExceeded),
            KernelPrimOutcome::MemoryLimitExceeded => self.fail(ZirEvalStop::MemoryLimitExceeded),
            KernelPrimOutcome::Residualize => self.fail(ZirEvalStop::UnsupportedOp),
        }
    }

    fn step_ctrl(
        &mut self,
        frame: &mut EvalFrame,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) {
        let Some(arg_vals) = self.collect_vals(frame, ins) else {
            return;
        };
        let parent_outs = outs.to_vec();
        let next = match kind {
            NodeKind::Gamma { branches } => {
                let br_ids = self.module.gamma_branches(branches).unwrap_or(&[]);
                let Some(idx) = self.require(select_gamma_branch(arg_vals.first(), br_ids.len()))
                else {
                    return;
                };
                (
                    br_ids[idx],
                    arg_vals[1..].to_vec(),
                    FrameKind::WriteOutputs { parent_outs },
                )
            }
            NodeKind::Theta { body } => {
                (body, arg_vals, FrameKind::ThetaStep { body, parent_outs })
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                let Some(fdef) = self.require(self.module.funcs.get(callee)) else {
                    return;
                };
                (fdef.body, arg_vals, FrameKind::WriteOutputs { parent_outs })
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let arms_vec = self.module.else_arms(arms).unwrap_or(&[]).to_vec();
                let fwd = arg_vals.clone();
                (
                    body,
                    arg_vals,
                    FrameKind::ElseBody {
                        arms: arms_vec,
                        default_arm,
                        fwd,
                        parent_outs,
                    },
                )
            }
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                let Some(next) =
                    self.prepare_par_bool_step(op, full_scan, branches, arg_vals, parent_outs)
                else {
                    return;
                };
                next
            }
            _ => {
                self.fail(ZirEvalStop::UnsupportedOp);
                return;
            }
        };
        self.stack.push(std::mem::replace(frame, dummy_frame()));
        self.push_frame(next.0, &next.1, next.2);
    }

    fn prepare_par_bool_step(
        &mut self,
        op: ParBoolOp,
        full_scan: bool,
        branches: zed_zir::IdSpan,
        arg_vals: Vec<ConstVal>,
        parent_outs: Vec<ValueId>,
    ) -> Option<(RegionId, Vec<ConstVal>, FrameKind)> {
        let br_ids = self.module.par_bool_branches(branches).unwrap_or(&[]);
        let &first_br = self.require(br_ids.first())?;
        let fwd = arg_vals.clone();
        Some((
            first_br,
            arg_vals,
            FrameKind::ParBoolStep(ParBoolEvalState {
                op,
                full_scan,
                branches: br_ids.to_vec(),
                next_idx: 1,
                fwd,
                acc_bool: op.identity_bool(),
                first_atom: None,
                parent_outs,
            }),
        ))
    }

    fn handle_else_exit(
        &mut self,
        arms: &[ElseArm],
        default_arm: Option<RegionId>,
        fwd: &[ConstVal],
        parent_outs: &[ValueId],
        results: &[ConstVal],
    ) {
        if let Some(ConstVal::Atom(sym)) = results.first() {
            let handler = arms
                .iter()
                .find(|a| a.atom == *sym)
                .map(|a| a.handler)
                .or(default_arm);
            if let Some(hrid) = handler {
                let mut handler_args = Vec::with_capacity(1 + fwd.len());
                handler_args.push(ConstVal::Atom(*sym));
                handler_args.extend(fwd.iter().cloned());
                self.push_frame(
                    hrid,
                    &handler_args,
                    FrameKind::WriteOutputs {
                        parent_outs: parent_outs.to_vec(),
                    },
                );
                return;
            }
        }
        self.bind_parent_outs(parent_outs, results);
    }

    fn collect_vals(&mut self, frame: &EvalFrame, ids: &[ValueId]) -> Option<Vec<ConstVal>> {
        let mut out = Vec::with_capacity(ids.len());
        for &vid in ids {
            out.push(self.require(self.lookup_val(frame, vid))?);
        }
        Some(out)
    }

    fn lookup_val(&self, frame: &EvalFrame, vid: ValueId) -> Option<ConstVal> {
        if let Some(v) = frame.locals.get(&vid) {
            return Some(v.clone());
        }
        for anc in self.stack.iter().rev() {
            if let Some(v) = anc.locals.get(&vid) {
                return Some(v.clone());
            }
        }
        None
    }

    fn collect_region_results(&mut self, frame: &EvalFrame) -> Option<Vec<ConstVal>> {
        let reg = self.require(self.module.regions.get(frame.region))?;
        self.collect_vals(frame, &reg.results)
    }

    fn bind_parent_outs(&mut self, parent_outs: &[ValueId], results: &[ConstVal]) {
        if let Some(parent) = self.stack.last_mut() {
            for (&oid, val) in parent_outs.iter().zip(results.iter()) {
                parent.locals.insert(oid, val.clone());
            }
        }
    }
}

fn bind_first_out(frame: &mut EvalFrame, outs: &[ValueId], val: ConstVal) {
    if let Some(&o) = outs.first() {
        frame.locals.insert(o, val);
    }
}

fn select_gamma_branch(sel: Option<&ConstVal>, count: usize) -> Option<usize> {
    match sel {
        Some(ConstVal::Bool(b)) if count == 2 => Some(usize::from(*b)),
        Some(ConstVal::Int(n)) => n
            .to_i64()
            .and_then(|v| usize::try_from(v).ok())
            .filter(|&idx| idx < count),
        _ => None,
    }
}

fn dummy_frame() -> EvalFrame {
    EvalFrame {
        region: RegionId(0),
        nodes: Vec::new(),
        cursor: 0,
        locals: FastHashMap::default(),
        kind: FrameKind::Root,
    }
}
