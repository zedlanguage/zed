//! Strictly iterative, metered canonical ZIR interpreter (`M1` / `M3`)
//! executing verified `ZirModule` graphs directly with zero native codegen
//! and bit-exact `zed-kernel` semantics (`design/05-08 §1`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::SymId;
use zed_kernel::{BuiltinAtoms, Value};
use zed_stage::StageLimits;
use zed_zir::{ElseArm, FuncId, NodeId, NodeKind, ParBoolOp, RegionId, ValueId, ZirModule};

use crate::live_eval::interp_ctrl::{EvalVal, bind_first_out, const_to_value};
use crate::live_eval::interp_prim::{estimate_value_bytes, eval_zir_prim};
use crate::live_eval::interp_topo::compute_module_topo_orders;
use crate::live_eval::types::{LiveEvalError, VerifiedZirArtifact, invalid_zir_err};

pub(super) struct InterpFrame {
    pub(super) region: RegionId,
    pub(super) cursor: usize,
    pub(super) locals: FastHashMap<ValueId, EvalVal>,
    pub(super) kind: FrameKind,
    pub(super) is_call: bool,
}

pub(super) enum FrameKind {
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
        fwd: Vec<EvalVal>,
        parent_outs: Vec<ValueId>,
    },
    ParBoolStep(ParBoolState),
}

pub(super) struct ParBoolState {
    pub(super) op: ParBoolOp,
    pub(super) full_scan: bool,
    pub(super) branches: Vec<RegionId>,
    pub(super) next_idx: usize,
    pub(super) fwd: Vec<EvalVal>,
    pub(super) acc_bool: bool,
    pub(super) first_atom: Option<Value>,
    pub(super) parent_outs: Vec<ValueId>,
}

pub(super) struct ZirInterp<'a> {
    pub(super) module: &'a ZirModule,
    pub(super) atoms: BuiltinAtoms,
    pub(super) stack_overflow_atom: SymId,
    pub(super) limits: StageLimits,
    pub(super) stack_limit: u32,
    pub(super) topo_orders: Vec<Vec<NodeId>>,
    pub(super) stack: Vec<InterpFrame>,
    pub(super) call_depth: u32,
    pub(super) work_used: u64,
    pub(super) mem_used_bytes: usize,
    pub(super) final_val: EvalVal,
}

/// Evaluates `artifact.entry_func` directly on its canonical `ZirModule`
/// without invoking Cranelift codegen.
pub(crate) fn eval_zir_artifact(
    artifact: &VerifiedZirArtifact,
    args: &[Value],
    limits: StageLimits,
    stack_limit: u32,
) -> Result<Value, LiveEvalError> {
    if args.len() != artifact.param_count {
        return Err(LiveEvalError::ArityMismatch {
            expected: artifact.param_count,
            got: args.len(),
        });
    }
    eval_zir_func(
        &artifact.module,
        artifact.entry_func,
        args,
        artifact.kernel_atoms,
        SymId(artifact.atoms.stack_overflow),
        limits,
        stack_limit,
    )
}

pub(crate) fn eval_zir_func(
    module: &ZirModule,
    func: FuncId,
    args: &[Value],
    atoms: BuiltinAtoms,
    stack_overflow_atom: SymId,
    limits: StageLimits,
    stack_limit: u32,
) -> Result<Value, LiveEvalError> {
    let Some(fdef) = module.funcs.get(func) else {
        return Err(invalid_zir_err(format!("function {func} missing")));
    };
    let mut vm = ZirInterp {
        module,
        atoms,
        stack_overflow_atom,
        limits,
        stack_limit,
        topo_orders: compute_module_topo_orders(module),
        stack: Vec::with_capacity(16),
        call_depth: 1,
        work_used: 0,
        mem_used_bytes: 0,
        final_val: EvalVal::Val(Value::Unit),
    };
    let entry_args: Vec<EvalVal> = args.iter().cloned().map(EvalVal::Val).collect();
    vm.push_frame(fdef.body, &entry_args, FrameKind::Root, false)?;
    vm.run()
}

impl ZirInterp<'_> {
    fn remaining_mem_bytes(&self) -> usize {
        self.limits
            .mem_limit_bytes
            .saturating_sub(self.mem_used_bytes)
    }

    pub(super) fn charge_mem(&mut self, bytes: usize) -> Result<(), LiveEvalError> {
        self.mem_used_bytes = self.mem_used_bytes.saturating_add(bytes);
        if self.mem_used_bytes > self.limits.mem_limit_bytes {
            return Err(LiveEvalError::EvalLimitExceeded {
                reason: format!(
                    "memory limit {} bytes exceeded ({} bytes used)",
                    self.limits.mem_limit_bytes, self.mem_used_bytes
                ),
            });
        }
        Ok(())
    }

    fn run(&mut self) -> Result<Value, LiveEvalError> {
        while let Some(mut frame) = self.stack.pop() {
            let r_idx = frame.region.0 as usize;
            let node_count = self.topo_orders.get(r_idx).map_or(0, Vec::len);
            if frame.cursor < node_count {
                self.work_used = self.work_used.saturating_add(1);
                if self.work_used > self.limits.work_limit {
                    return Err(LiveEvalError::EvalLimitExceeded {
                        reason: format!("work limit {} exceeded", self.limits.work_limit),
                    });
                }
                let nid = self.topo_orders[r_idx][frame.cursor];
                frame.cursor += 1;
                self.step_node(frame, nid)?;
            } else {
                let results = self.collect_region_results(&frame)?;
                if frame.is_call {
                    self.call_depth = self.call_depth.saturating_sub(1);
                }
                self.finish_frame(frame.kind, &results)?;
            }
        }
        std::mem::replace(&mut self.final_val, EvalVal::Val(Value::Unit)).into_value()
    }

    pub(super) fn push_frame(
        &mut self,
        region: RegionId,
        args: &[EvalVal],
        kind: FrameKind,
        is_call: bool,
    ) -> Result<(), LiveEvalError> {
        let Some(reg) = self.module.regions.get(region) else {
            return Err(invalid_zir_err(format!("missing region {region}")));
        };
        self.charge_mem(64usize.saturating_add(args.len().saturating_mul(32)))?;
        let mut locals = FastHashMap::default();
        for (&pvid, val) in reg.params.iter().zip(args.iter()) {
            locals.insert(pvid, val.clone());
        }
        if is_call {
            self.call_depth = self.call_depth.saturating_add(1);
        }
        self.stack.push(InterpFrame {
            region,
            cursor: 0,
            locals,
            kind,
            is_call,
        });
        Ok(())
    }

    fn step_node(&mut self, mut frame: InterpFrame, nid: NodeId) -> Result<(), LiveEvalError> {
        let Some(node) = self.module.nodes.get(nid) else {
            return Err(invalid_zir_err(format!("missing node {nid}")));
        };
        let ins = self.module.node_inputs(nid).unwrap_or(&[]);
        let outs = self.module.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::Const(cid) => {
                let Some(cv) = self.module.const_val(cid) else {
                    return Err(invalid_zir_err(format!("missing const {cid}")));
                };
                let val = const_to_value(cv);
                self.charge_mem(estimate_value_bytes(&val))?;
                bind_first_out(&mut frame.locals, outs, EvalVal::Val(val));
                self.stack.push(frame);
            }
            NodeKind::LoadParam { index } => {
                let Some(pvid) = self
                    .module
                    .regions
                    .get(frame.region)
                    .and_then(|r| r.params.get(index as usize).copied())
                else {
                    return Err(invalid_zir_err(format!(
                        "LoadParam index {index} out of bounds"
                    )));
                };
                let val = self.lookup_val(&frame, pvid)?;
                bind_first_out(&mut frame.locals, outs, val);
                self.stack.push(frame);
            }
            NodeKind::Return => self.stack.push(frame),
            NodeKind::Lambda { body, .. } => {
                let env = self.collect_vals(&frame, ins)?;
                self.charge_mem(32usize.saturating_add(env.len().saturating_mul(24)))?;
                bind_first_out(&mut frame.locals, outs, EvalVal::Closure { body, env });
                self.stack.push(frame);
            }
            NodeKind::Prim(op) => {
                let eval_args = self.collect_vals(&frame, ins)?;
                let mut concrete = Vec::with_capacity(eval_args.len());
                for a in &eval_args {
                    concrete.push(a.as_value()?.clone());
                }
                let rem = self.remaining_mem_bytes();
                let out = eval_zir_prim(op, &concrete, self.atoms, rem)?;
                self.charge_mem(estimate_value_bytes(&out))?;
                bind_first_out(&mut frame.locals, outs, EvalVal::Val(out));
                self.stack.push(frame);
            }
            kind => self.step_ctrl(frame, kind, ins, outs)?,
        }
        Ok(())
    }

    fn finish_frame(&mut self, kind: FrameKind, results: &[EvalVal]) -> Result<(), LiveEvalError> {
        match kind {
            FrameKind::Root => {
                self.final_val = results
                    .first()
                    .cloned()
                    .unwrap_or(EvalVal::Val(Value::Unit));
            }
            FrameKind::WriteOutputs { parent_outs } => self.bind_parent_outs(&parent_outs, results),
            FrameKind::ThetaStep { body, parent_outs } => {
                self.finish_theta(body, parent_outs, results)?
            }
            FrameKind::ElseBody {
                arms,
                default_arm,
                fwd,
                parent_outs,
            } => self.finish_else_body(&arms, default_arm, &fwd, &parent_outs, results)?,
            FrameKind::ParBoolStep(st) => self.finish_par_bool_step(st, results)?,
        }
        Ok(())
    }

    pub(super) fn collect_vals(
        &self,
        frame: &InterpFrame,
        ids: &[ValueId],
    ) -> Result<Vec<EvalVal>, LiveEvalError> {
        let mut out = Vec::with_capacity(ids.len());
        for &vid in ids {
            out.push(self.lookup_val(frame, vid)?);
        }
        Ok(out)
    }

    fn lookup_val(&self, frame: &InterpFrame, vid: ValueId) -> Result<EvalVal, LiveEvalError> {
        if let Some(v) = frame.locals.get(&vid) {
            return Ok(v.clone());
        }
        for anc in self.stack.iter().rev() {
            if let Some(v) = anc.locals.get(&vid) {
                return Ok(v.clone());
            }
        }
        Err(LiveEvalError::InvalidZir {
            reason: format!("unbound SSA value {vid}"),
        })
    }

    fn collect_region_results(&self, frame: &InterpFrame) -> Result<Vec<EvalVal>, LiveEvalError> {
        let results = self
            .module
            .regions
            .get(frame.region)
            .map_or(&[][..], |r| r.results.as_slice());
        self.collect_vals(frame, results)
    }

    pub(super) fn bind_parent_outs(&mut self, parent_outs: &[ValueId], results: &[EvalVal]) {
        if let Some(parent) = self.stack.last_mut() {
            for (&oid, val) in parent_outs.iter().zip(results.iter()) {
                parent.locals.insert(oid, val.clone());
            }
        }
    }

    pub(super) fn bind_parent_all_outs(&mut self, parent_outs: &[ValueId], val: &EvalVal) {
        if let Some(parent) = self.stack.last_mut() {
            for &oid in parent_outs {
                parent.locals.insert(oid, val.clone());
            }
        }
    }
}
