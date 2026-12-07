//! Control-flow evaluation helpers (`Gamma`, `Theta`, `Apply`, `ElseHandle`,
//! `ParBool`) and constant decoding backing the canonical iterative ZIR interpreter.

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_kernel::Value;
use zed_num::CanonF64;
use zed_zir::{ApplyTarget, ConstVal, ElseArm, IdSpan, NodeKind, ParBoolOp, RegionId, ValueId};

use crate::live_eval::interp::{FrameKind, InterpFrame, ParBoolState, ZirInterp};
use crate::live_eval::types::{LiveEvalError, invalid_zir_err, runtime_err};

/// Internal value representation supporting closures alongside concrete kernel [`Value`]s.
#[derive(Clone, Debug)]
pub(super) enum EvalVal {
    Val(Value),
    Closure { body: RegionId, env: Vec<EvalVal> },
}

impl EvalVal {
    pub(super) fn as_value(&self) -> Result<&Value, LiveEvalError> {
        match self {
            Self::Val(v) => Ok(v),
            Self::Closure { .. } => Err(LiveEvalError::RuntimeError {
                reason: "unexpected closure value where concrete Value was required".to_owned(),
            }),
        }
    }

    pub(super) fn into_value(self) -> Result<Value, LiveEvalError> {
        match self {
            Self::Val(v) => Ok(v),
            Self::Closure { .. } => Err(LiveEvalError::RuntimeError {
                reason: "cannot return bare closure value across live Value boundary".to_owned(),
            }),
        }
    }
}

impl ZirInterp<'_> {
    pub(super) fn step_ctrl(
        &mut self,
        frame: InterpFrame,
        kind: NodeKind,
        ins: &[ValueId],
        outs: &[ValueId],
    ) -> Result<(), LiveEvalError> {
        let arg_vals = self.collect_vals(&frame, ins)?;
        let parent_outs = outs.to_vec();
        match kind {
            NodeKind::Gamma { branches } => self.step_gamma(frame, branches, arg_vals, parent_outs),
            NodeKind::Theta { body } => {
                self.stack.push(frame);
                self.push_frame(
                    body,
                    &arg_vals,
                    FrameKind::ThetaStep { body, parent_outs },
                    false,
                )
            }
            NodeKind::Apply { target } => self.step_apply(frame, target, arg_vals, parent_outs),
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                let arms_vec = self.module.else_arms(arms).unwrap_or(&[]).to_vec();
                let fwd = arg_vals.clone();
                self.stack.push(frame);
                self.push_frame(
                    body,
                    &arg_vals,
                    FrameKind::ElseBody {
                        arms: arms_vec,
                        default_arm,
                        fwd,
                        parent_outs,
                    },
                    false,
                )
            }
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => self.step_par_bool(frame, op, full_scan, branches, arg_vals, parent_outs),
            _ => Err(LiveEvalError::RuntimeError {
                reason: format!("unsupported control node `{kind:?}` in live ZIR interpreter"),
            }),
        }
    }

    fn step_gamma(
        &mut self,
        mut frame: InterpFrame,
        branches: IdSpan,
        arg_vals: Vec<EvalVal>,
        parent_outs: Vec<ValueId>,
    ) -> Result<(), LiveEvalError> {
        let br_ids = self.module.gamma_branches(branches).unwrap_or(&[]);
        let Some(sel_ev) = arg_vals.first() else {
            return Err(invalid_zir_err("Gamma missing selector operand"));
        };
        let sel = sel_ev.as_value()?;
        if sel.is_atom() {
            bind_all_outs(&mut frame.locals, &parent_outs, &EvalVal::Val(sel.clone()));
            self.stack.push(frame);
            return Ok(());
        }
        let idx = select_gamma_branch(sel, br_ids.len())?;
        self.stack.push(frame);
        self.push_frame(
            br_ids[idx],
            &arg_vals[1..],
            FrameKind::WriteOutputs { parent_outs },
            false,
        )
    }

    fn step_apply(
        &mut self,
        mut frame: InterpFrame,
        target: ApplyTarget,
        arg_vals: Vec<EvalVal>,
        parent_outs: Vec<ValueId>,
    ) -> Result<(), LiveEvalError> {
        if self.call_depth >= self.stack_limit {
            bind_all_outs(
                &mut frame.locals,
                &parent_outs,
                &EvalVal::Val(Value::atom(self.stack_overflow_atom)),
            );
            self.stack.push(frame);
            return Ok(());
        }
        let (body, call_args) = match target {
            ApplyTarget::Direct(callee) => {
                let Some(fdef) = self.module.funcs.get(callee) else {
                    return Err(invalid_zir_err(format!(
                        "direct call target {callee} missing"
                    )));
                };
                (fdef.body, arg_vals)
            }
            ApplyTarget::Indirect => {
                let Some((callee_val, rest)) = arg_vals.split_first() else {
                    return Err(LiveEvalError::InvalidZir {
                        reason: "indirect Apply missing closure operand".to_owned(),
                    });
                };
                if let EvalVal::Val(atom) = callee_val
                    && atom.is_atom()
                {
                    bind_all_outs(&mut frame.locals, &parent_outs, &EvalVal::Val(atom.clone()));
                    self.stack.push(frame);
                    return Ok(());
                }
                let EvalVal::Closure { body, env } = callee_val else {
                    return Err(LiveEvalError::RuntimeError {
                        reason: "indirect Apply operand is not a closure".to_owned(),
                    });
                };
                let mut combined = Vec::with_capacity(rest.len() + env.len());
                combined.extend(rest.iter().cloned());
                combined.extend(env.iter().cloned());
                (*body, combined)
            }
        };
        self.stack.push(frame);
        self.push_frame(
            body,
            &call_args,
            FrameKind::WriteOutputs { parent_outs },
            true,
        )
    }

    fn step_par_bool(
        &mut self,
        frame: InterpFrame,
        op: ParBoolOp,
        full_scan: bool,
        branches: IdSpan,
        arg_vals: Vec<EvalVal>,
        parent_outs: Vec<ValueId>,
    ) -> Result<(), LiveEvalError> {
        let br_ids = self.module.par_bool_branches(branches).unwrap_or(&[]);
        let Some(&first_br) = br_ids.first() else {
            return Err(invalid_zir_err("ParBool missing branches"));
        };
        let fwd = arg_vals.clone();
        self.stack.push(frame);
        self.push_frame(
            first_br,
            &arg_vals,
            FrameKind::ParBoolStep(ParBoolState {
                op,
                full_scan,
                branches: br_ids.to_vec(),
                next_idx: 1,
                fwd,
                acc_bool: op.identity_bool(),
                first_atom: None,
                parent_outs,
            }),
            false,
        )
    }

    pub(super) fn finish_theta(
        &mut self,
        body: RegionId,
        parent_outs: Vec<ValueId>,
        results: &[EvalVal],
    ) -> Result<(), LiveEvalError> {
        let Some((cond_v, next_carried)) = results.split_first() else {
            return Err(LiveEvalError::InvalidZir {
                reason: "Theta body yielded empty result tuple".to_owned(),
            });
        };
        let cond = cond_v.as_value()?;
        if cond.is_atom() {
            self.bind_parent_all_outs(&parent_outs, &EvalVal::Val(cond.clone()))?;
        } else if matches!(cond, Value::Bool(true)) {
            self.push_frame(
                body,
                next_carried,
                FrameKind::ThetaStep { body, parent_outs },
                false,
            )?;
        } else if matches!(cond, Value::Bool(false)) {
            self.bind_parent_outs(&parent_outs, next_carried)?;
        } else {
            return Err(LiveEvalError::RuntimeError {
                reason: "Theta condition was neither bool nor failure atom".to_owned(),
            });
        }
        Ok(())
    }

    pub(super) fn finish_else_body(
        &mut self,
        arms: &[ElseArm],
        default_arm: Option<RegionId>,
        fwd: &[EvalVal],
        parent_outs: &[ValueId],
        results: &[EvalVal],
    ) -> Result<(), LiveEvalError> {
        if let Some(EvalVal::Val(atom @ Value::Atom { name, .. })) = results.first() {
            let handler = arms
                .iter()
                .find(|a| a.atom == *name)
                .map(|a| a.handler)
                .or(default_arm);
            if let Some(hrid) = handler {
                let mut h_args = Vec::with_capacity(1 + fwd.len());
                h_args.push(EvalVal::Val(atom.clone()));
                h_args.extend(fwd.iter().cloned());
                return self.push_frame(
                    hrid,
                    &h_args,
                    FrameKind::WriteOutputs {
                        parent_outs: parent_outs.to_vec(),
                    },
                    false,
                );
            }
        }
        self.bind_parent_outs(parent_outs, results)?;
        Ok(())
    }

    pub(super) fn finish_par_bool_step(
        &mut self,
        mut st: ParBoolState,
        results: &[EvalVal],
    ) -> Result<(), LiveEvalError> {
        let absorbing = st.op.absorbing_bool();
        let Some(first_res) = results.first() else {
            return Err(invalid_zir_err("ParBool branch produced no result"));
        };
        let val = first_res.as_value()?;
        match val {
            Value::Bool(b) => {
                st.acc_bool = match st.op {
                    ParBoolOp::And => st.acc_bool && *b,
                    ParBoolOp::Or => st.acc_bool || *b,
                };
                if !st.full_scan && *b == absorbing {
                    self.bind_parent_outs(
                        &st.parent_outs,
                        &[EvalVal::Val(Value::Bool(absorbing))],
                    )?;
                    return Ok(());
                }
            }
            atom if atom.is_atom() => {
                if !st.full_scan {
                    self.bind_parent_outs(&st.parent_outs, &[EvalVal::Val(atom.clone())])?;
                    return Ok(());
                }
                st.first_atom.get_or_insert_with(|| atom.clone());
            }
            _ => {
                return Err(LiveEvalError::RuntimeError {
                    reason: "ParBool branch returned non-bool non-atom value".to_owned(),
                });
            }
        }
        if let Some(&next_br) = st.branches.get(st.next_idx) {
            st.next_idx += 1;
            let fwd = st.fwd.clone();
            self.push_frame(next_br, &fwd, FrameKind::ParBoolStep(st), false)?;
        } else {
            let out = st.first_atom.unwrap_or(Value::Bool(st.acc_bool));
            self.bind_parent_outs(&st.parent_outs, &[EvalVal::Val(out)])?;
        }
        Ok(())
    }
}

pub(super) fn const_to_value(cv: &ConstVal) -> Value {
    match cv {
        ConstVal::Unit => Value::Unit,
        ConstVal::Bool(b) => Value::Bool(*b),
        ConstVal::Int(i) => Value::Int(i.clone()),
        ConstVal::Rat(r) => Value::Rat(r.clone()),
        ConstVal::F64(f) => Value::F64(*f),
        ConstVal::F32(f) => Value::F64(CanonF64::new(f64::from(f.get()))),
        ConstVal::Str(s) => Value::Str(s.clone()),
        ConstVal::Bytes(b) => Value::Bytes(b.clone()),
        ConstVal::Atom(sym) => Value::atom(*sym),
    }
}

pub(super) fn select_gamma_branch(sel: &Value, count: usize) -> Result<usize, LiveEvalError> {
    match sel {
        Value::Bool(b) if count == 2 => Ok(usize::from(*b)),
        Value::Int(n) => {
            if let Some(idx) = n
                .to_i64()
                .and_then(|v| usize::try_from(v).ok())
                .filter(|&idx| idx < count)
            {
                Ok(idx)
            } else {
                Err(runtime_err(format!(
                    "Gamma branch index out of range for {count} branch(es)"
                )))
            }
        }
        _ => Err(runtime_err(
            "Gamma selector was neither bool nor integer index",
        )),
    }
}

pub(super) fn bind_first_out(
    locals: &mut FastHashMap<ValueId, EvalVal>,
    outs: &[ValueId],
    val: EvalVal,
) {
    if let Some(&o) = outs.first() {
        locals.insert(o, val);
    }
}

pub(super) fn bind_all_outs(
    locals: &mut FastHashMap<ValueId, EvalVal>,
    outs: &[ValueId],
    val: &EvalVal,
) {
    for &oid in outs {
        locals.insert(oid, val.clone());
    }
}
