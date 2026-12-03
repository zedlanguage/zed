//! Strictly iterative RVSDG ZIR interpreter executing lowered `NodeKind::Theta`
//! and `NodeKind::Gamma` regions (`ThetaLoweredIr`) to prove bit-for-bit parity
//! with [`crate::theta::eval_theta_plan_ref`].

use zed_ds::Id;

use crate::ir::{FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::theta_eval::{ThetaEvalInput, ThetaEvalResult, ThetaExitReason, ThetaVal};
use crate::theta_interp_ops::{
    RtVal, eval_const, eval_prim, rt_to_theta, theta_to_rt, unpack_gen_state, unpack_locals_buf,
};
use crate::theta_lower::ThetaLoweredIr;
use crate::theta_validate::ThetaError;

pub(crate) struct Frame {
    region: RegionId,
    cursor: usize,
    dest_node: Option<NodeId>,
    theta_loop: Option<ThetaLoopState>,
}

struct ThetaLoopState {
    body: RegionId,
    node: NodeId,
    iters: u64,
}

/// Executes the lowered RVSDG `driver_fn` (and optional `key_only_fam_fn`) inside
/// `module` using a strictly iterative region-frame stack machine, returning a
/// [`ThetaEvalResult`] directly comparable against [`crate::theta::eval_theta_plan_ref`].
pub fn eval_lowered_theta_zir(
    module: &ZirModule,
    lowered: &ThetaLoweredIr,
    input: &ThetaEvalInput,
) -> Result<ThetaEvalResult, ThetaError> {
    if input.init_gen_vars.len() != lowered.plan.gen_vars.len() {
        return Err(ThetaError::Eval {
            reason: "init_gen_vars length does not match lowered plan",
        });
    }
    let args = build_driver_args(lowered, input);
    let out = run_zir_func(module, lowered.driver_fn, &args, input.max_steps)?;
    let RtVal::Tuple(parts) = out else {
        return Err(ThetaError::Eval {
            reason: "driver_fn did not return (steps, gen_state, locals_buf) tuple",
        });
    };
    if parts.len() != 3 {
        return Err(ThetaError::Eval {
            reason: "driver_fn tuple arity mismatch",
        });
    }
    let RtVal::Int(steps_i) = parts[0] else {
        return Err(ThetaError::Eval {
            reason: "driver_fn steps output is not Int",
        });
    };
    let steps_executed = u64::try_from(steps_i.max(0)).unwrap_or(0);
    let final_gen_vars = unpack_gen_state(
        &parts[1],
        lowered.plan.gen_vars.len(),
        lowered.skipped_atom,
        lowered.oob_atom,
    )?;
    let final_step_locals = unpack_locals_buf(
        &parts[2],
        lowered.plan.step_locals.len(),
        lowered.skipped_atom,
        lowered.oob_atom,
    )?;
    let key_only_fam_outputs =
        eval_key_only_fam_rows(module, lowered, steps_executed, input.max_steps)?;

    Ok(ThetaEvalResult {
        steps_executed,
        final_gen_vars,
        final_step_locals,
        retained_frames: Vec::new(),
        exited_via: ThetaExitReason::StepBound,
        bubbled_atom: None,
        key_only_fam_outputs,
    })
}

fn build_driver_args(lowered: &ThetaLoweredIr, input: &ThetaEvalInput) -> Vec<RtVal> {
    let while_limit = input
        .while_limit
        .map_or(-1i64, |v| i64::try_from(v).unwrap_or(i64::MAX));
    let until_limit = input
        .until_limit
        .map_or(-1i64, |v| i64::try_from(v).unwrap_or(i64::MAX));
    let (break_step, break_level) =
        select_effective_break(input, lowered.plan.max_checkpoint_level());
    let mut args = Vec::with_capacity(5 + input.init_gen_vars.len());
    args.push(RtVal::Int(input.bound));
    args.push(RtVal::Int(while_limit));
    args.push(RtVal::Int(until_limit));
    args.push(RtVal::Int(break_step));
    args.push(RtVal::Int(break_level));
    for v in &input.init_gen_vars {
        args.push(theta_to_rt(v, lowered.skipped_atom, lowered.oob_atom));
    }
    args
}

fn eval_key_only_fam_rows(
    module: &ZirModule,
    lowered: &ThetaLoweredIr,
    steps_executed: u64,
    max_steps: u64,
) -> Result<Option<Vec<Vec<ThetaVal>>>, ThetaError> {
    let Some(fam_fn) = lowered.key_only_fam_fn else {
        return Ok(None);
    };
    let mut rows = Vec::with_capacity(usize::try_from(steps_executed).unwrap_or(0));
    for step in 0..steps_executed {
        let t_i = i64::try_from(step).unwrap_or(i64::MAX);
        let row_val = run_zir_func(module, fam_fn, &[RtVal::Int(t_i)], max_steps)?;
        let RtVal::Array(items) = row_val else {
            return Err(ThetaError::Eval {
                reason: "key_only_fam_fn did not return an Array",
            });
        };
        let converted: Result<Vec<_>, _> = items
            .iter()
            .map(|x| rt_to_theta(x, lowered.skipped_atom, lowered.oob_atom))
            .collect();
        rows.push(converted?);
    }
    Ok(Some(rows))
}

pub(crate) fn select_effective_break(input: &ThetaEvalInput, max_level: u32) -> (i64, i64) {
    let mut best: Option<(u64, u32)> = None;
    for tr in &input.break_triggers {
        if tr.level == 0 || tr.level > max_level {
            continue;
        }
        let cand = (tr.step, tr.level);
        if best.is_none_or(|b| cand < b) {
            best = Some(cand);
        }
    }
    match best {
        Some((s, l)) => (i64::try_from(s).unwrap_or(i64::MAX), i64::from(l)),
        None => (-1, -1),
    }
}

pub(crate) fn run_zir_func(
    module: &ZirModule,
    fid: FuncId,
    args: &[RtVal],
    max_steps: u64,
) -> Result<RtVal, ThetaError> {
    let func = module.funcs.get(fid).ok_or(ThetaError::Eval {
        reason: "invalid FuncId",
    })?;
    let mut vals: Vec<Option<RtVal>> = vec![None; module.values.len()];
    bind_region_params(module, func.body, args, &mut vals)?;
    let mut stack = vec![Frame {
        region: func.body,
        cursor: 0,
        dest_node: None,
        theta_loop: None,
    }];

    while let Some(frame) = stack.last_mut() {
        let reg = module.regions.get(frame.region).ok_or(ThetaError::Eval {
            reason: "region out of bounds",
        })?;
        if frame.cursor < reg.nodes.len() {
            let nid = reg.nodes[frame.cursor];
            frame.cursor += 1;
            step_node(module, nid, &mut vals, &mut stack)?;
            continue;
        }
        let results = read_region_results(&vals, &reg.results)?;
        let finished = stack.pop().ok_or(ThetaError::Eval {
            reason: "frame stack underflow",
        })?;
        if let Some(val) =
            finish_frame(module, finished, results, max_steps, &mut vals, &mut stack)?
        {
            return Ok(val);
        }
    }
    Err(ThetaError::Eval {
        reason: "interpreter exited without function result",
    })
}

fn finish_frame(
    module: &ZirModule,
    finished: Frame,
    results: Vec<RtVal>,
    max_steps: u64,
    vals: &mut [Option<RtVal>],
    stack: &mut Vec<Frame>,
) -> Result<Option<RtVal>, ThetaError> {
    if let Some(mut th) = finished.theta_loop {
        let Some(RtVal::Bool(cont)) = results.first() else {
            return Err(ThetaError::Eval {
                reason: "ThetaBody result[0] is not Bool",
            });
        };
        if *cont {
            th.iters += 1;
            if th.iters > max_steps {
                return Err(ThetaError::Eval {
                    reason: "max_steps exceeded in lowered Theta",
                });
            }
            bind_region_params(module, th.body, &results[1..], vals)?;
            stack.push(Frame {
                region: th.body,
                cursor: 0,
                dest_node: Some(th.node),
                theta_loop: Some(th),
            });
        } else {
            bind_node_outputs(module, th.node, &results[1..], vals)?;
        }
        return Ok(None);
    }
    if let Some(dest) = finished.dest_node {
        bind_node_outputs(module, dest, &results, vals)?;
        return Ok(None);
    }
    let val = results.into_iter().next().ok_or(ThetaError::Eval {
        reason: "function returned zero values",
    })?;
    Ok(Some(val))
}

pub(crate) fn step_node(
    module: &ZirModule,
    nid: NodeId,
    vals: &mut [Option<RtVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), ThetaError> {
    let node = module.nodes.get(nid).ok_or(ThetaError::Eval {
        reason: "node out of bounds",
    })?;
    let inputs = module.node_inputs(nid).ok_or(ThetaError::Eval {
        reason: "node inputs out of bounds",
    })?;
    match node.kind {
        NodeKind::Const(cid) => {
            let c = module.const_val(cid).ok_or(ThetaError::Eval {
                reason: "const out of bounds",
            })?;
            bind_node_outputs(module, nid, &[eval_const(c)?], vals)
        }
        NodeKind::Prim(op) => {
            let in_vals = read_region_results(vals, inputs)?;
            bind_node_outputs(module, nid, &[eval_prim(op, &in_vals)?], vals)
        }
        NodeKind::Gamma { branches } => enter_gamma(module, nid, branches, inputs, vals, stack),
        NodeKind::Theta { body } => enter_theta(module, nid, body, inputs, vals, stack),
        _ => Err(ThetaError::Eval {
            reason: "unsupported node kind in Theta ZIR interpreter",
        }),
    }
}

pub(crate) fn enter_gamma(
    module: &ZirModule,
    nid: NodeId,
    branches: crate::ir::IdSpan,
    inputs: &[ValueId],
    vals: &mut [Option<RtVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), ThetaError> {
    let idx = match get_val(vals, inputs[0])? {
        RtVal::Bool(false) => 0usize,
        RtVal::Bool(true) => 1usize,
        _ => {
            return Err(ThetaError::Eval {
                reason: "Gamma predicate is not Bool",
            });
        }
    };
    let br_slice = module.gamma_branches(branches).ok_or(ThetaError::Eval {
        reason: "Gamma branches out of bounds",
    })?;
    let br = *br_slice.get(idx).ok_or(ThetaError::Eval {
        reason: "Gamma branch index out of bounds",
    })?;
    let fwd = read_region_results(vals, &inputs[1..])?;
    bind_region_params(module, br, &fwd, vals)?;
    stack.push(Frame {
        region: br,
        cursor: 0,
        dest_node: Some(nid),
        theta_loop: None,
    });
    Ok(())
}

pub(crate) fn enter_theta(
    module: &ZirModule,
    nid: NodeId,
    body: RegionId,
    inputs: &[ValueId],
    vals: &mut [Option<RtVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), ThetaError> {
    let carried = read_region_results(vals, inputs)?;
    bind_region_params(module, body, &carried, vals)?;
    stack.push(Frame {
        region: body,
        cursor: 0,
        dest_node: Some(nid),
        theta_loop: Some(ThetaLoopState {
            body,
            node: nid,
            iters: 0,
        }),
    });
    Ok(())
}

fn read_region_results(vals: &[Option<RtVal>], ids: &[ValueId]) -> Result<Vec<RtVal>, ThetaError> {
    ids.iter().map(|&vid| get_val(vals, vid)).collect()
}

pub(crate) fn bind_region_params(
    module: &ZirModule,
    rid: RegionId,
    args: &[RtVal],
    vals: &mut [Option<RtVal>],
) -> Result<(), ThetaError> {
    let reg = module.regions.get(rid).ok_or(ThetaError::Eval {
        reason: "region out of bounds",
    })?;
    if reg.params.len() != args.len() {
        return Err(ThetaError::Eval {
            reason: "region param count mismatch",
        });
    }
    for (&pid, val) in reg.params.iter().zip(args.iter()) {
        vals[pid.index()] = Some(val.clone());
    }
    Ok(())
}

pub(crate) fn bind_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    outs: &[RtVal],
    vals: &mut [Option<RtVal>],
) -> Result<(), ThetaError> {
    let oids = module.node_outputs(nid).ok_or(ThetaError::Eval {
        reason: "node outputs out of bounds",
    })?;
    if oids.len() != outs.len() {
        return Err(ThetaError::Eval {
            reason: "node output count mismatch",
        });
    }
    for (&oid, val) in oids.iter().zip(outs.iter()) {
        vals[oid.index()] = Some(val.clone());
    }
    Ok(())
}

fn get_val(vals: &[Option<RtVal>], vid: ValueId) -> Result<RtVal, ThetaError> {
    vals.get(vid.index())
        .and_then(|v| v.clone())
        .ok_or(ThetaError::Eval {
            reason: "unbound ValueId during ZIR interpretation",
        })
}
