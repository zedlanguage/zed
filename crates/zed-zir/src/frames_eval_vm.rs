//! Strictly iterative RVSDG ZIR interpreter backing [`crate::frames_eval`].

use zed_ds::Id;
use zed_intern::SymId;

use crate::frames_validate::FramePlanError;
use crate::ir::{
    ConstId, ConstVal, FuncId, IdSpan, NodeKind, PrimOp, Region, RegionId, ValueId, ZirModule,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum ZVal {
    Bool(bool),
    Int(i64),
    Atom(SymId),
    Tuple(Vec<ZVal>),
    Array(Vec<ZVal>),
}

impl ZVal {
    pub(crate) fn as_int(&self) -> Result<i64, FramePlanError> {
        match *self {
            Self::Int(v) => Ok(v),
            _ => Err(eval_err("expected Int value")),
        }
    }

    fn as_bool(&self) -> Result<bool, FramePlanError> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(eval_err("expected Bool value")),
        }
    }

    pub(crate) fn as_int_vec(&self) -> Result<Vec<i64>, FramePlanError> {
        let Self::Array(xs) = self else {
            return Err(eval_err("expected Array(Int)"));
        };
        xs.iter().map(Self::as_int).collect()
    }
}

pub(crate) const fn eval_err(reason: &'static str) -> FramePlanError {
    FramePlanError::Eval { reason }
}

fn get_region(module: &ZirModule, rid: RegionId) -> Result<&Region, FramePlanError> {
    module.regions.get(rid).ok_or(eval_err("missing region"))
}

fn load_env(env: &[Option<ZVal>], vid: ValueId) -> Result<ZVal, FramePlanError> {
    env.get(vid.index())
        .and_then(Clone::clone)
        .ok_or(eval_err("uninitialized ZIR value"))
}

enum Frame {
    Region {
        rid: RegionId,
        next_node: usize,
    },
    GammaOut {
        branch: RegionId,
        out_vids: Vec<ValueId>,
    },
    ThetaStep {
        body: RegionId,
        out_vids: Vec<ValueId>,
        steps_left: u64,
    },
}

pub(crate) fn run_zir_func(
    module: &ZirModule,
    fid: FuncId,
    args: &[ZVal],
    max_theta_steps: u64,
) -> Result<ZVal, FramePlanError> {
    let func = module.funcs.get(fid).ok_or(eval_err("missing FuncId"))?;
    let body_reg = get_region(module, func.body)?;
    let mut env: Vec<Option<ZVal>> = vec![None; module.values.len()];
    for (&pid, arg) in body_reg.params.iter().zip(args.iter()) {
        env[pid.index()] = Some(arg.clone());
    }
    let mut stack = vec![Frame::Region {
        rid: func.body,
        next_node: 0,
    }];
    while let Some(frame) = stack.pop() {
        match frame {
            Frame::Region { rid, next_node } => {
                step_region_node(
                    module,
                    rid,
                    next_node,
                    max_theta_steps,
                    &mut env,
                    &mut stack,
                )?;
            }
            Frame::GammaOut { branch, out_vids } => {
                let reg = get_region(module, branch)?;
                for (&ov, &rv) in out_vids.iter().zip(reg.results.iter()) {
                    env[ov.index()] = env[rv.index()].clone();
                }
            }
            Frame::ThetaStep {
                body,
                out_vids,
                steps_left,
            } => {
                step_theta_out(module, body, out_vids, steps_left, &mut env, &mut stack)?;
            }
        }
    }
    let out_vid = *body_reg
        .results
        .first()
        .ok_or(eval_err("function has no result"))?;
    load_env(&env, out_vid)
}

fn step_region_node(
    module: &ZirModule,
    rid: RegionId,
    next_node: usize,
    max_theta_steps: u64,
    env: &mut [Option<ZVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), FramePlanError> {
    let reg = get_region(module, rid)?;
    if next_node >= reg.nodes.len() {
        return Ok(());
    }
    let nid = reg.nodes[next_node];
    stack.push(Frame::Region {
        rid,
        next_node: next_node + 1,
    });
    let node = module.nodes.get(nid).ok_or(eval_err("missing node"))?;
    let mut inputs = Vec::new();
    for &vid in module.node_inputs(nid).unwrap_or(&[]) {
        inputs.push(load_env(env, vid)?);
    }
    let outputs: Vec<ValueId> = module.node_outputs(nid).unwrap_or(&[]).to_vec();
    match node.kind {
        NodeKind::Const(cid) => {
            env[outputs[0].index()] = Some(eval_const(module, cid)?);
        }
        NodeKind::Prim(op) => {
            env[outputs[0].index()] = Some(eval_prim(op, &inputs)?);
        }
        NodeKind::Gamma { branches } => {
            step_gamma_node(module, branches, &inputs, outputs, env, stack)?;
        }
        NodeKind::Theta { body } => {
            step_theta_node(module, body, &inputs, outputs, max_theta_steps, env, stack)?;
        }
        _ => return Err(eval_err("unsupported node kind in frame ZIR")),
    }
    Ok(())
}

fn eval_const(module: &ZirModule, cid: ConstId) -> Result<ZVal, FramePlanError> {
    let cv = module.consts.get(cid).ok_or(eval_err("missing const"))?;
    match cv {
        ConstVal::Bool(b) => Ok(ZVal::Bool(*b)),
        ConstVal::Int(n) => Ok(ZVal::Int(n.to_i64().unwrap_or(0))),
        ConstVal::Atom(sym) => Ok(ZVal::Atom(*sym)),
        _ => Err(eval_err("unsupported const in frame ZIR")),
    }
}

fn step_gamma_node(
    module: &ZirModule,
    branches: IdSpan,
    inputs: &[ZVal],
    outputs: Vec<ValueId>,
    env: &mut [Option<ZVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), FramePlanError> {
    let pred = inputs[0].as_bool()?;
    let brs = module
        .gamma_branches(branches)
        .ok_or(eval_err("missing gamma branches"))?;
    let chosen = brs[usize::from(pred)];
    let br_reg = get_region(module, chosen)?;
    for (&pid, val) in br_reg.params.iter().zip(inputs.iter().skip(1)) {
        env[pid.index()] = Some(val.clone());
    }
    stack.push(Frame::GammaOut {
        branch: chosen,
        out_vids: outputs,
    });
    stack.push(Frame::Region {
        rid: chosen,
        next_node: 0,
    });
    Ok(())
}

fn step_theta_node(
    module: &ZirModule,
    body: RegionId,
    inputs: &[ZVal],
    outputs: Vec<ValueId>,
    max_theta_steps: u64,
    env: &mut [Option<ZVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), FramePlanError> {
    let b_reg = get_region(module, body)?;
    for (&pid, val) in b_reg.params.iter().zip(inputs.iter()) {
        env[pid.index()] = Some(val.clone());
    }
    stack.push(Frame::ThetaStep {
        body,
        out_vids: outputs,
        steps_left: max_theta_steps,
    });
    stack.push(Frame::Region {
        rid: body,
        next_node: 0,
    });
    Ok(())
}

fn step_theta_out(
    module: &ZirModule,
    body: RegionId,
    out_vids: Vec<ValueId>,
    steps_left: u64,
    env: &mut [Option<ZVal>],
    stack: &mut Vec<Frame>,
) -> Result<(), FramePlanError> {
    let reg = get_region(module, body)?;
    let cont = load_env(env, reg.results[0])?.as_bool()?;
    let mut next_vals = Vec::with_capacity(reg.results.len().saturating_sub(1));
    for &vid in reg.results.iter().skip(1) {
        next_vals.push(load_env(env, vid)?);
    }
    if cont {
        if steps_left == 0 {
            return Err(eval_err("theta exceeded step budget"));
        }
        for (&pid, val) in reg.params.iter().zip(next_vals) {
            env[pid.index()] = Some(val);
        }
        stack.push(Frame::ThetaStep {
            body,
            out_vids,
            steps_left: steps_left - 1,
        });
        stack.push(Frame::Region {
            rid: body,
            next_node: 0,
        });
    } else {
        for (&ov, val) in out_vids.iter().zip(next_vals) {
            env[ov.index()] = Some(val);
        }
    }
    Ok(())
}

fn eval_prim(op: PrimOp, inputs: &[ZVal]) -> Result<ZVal, FramePlanError> {
    match op {
        PrimOp::Add
        | PrimOp::Sub
        | PrimOp::Mod
        | PrimOp::Lt
        | PrimOp::Le
        | PrimOp::Gt
        | PrimOp::Ge => {
            let (a, b) = (inputs[0].as_int()?, inputs[1].as_int()?);
            Ok(eval_int_bin(op, a, b))
        }
        PrimOp::Eq => Ok(ZVal::Bool(inputs[0] == inputs[1])),
        PrimOp::And => Ok(ZVal::Bool(inputs[0].as_bool()? && inputs[1].as_bool()?)),
        PrimOp::TupleMake => Ok(ZVal::Tuple(inputs.to_vec())),
        PrimOp::ArrayMake => Ok(ZVal::Array(inputs.to_vec())),
        _ => eval_array_prim(op, inputs),
    }
}

fn eval_int_bin(op: PrimOp, a: i64, b: i64) -> ZVal {
    match op {
        PrimOp::Add => ZVal::Int(a.wrapping_add(b)),
        PrimOp::Sub => ZVal::Int(a.wrapping_sub(b)),
        PrimOp::Mod => ZVal::Int(if b == 0 { 0 } else { a.wrapping_rem(b) }),
        PrimOp::Lt => ZVal::Bool(a < b),
        PrimOp::Le => ZVal::Bool(a <= b),
        PrimOp::Gt => ZVal::Bool(a > b),
        _ => ZVal::Bool(a >= b),
    }
}

fn eval_array_prim(op: PrimOp, inputs: &[ZVal]) -> Result<ZVal, FramePlanError> {
    let ZVal::Array(xs) = &inputs[0] else {
        return Err(eval_err("array prim expected Array operand"));
    };
    match op {
        PrimOp::ArrayLen => Ok(ZVal::Int(i64::try_from(xs.len()).unwrap_or(0))),
        PrimOp::ArrayGet | PrimOp::ArraySet => {
            let idx = usize::try_from(inputs[1].as_int()?)
                .ok()
                .filter(|&i| i < xs.len())
                .ok_or(eval_err("array index out of bounds"))?;
            if op == PrimOp::ArrayGet {
                Ok(xs[idx].clone())
            } else {
                let mut next = xs.clone();
                next[idx] = inputs[2].clone();
                Ok(ZVal::Array(next))
            }
        }
        PrimOp::ArrayPush => {
            let mut next = xs.clone();
            next.push(inputs[1].clone());
            Ok(ZVal::Array(next))
        }
        PrimOp::ArraySlice => {
            let lo = usize::try_from(inputs[1].as_int()?.max(0))
                .unwrap_or(0)
                .min(xs.len());
            let hi = usize::try_from(inputs[2].as_int()?.max(0))
                .unwrap_or(0)
                .min(xs.len())
                .max(lo);
            Ok(ZVal::Array(xs[lo..hi].to_vec()))
        }
        _ => Err(eval_err("unsupported PrimOp in frame ZIR")),
    }
}
