//! Strictly iterative RVSDG interpreter executing lowered [`PatchLoweredIr`]
//! driver functions (`Gamma` + `Theta` + `Lambda` + collection `PrimOp`s) to
//! verify bit-for-bit execution parity against [`crate::patch_eval::eval_patch_plan`]
//! and `zed-rt::patch`.

#![forbid(unsafe_code)]

mod fn_vm;
mod prims;

use std::collections::{BTreeMap, BTreeSet};

use zed_hash::FastHashMap;
use zed_intern::SymId;

use crate::ir::{ApplyTarget, ConstVal, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::patch_dynamic::DynamicDeltaEntry;
use crate::patch_eval::{PatchEvalAtoms, PatchEvalInput, PatchEvalResult};
use crate::patch_lower::PatchLoweredIr;
use crate::patch_validate::PatchPlanError;

pub(crate) use self::fn_vm::LoweredFnOverlayExec;
use self::fn_vm::{InterpAtomMap, decode_eval_output, encode_eval_input};
use self::prims::eval_prim;

const MAX_THETA_ITERS: u64 = 50_000;
const MAX_CALL_DEPTH: usize = 256;

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum VmVal {
    Int(i64),
    Bool(bool),
    Atom(SymId),
    Tuple(Vec<VmVal>),
    Array(Vec<VmVal>),
    Map(BTreeMap<i64, VmVal>),
    HostBaseFn {
        base: BTreeMap<i64, VmVal>,
        divergent_keys: BTreeSet<i64>,
        dummy_atom: SymId,
    },
    Closure {
        body: RegionId,
        param_count: u32,
        captures: Vec<VmVal>,
    },
}

struct Frame {
    region: RegionId,
    cursor: usize,
    theta_loop: Option<ThetaState>,
    owns_env: bool,
}

type VmEnv = FastHashMap<ValueId, VmVal>;

struct ThetaState {
    body: RegionId,
    iters: u64,
}

/// Executes `lowered.driver_fn` inside `module` on `input` using a strictly
/// iterative frame stack machine, decoding the result back into [`PatchEvalResult`].
pub fn eval_lowered_patch_zir(
    module: &ZirModule,
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    let mut atom_map = InterpAtomMap::new(module, lowered, atoms);
    let arg = encode_eval_input(lowered, input, &mut atom_map)?;
    let driver = module
        .funcs
        .get(lowered.driver_fn)
        .ok_or(eval_err("invalid driver FuncId"))?;
    let out = run_region(module, driver.body, &[arg], &atom_map)?;
    decode_eval_output(module, &out, lowered, input, atom_map, atoms)
}

/// Executes a lowered dynamic `PatchPlan` / `SplicePlan` RVSDG driver taking
/// `(target, delta_batch)` and decodes the output back into [`PatchEvalResult`].
pub fn eval_lowered_dynamic_patch_zir(
    module: &ZirModule,
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    delta: &[DynamicDeltaEntry],
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    let spec = lowered
        .plan
        .dynamic_delta
        .ok_or(PatchPlanError::InvalidDynamicPatch {
            reason: "eval_lowered_dynamic_patch_zir requires a dynamic patch plan",
        })?;
    spec.validate_delta_len(delta.len())?;
    let mut atom_map = InterpAtomMap::new(module, lowered, atoms);
    let arg = encode_eval_input(lowered, input, &mut atom_map)?;
    let delta_vm = VmVal::Array(
        delta
            .iter()
            .map(|e| {
                VmVal::Tuple(vec![
                    VmVal::Int(e.key),
                    VmVal::Int(i64::from(e.kind.tag()) - 1),
                    VmVal::Int(e.value),
                ])
            })
            .collect(),
    );
    let func = module
        .funcs
        .get(lowered.driver_fn)
        .ok_or(eval_err("invalid driver FuncId"))?;
    let out = run_region(module, func.body, &[arg, delta_vm], &atom_map)?;
    decode_eval_output(module, &out, lowered, input, atom_map, atoms)
}

pub(super) const fn eval_err(reason: &'static str) -> PatchPlanError {
    PatchPlanError::Eval { reason }
}

pub(super) fn run_region(
    module: &ZirModule,
    entry_region: RegionId,
    args: &[VmVal],
    atom_map: &InterpAtomMap,
) -> Result<VmVal, PatchPlanError> {
    let mut cur_env = VmEnv::default();
    bind_region_params(module, entry_region, args, &mut cur_env)?;
    let mut saved_envs: Vec<VmEnv> = Vec::new();
    let mut stack: Vec<(Frame, NodeId)> = Vec::new();
    let mut cur = Frame {
        region: entry_region,
        cursor: 0,
        theta_loop: None,
        owns_env: true,
    };
    loop {
        let reg = module
            .regions
            .get(cur.region)
            .ok_or(eval_err("region out of bounds"))?;
        if cur.cursor < reg.nodes.len() {
            let nid = reg.nodes[cur.cursor];
            cur.cursor += 1;
            if let Some(child) = step_node(module, nid, &mut cur_env, &mut saved_envs, atom_map)? {
                if stack.len() >= MAX_CALL_DEPTH {
                    return Err(eval_err("VM frame depth budget exceeded"));
                }
                stack.push((cur, nid));
                cur = child;
            }
            continue;
        }
        let results = read_vals(&cur_env, &reg.results)?;
        let out_slice = if let Some(mut th) = cur.theta_loop {
            let Some(VmVal::Bool(cont)) = results.first() else {
                return Err(eval_err("ThetaBody result[0] is not Bool"));
            };
            if *cont {
                th.iters += 1;
                if th.iters > MAX_THETA_ITERS {
                    return Err(eval_err("Theta iteration budget exceeded"));
                }
                bind_region_params(module, th.body, &results[1..], &mut cur_env)?;
                cur = Frame {
                    region: th.body,
                    cursor: 0,
                    theta_loop: Some(th),
                    owns_env: false,
                };
                continue;
            }
            &results[1..]
        } else {
            &results[..]
        };
        let Some((parent, dest_nid)) = stack.pop() else {
            return results
                .into_iter()
                .next()
                .ok_or(eval_err("driver returned zero values"));
        };
        if cur.owns_env {
            cur_env = saved_envs
                .pop()
                .ok_or(eval_err("empty VM environment stack"))?;
        }
        bind_node_outputs(module, dest_nid, out_slice, &mut cur_env)?;
        cur = parent;
    }
}

fn step_node(
    module: &ZirModule,
    nid: NodeId,
    vals: &mut VmEnv,
    saved_envs: &mut Vec<VmEnv>,
    atom_map: &InterpAtomMap,
) -> Result<Option<Frame>, PatchPlanError> {
    let node = module
        .nodes
        .get(nid)
        .ok_or(eval_err("node out of bounds"))?;
    let inputs = module
        .node_inputs(nid)
        .ok_or(eval_err("node inputs out of bounds"))?;
    match node.kind {
        NodeKind::Const(cid) => step_const_node(module, nid, cid, vals),
        NodeKind::Prim(op) => {
            let args = read_vals(vals, inputs)?;
            let out = eval_prim(op, &args, atom_map)?;
            bind_node_outputs(module, nid, &[out], vals)?;
            Ok(None)
        }
        NodeKind::Lambda {
            body, param_count, ..
        } => {
            let captures = read_vals(vals, inputs)?;
            let clo = VmVal::Closure {
                body,
                param_count,
                captures,
            };
            bind_node_outputs(module, nid, &[clo], vals)?;
            Ok(None)
        }
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            let func = module
                .funcs
                .get(fid)
                .ok_or(eval_err("Direct Apply FuncId out of bounds"))?;
            let call_args = read_vals(vals, inputs)?;
            let mut callee_env = VmEnv::default();
            bind_region_params(module, func.body, &call_args, &mut callee_env)?;
            saved_envs.push(std::mem::replace(vals, callee_env));
            Ok(Some(Frame {
                region: func.body,
                cursor: 0,
                theta_loop: None,
                owns_env: true,
            }))
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => step_indirect_apply(module, nid, inputs, vals, saved_envs),
        NodeKind::Gamma { branches } => step_gamma_node(module, branches, inputs, vals),
        NodeKind::Theta { body } => {
            let init = read_vals(vals, inputs)?;
            bind_region_params(module, body, &init, vals)?;
            Ok(Some(Frame {
                region: body,
                cursor: 0,
                theta_loop: Some(ThetaState { body, iters: 0 }),
                owns_env: false,
            }))
        }
        _ => Err(eval_err("unsupported NodeKind in patch VM")),
    }
}

fn step_const_node(
    module: &ZirModule,
    nid: NodeId,
    cid: crate::ir::ConstId,
    vals: &mut VmEnv,
) -> Result<Option<Frame>, PatchPlanError> {
    let c = module
        .const_val(cid)
        .ok_or(eval_err("const out of bounds"))?;
    let v = match c {
        ConstVal::Bool(b) => VmVal::Bool(*b),
        ConstVal::Int(i) => VmVal::Int(
            i.to_i64()
                .ok_or(eval_err("integer constant outside i64 patch domain"))?,
        ),
        ConstVal::Atom(s) => VmVal::Atom(*s),
        _ => return Err(eval_err("unsupported ConstVal in patch VM")),
    };
    bind_node_outputs(module, nid, &[v], vals)?;
    Ok(None)
}

fn step_gamma_node(
    module: &ZirModule,
    branches: crate::ir::IdSpan,
    inputs: &[ValueId],
    vals: &mut VmEnv,
) -> Result<Option<Frame>, PatchPlanError> {
    let Some(&pred_id) = inputs.first() else {
        return Err(eval_err("Gamma node missing predicate input"));
    };
    let idx = match read_val(vals, pred_id)? {
        VmVal::Bool(false) => 0usize,
        VmVal::Bool(true) => 1usize,
        _ => return Err(eval_err("Gamma predicate is not Bool")),
    };
    let brs = module
        .gamma_branches(branches)
        .ok_or(eval_err("Gamma branches out of bounds"))?;
    let br = *brs
        .get(idx)
        .ok_or(eval_err("Gamma branch index out of bounds"))?;
    let fwd = read_vals(vals, &inputs[1..])?;
    bind_region_params(module, br, &fwd, vals)?;
    Ok(Some(Frame {
        region: br,
        cursor: 0,
        theta_loop: None,
        owns_env: false,
    }))
}

fn step_indirect_apply(
    module: &ZirModule,
    nid: NodeId,
    inputs: &[ValueId],
    vals: &mut VmEnv,
    saved_envs: &mut Vec<VmEnv>,
) -> Result<Option<Frame>, PatchPlanError> {
    let Some(&callee_id) = inputs.first() else {
        return Err(eval_err("Indirect Apply missing callee"));
    };
    let callee = read_val(vals, callee_id)?;
    let call_args = read_vals(vals, &inputs[1..])?;
    match callee {
        VmVal::HostBaseFn {
            base,
            divergent_keys,
            dummy_atom,
        } => {
            let [VmVal::Int(key)] = call_args.as_slice() else {
                return Err(eval_err("HostBaseFn expects single Int key"));
            };
            if divergent_keys.contains(key) {
                return Err(eval_err("forced evaluation of divergent base function key"));
            }
            let pair = match base.get(key) {
                Some(v) => VmVal::Tuple(vec![VmVal::Bool(true), v.clone()]),
                None => VmVal::Tuple(vec![VmVal::Bool(false), VmVal::Atom(dummy_atom)]),
            };
            bind_node_outputs(module, nid, &[pair], vals)?;
            Ok(None)
        }
        VmVal::Closure {
            body,
            param_count,
            captures,
        } => {
            if call_args.len() != param_count as usize {
                return Err(eval_err("Closure call argument arity mismatch"));
            }
            let mut reg_params = Vec::with_capacity(call_args.len() + captures.len());
            reg_params.extend(call_args);
            reg_params.extend(captures);
            let mut callee_env = VmEnv::default();
            bind_region_params(module, body, &reg_params, &mut callee_env)?;
            saved_envs.push(std::mem::replace(vals, callee_env));
            Ok(Some(Frame {
                region: body,
                cursor: 0,
                theta_loop: None,
                owns_env: true,
            }))
        }
        _ => Err(eval_err("Indirect Apply callee is not callable")),
    }
}

fn bind_region_params(
    module: &ZirModule,
    rid: RegionId,
    params: &[VmVal],
    vals: &mut VmEnv,
) -> Result<(), PatchPlanError> {
    let reg = module
        .regions
        .get(rid)
        .ok_or(eval_err("region out of bounds"))?;
    if reg.params.len() != params.len() {
        return Err(eval_err("region param arity mismatch"));
    }
    for (&vid, val) in reg.params.iter().zip(params.iter()) {
        vals.insert(vid, val.clone());
    }
    Ok(())
}

fn bind_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    outs: &[VmVal],
    vals: &mut VmEnv,
) -> Result<(), PatchPlanError> {
    let out_ids = module
        .node_outputs(nid)
        .ok_or(eval_err("node outputs out of bounds"))?;
    if out_ids.len() != outs.len() {
        return Err(eval_err("node output arity mismatch"));
    }
    for (&vid, val) in out_ids.iter().zip(outs.iter()) {
        vals.insert(vid, val.clone());
    }
    Ok(())
}

fn read_val(vals: &VmEnv, vid: ValueId) -> Result<VmVal, PatchPlanError> {
    vals.get(&vid)
        .cloned()
        .ok_or(eval_err("unassigned ValueId in patch VM"))
}

fn read_vals(vals: &VmEnv, ids: &[ValueId]) -> Result<Vec<VmVal>, PatchPlanError> {
    ids.iter().map(|&id| read_val(vals, id)).collect()
}
