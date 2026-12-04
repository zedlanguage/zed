//! Strictly iterative RVSDG interpreter executing lowered [`PatchLoweredIr`]
//! driver functions (`Gamma` + `Theta` + `Lambda` + collection `PrimOp`s) to
//! verify bit-for-bit execution parity against [`crate::patch_eval::eval_patch_plan`]
//! and `zed-rt::patch`.

mod fn_vm;
mod prims;

use std::collections::{BTreeMap, BTreeSet};

use zed_ds::Id;
use zed_intern::SymId;

use crate::ir::{ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, RegionId, ValueId, ZirModule};
use crate::patch::PatchTargetKind;
use crate::patch_dynamic::DynamicDeltaEntry;
use crate::patch_eval::{PatchEvalAtoms, PatchEvalInput, PatchEvalResult};
use crate::patch_lower::PatchLoweredIr;
use crate::patch_validate::PatchPlanError;

pub(crate) use self::fn_vm::LoweredFnOverlayExec;
use self::fn_vm::{
    InterpAtomMap, decode_fn_overlay, encode_fn_input, eval_val_to_vm, vm_to_eval_val,
};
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
}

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
    let out = run_driver(module, lowered.driver_fn, arg, &atom_map)?;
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
    if lowered.plan.dynamic_delta.is_none() {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "eval_lowered_dynamic_patch_zir requires a dynamic patch plan",
        });
    }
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

fn encode_eval_input(
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    atom_map: &mut InterpAtomMap,
) -> Result<VmVal, PatchPlanError> {
    match (lowered.plan.target_kind, input) {
        (PatchTargetKind::Map, PatchEvalInput::Map(m)) => {
            let mut map = BTreeMap::new();
            for (&k, &v) in m {
                map.insert(k, eval_val_to_vm(v, atom_map));
            }
            Ok(VmVal::Map(map))
        }
        (
            PatchTargetKind::FunctionOverride,
            PatchEvalInput::FunctionOverride {
                base,
                divergent_keys,
            },
        ) => Ok(encode_fn_input(
            base,
            divergent_keys,
            lowered.missing_atom,
            atom_map,
        )),
        (PatchTargetKind::RankArray, PatchEvalInput::RankArray(xs)) => {
            let mut out = Vec::with_capacity(xs.len());
            for &v in xs {
                out.push(eval_val_to_vm(v, atom_map));
            }
            Ok(VmVal::Array(out))
        }
        (PatchTargetKind::Seq, PatchEvalInput::Seq(items)) => {
            let mut out = Vec::with_capacity(items.len());
            for &(k, v) in items {
                out.push(VmVal::Tuple(vec![
                    VmVal::Int(k),
                    eval_val_to_vm(v, atom_map),
                ]));
            }
            Ok(VmVal::Array(out))
        }
        _ => Err(eval_err(
            "lowered patch VM input does not match target_kind",
        )),
    }
}

fn decode_eval_output(
    module: &ZirModule,
    out: &VmVal,
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    atom_map: InterpAtomMap,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    if let VmVal::Atom(sym) = *out {
        if sym == lowered.oob_atom {
            return Ok(PatchEvalResult::OutOfBounds(atoms.out_of_bounds));
        }
        if sym == lowered.missing_atom {
            return Ok(PatchEvalResult::MissingOrigin(atoms.missing));
        }
        return Err(eval_err(
            "unexpected top-level atom from lowered patch driver",
        ));
    }
    match (lowered.plan.target_kind, out) {
        (PatchTargetKind::Map, VmVal::Map(m)) => {
            let mut decoded = BTreeMap::new();
            for (&k, v) in m {
                decoded.insert(k, vm_to_eval_val(v, &atom_map)?);
            }
            Ok(PatchEvalResult::Map(decoded))
        }
        (PatchTargetKind::FunctionOverride, _) => {
            decode_fn_overlay(module, lowered, input, out, atom_map, atoms)
        }
        (PatchTargetKind::RankArray, VmVal::Array(xs)) => {
            let mut decoded = Vec::with_capacity(xs.len());
            for v in xs {
                decoded.push(vm_to_eval_val(v, &atom_map)?);
            }
            Ok(PatchEvalResult::RankArray(decoded))
        }
        (PatchTargetKind::Seq, VmVal::Array(xs)) => {
            let mut decoded = Vec::with_capacity(xs.len());
            for item in xs {
                let VmVal::Tuple(parts) = item else {
                    return Err(eval_err("expected (key, val) tuple in Seq driver output"));
                };
                let [VmVal::Int(k), val] = parts.as_slice() else {
                    return Err(eval_err("expected (Int, val) 2-tuple in Seq driver output"));
                };
                let v = vm_to_eval_val(val, &atom_map)?;
                decoded.push((*k, v));
            }
            Ok(PatchEvalResult::Seq(decoded))
        }
        _ => Err(eval_err("lowered patch driver output kind mismatch")),
    }
}

fn run_driver(
    module: &ZirModule,
    fid: FuncId,
    arg: VmVal,
    atom_map: &InterpAtomMap,
) -> Result<VmVal, PatchPlanError> {
    let func = module
        .funcs
        .get(fid)
        .ok_or(eval_err("invalid driver FuncId"))?;
    run_region(module, func.body, &[arg], atom_map)
}

pub(super) fn run_region(
    module: &ZirModule,
    entry_region: RegionId,
    args: &[VmVal],
    atom_map: &InterpAtomMap,
) -> Result<VmVal, PatchPlanError> {
    let mut vals: Vec<Option<VmVal>> = vec![None; module.values.len()];
    bind_region_params(module, entry_region, args, &mut vals)?;
    let mut stack: Vec<(Frame, NodeId)> = Vec::new();
    let mut cur = Frame {
        region: entry_region,
        cursor: 0,
        theta_loop: None,
    };
    loop {
        let reg = module
            .regions
            .get(cur.region)
            .ok_or(eval_err("region out of bounds"))?;
        if cur.cursor < reg.nodes.len() {
            let nid = reg.nodes[cur.cursor];
            cur.cursor += 1;
            if let Some(child) = step_node(module, nid, &mut vals, atom_map)? {
                if stack.len() >= MAX_CALL_DEPTH {
                    return Err(eval_err("VM frame depth budget exceeded"));
                }
                stack.push((cur, nid));
                cur = child;
            }
            continue;
        }
        let results = read_vals(&vals, &reg.results)?;
        let out_slice = if let Some(mut th) = cur.theta_loop {
            let Some(VmVal::Bool(cont)) = results.first() else {
                return Err(eval_err("ThetaBody result[0] is not Bool"));
            };
            if *cont {
                th.iters += 1;
                if th.iters > MAX_THETA_ITERS {
                    return Err(eval_err("Theta iteration budget exceeded"));
                }
                bind_region_params(module, th.body, &results[1..], &mut vals)?;
                cur = Frame {
                    region: th.body,
                    cursor: 0,
                    theta_loop: Some(th),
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
        bind_node_outputs(module, dest_nid, out_slice, &mut vals)?;
        cur = parent;
    }
}

fn step_node(
    module: &ZirModule,
    nid: NodeId,
    vals: &mut [Option<VmVal>],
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
        NodeKind::Const(cid) => {
            let c = module
                .const_val(cid)
                .ok_or(eval_err("const out of bounds"))?;
            let v = match c {
                ConstVal::Bool(b) => VmVal::Bool(*b),
                ConstVal::Int(i) => VmVal::Int(i.to_i64().unwrap_or(0)),
                ConstVal::Atom(s) => VmVal::Atom(*s),
                _ => return Err(eval_err("unsupported ConstVal in patch VM")),
            };
            bind_node_outputs(module, nid, &[v], vals)?;
            Ok(None)
        }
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
            bind_region_params(module, func.body, &call_args, vals)?;
            Ok(Some(Frame {
                region: func.body,
                cursor: 0,
                theta_loop: None,
            }))
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => step_indirect_apply(module, nid, inputs, vals),
        NodeKind::Gamma { branches } => step_gamma_node(module, branches, inputs, vals),
        NodeKind::Theta { body } => {
            let init = read_vals(vals, inputs)?;
            bind_region_params(module, body, &init, vals)?;
            Ok(Some(Frame {
                region: body,
                cursor: 0,
                theta_loop: Some(ThetaState { body, iters: 0 }),
            }))
        }
        _ => Err(eval_err("unsupported NodeKind in patch VM")),
    }
}

fn step_gamma_node(
    module: &ZirModule,
    branches: crate::ir::IdSpan,
    inputs: &[ValueId],
    vals: &mut [Option<VmVal>],
) -> Result<Option<Frame>, PatchPlanError> {
    let idx = match read_val(vals, inputs[0])? {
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
    }))
}

fn step_indirect_apply(
    module: &ZirModule,
    nid: NodeId,
    inputs: &[ValueId],
    vals: &mut [Option<VmVal>],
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
            bind_region_params(module, body, &reg_params, vals)?;
            Ok(Some(Frame {
                region: body,
                cursor: 0,
                theta_loop: None,
            }))
        }
        _ => Err(eval_err("Indirect Apply callee is not callable")),
    }
}

fn bind_region_params(
    module: &ZirModule,
    rid: RegionId,
    params: &[VmVal],
    vals: &mut [Option<VmVal>],
) -> Result<(), PatchPlanError> {
    let reg = module
        .regions
        .get(rid)
        .ok_or(eval_err("region out of bounds"))?;
    if reg.params.len() != params.len() {
        return Err(eval_err("region param arity mismatch"));
    }
    for (&vid, val) in reg.params.iter().zip(params.iter()) {
        vals[vid.index()] = Some(val.clone());
    }
    Ok(())
}

fn bind_node_outputs(
    module: &ZirModule,
    nid: NodeId,
    outs: &[VmVal],
    vals: &mut [Option<VmVal>],
) -> Result<(), PatchPlanError> {
    let out_ids = module
        .node_outputs(nid)
        .ok_or(eval_err("node outputs out of bounds"))?;
    if out_ids.len() != outs.len() {
        return Err(eval_err("node output arity mismatch"));
    }
    for (&vid, val) in out_ids.iter().zip(outs.iter()) {
        vals[vid.index()] = Some(val.clone());
    }
    Ok(())
}

fn read_val(vals: &[Option<VmVal>], vid: ValueId) -> Result<VmVal, PatchPlanError> {
    let Some(Some(val)) = vals.get(vid.index()) else {
        return Err(eval_err("unassigned ValueId in patch VM"));
    };
    Ok(val.clone())
}

fn read_vals(vals: &[Option<VmVal>], ids: &[ValueId]) -> Result<Vec<VmVal>, PatchPlanError> {
    ids.iter().map(|&id| read_val(vals, id)).collect()
}
