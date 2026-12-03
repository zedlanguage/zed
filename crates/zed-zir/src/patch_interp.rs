//! Strictly iterative RVSDG interpreter executing lowered [`PatchLoweredIr`]
//! driver functions (`Gamma` + `Theta` + collection `PrimOp`s) to verify
//! bit-for-bit execution parity against [`crate::patch_eval::eval_patch_plan`]
//! and `zed-rt::patch`.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_intern::SymId;

use crate::ir::{ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};
use crate::patch::PatchTargetKind;
use crate::patch_eval::{PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal};
use crate::patch_lower::PatchLoweredIr;
use crate::patch_validate::PatchPlanError;

const MAX_THETA_ITERS: u64 = 50_000;

#[derive(Clone, Debug, PartialEq, Eq)]
enum VmVal {
    Int(i64),
    Bool(bool),
    Atom(SymId),
    Tuple(Vec<VmVal>),
    Array(Vec<VmVal>),
    Map(BTreeMap<i64, VmVal>),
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
    let arg = encode_eval_input(lowered, input, atoms)?;
    let out = run_driver(module, lowered.driver_fn, arg)?;
    decode_eval_output(&out, lowered, atoms)
}

const fn eval_err(reason: &'static str) -> PatchPlanError {
    PatchPlanError::Eval { reason }
}

fn encode_eval_input(
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    atoms: PatchEvalAtoms,
) -> Result<VmVal, PatchPlanError> {
    match (lowered.plan.target_kind, input) {
        (PatchTargetKind::Map, PatchEvalInput::Map(m))
        | (PatchTargetKind::FunctionOverride, PatchEvalInput::FunctionOverride { base: m, .. }) => {
            let mut map = BTreeMap::new();
            for (&k, &v) in m {
                map.insert(k, eval_val_to_vm(v, lowered, atoms));
            }
            Ok(VmVal::Map(map))
        }
        (PatchTargetKind::RankArray, PatchEvalInput::RankArray(xs)) => {
            let mut out = Vec::with_capacity(xs.len());
            for &v in xs {
                out.push(eval_val_to_vm(v, lowered, atoms));
            }
            Ok(VmVal::Array(out))
        }
        (PatchTargetKind::Seq, PatchEvalInput::Seq(items)) => {
            let mut out = Vec::with_capacity(items.len());
            for &(k, v) in items {
                out.push(VmVal::Tuple(vec![
                    VmVal::Int(k),
                    eval_val_to_vm(v, lowered, atoms),
                ]));
            }
            Ok(VmVal::Array(out))
        }
        _ => Err(eval_err(
            "lowered patch VM input does not match target_kind",
        )),
    }
}

fn eval_val_to_vm(v: PatchEvalVal, lowered: &PatchLoweredIr, atoms: PatchEvalAtoms) -> VmVal {
    match v {
        PatchEvalVal::Int(n) => VmVal::Int(n),
        PatchEvalVal::Atom(id) if id == atoms.exists => VmVal::Atom(lowered.exists_atom),
        PatchEvalVal::Atom(id) if id == atoms.missing => VmVal::Atom(lowered.missing_atom),
        PatchEvalVal::Atom(id) if id == atoms.out_of_bounds => VmVal::Atom(lowered.oob_atom),
        PatchEvalVal::Atom(id) => {
            for &(cid, sym) in &lowered.custom_atoms {
                if cid == id {
                    return VmVal::Atom(sym);
                }
            }
            VmVal::Atom(SymId(id))
        }
    }
}

fn vm_to_eval_val(
    v: &VmVal,
    lowered: &PatchLoweredIr,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalVal, PatchPlanError> {
    match *v {
        VmVal::Int(n) => Ok(PatchEvalVal::Int(n)),
        VmVal::Atom(sym) => Ok(PatchEvalVal::Atom(sym_to_atom_id(sym, lowered, atoms))),
        _ => Err(eval_err(
            "expected Int or Atom value in lowered patch VM output",
        )),
    }
}

fn sym_to_atom_id(sym: SymId, lowered: &PatchLoweredIr, atoms: PatchEvalAtoms) -> u32 {
    if sym == lowered.exists_atom {
        return atoms.exists;
    }
    if sym == lowered.missing_atom {
        return atoms.missing;
    }
    if sym == lowered.oob_atom {
        return atoms.out_of_bounds;
    }
    for &(id, s) in &lowered.custom_atoms {
        if s == sym {
            return id;
        }
    }
    sym.0
}

fn decode_eval_output(
    out: &VmVal,
    lowered: &PatchLoweredIr,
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
        (PatchTargetKind::Map | PatchTargetKind::FunctionOverride, VmVal::Map(m)) => {
            let mut decoded = BTreeMap::new();
            for (&k, v) in m {
                decoded.insert(k, vm_to_eval_val(v, lowered, atoms)?);
            }
            Ok(PatchEvalResult::Map(decoded))
        }
        (PatchTargetKind::RankArray, VmVal::Array(xs)) => {
            let mut decoded = Vec::with_capacity(xs.len());
            for v in xs {
                decoded.push(vm_to_eval_val(v, lowered, atoms)?);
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
                let v = vm_to_eval_val(val, lowered, atoms)?;
                decoded.push((*k, v));
            }
            Ok(PatchEvalResult::Seq(decoded))
        }
        _ => Err(eval_err("lowered patch driver output kind mismatch")),
    }
}

fn run_driver(module: &ZirModule, fid: FuncId, arg: VmVal) -> Result<VmVal, PatchPlanError> {
    let func = module
        .funcs
        .get(fid)
        .ok_or(eval_err("invalid driver FuncId"))?;
    let mut vals: Vec<Option<VmVal>> = vec![None; module.values.len()];
    bind_region_params(module, func.body, &[arg], &mut vals)?;
    let mut stack: Vec<(Frame, NodeId)> = Vec::new();
    let mut cur = Frame {
        region: func.body,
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
            if let Some(child) = step_node(module, nid, &mut vals)? {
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
            let out = eval_prim(op, &args)?;
            bind_node_outputs(module, nid, &[out], vals)?;
            Ok(None)
        }
        NodeKind::Gamma { branches } => {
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

fn eval_prim(op: PrimOp, args: &[VmVal]) -> Result<VmVal, PatchPlanError> {
    match (op, args) {
        (PrimOp::Add, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Int(a.wrapping_add(*b))),
        (PrimOp::Mul, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Int(a.wrapping_mul(*b))),
        (PrimOp::Lt, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a < b)),
        (PrimOp::Le, [VmVal::Int(a), VmVal::Int(b)]) => Ok(VmVal::Bool(a <= b)),
        (PrimOp::And, [VmVal::Bool(a), VmVal::Bool(b)]) => Ok(VmVal::Bool(*a && *b)),
        (PrimOp::IsAnyAtom, [v]) => Ok(VmVal::Bool(matches!(v, VmVal::Atom(_)))),
        (PrimOp::AtomIs(sym), [v]) => Ok(VmVal::Bool(matches!(v, VmVal::Atom(s) if *s == sym))),
        (PrimOp::TupleMake, _) => Ok(VmVal::Tuple(args.to_vec())),
        (PrimOp::TupleGet(idx), [VmVal::Tuple(xs)]) => xs
            .get(idx as usize)
            .cloned()
            .ok_or(eval_err("TupleGet index out of bounds")),
        _ => eval_coll_prim(op, args),
    }
}

fn eval_coll_prim(op: PrimOp, args: &[VmVal]) -> Result<VmVal, PatchPlanError> {
    match (op, args) {
        (PrimOp::ArrayMake, _) => Ok(VmVal::Array(args.to_vec())),
        (PrimOp::ArrayLen, [VmVal::Array(xs)]) => Ok(VmVal::Int(xs.len() as i64)),
        (PrimOp::ArrayGet, [VmVal::Array(xs), VmVal::Int(i)]) => usize::try_from(*i)
            .ok()
            .and_then(|idx| xs.get(idx))
            .cloned()
            .ok_or(eval_err("ArrayGet out of bounds")),
        (PrimOp::ArraySet, [VmVal::Array(xs), VmVal::Int(i), val]) => {
            let mut out = xs.clone();
            let slot = usize::try_from(*i)
                .ok()
                .and_then(|idx| out.get_mut(idx))
                .ok_or(eval_err("ArraySet out of bounds"))?;
            *slot = val.clone();
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArrayPush, [VmVal::Array(xs), val]) => {
            let mut out = xs.clone();
            out.push(val.clone());
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArrayConcat, [VmVal::Array(a), VmVal::Array(b)]) => {
            let mut out = a.clone();
            out.extend_from_slice(b);
            Ok(VmVal::Array(out))
        }
        (PrimOp::ArraySlice, [VmVal::Array(xs), VmVal::Int(lo), VmVal::Int(hi)]) => {
            let slice = usize::try_from(*lo)
                .ok()
                .zip(usize::try_from(*hi).ok())
                .and_then(|(l, h)| xs.get(l..h))
                .ok_or(eval_err("ArraySlice out of bounds"))?;
            Ok(VmVal::Array(slice.to_vec()))
        }
        (PrimOp::MapMake, []) => Ok(VmVal::Map(BTreeMap::new())),
        (PrimOp::MapContains, [VmVal::Map(m), VmVal::Int(k)]) => Ok(VmVal::Bool(m.contains_key(k))),
        (PrimOp::MapGet, [VmVal::Map(m), VmVal::Int(k)]) => {
            m.get(k).cloned().ok_or(eval_err("MapGet key missing"))
        }
        (PrimOp::MapSet, [VmVal::Map(m), VmVal::Int(k), val]) => {
            let mut out = m.clone();
            out.insert(*k, val.clone());
            Ok(VmVal::Map(out))
        }
        (PrimOp::MapRemove, [VmVal::Map(m), VmVal::Int(k)]) => {
            let mut out = m.clone();
            out.remove(k);
            Ok(VmVal::Map(out))
        }
        _ => Err(eval_err("unsupported PrimOp or operand types in patch VM")),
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
