//! Bijective user/failure atom registry (`InterpAtomMap`) and lowered RVSDG
//! `Lambda` closure execution backing [`crate::patch_eval::EvalFunctionOverlay`].

use std::collections::{BTreeMap, BTreeSet};

use zed_intern::SymId;

use crate::ir::{ConstVal, NodeKind, PrimOp, RegionId, ZirModule};
use crate::patch::{
    EvalFunctionOverlay, EvalFunctionSlot, PatchEditSpec, PatchOpKind, PatchTargetKind,
};
use crate::patch_eval::{
    PATCH_EVAL_ATOM_OVERFLOW, PatchEvalAtoms, PatchEvalInput, PatchEvalResult, PatchEvalVal,
};
use crate::patch_lower::PatchLoweredIr;
use crate::patch_validate::PatchPlanError;

use super::{VmVal, eval_err, run_region};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct InterpAtomMap {
    id_to_sym: BTreeMap<u32, SymId>,
    sym_to_id: BTreeMap<SymId, u32>,
    pub(super) overflow_sym: SymId,
    next_fresh_sym: u32,
}

impl InterpAtomMap {
    pub(super) fn new(module: &ZirModule, lowered: &PatchLoweredIr, atoms: PatchEvalAtoms) -> Self {
        let mut max_sym = lowered
            .exists_atom
            .0
            .max(lowered.missing_atom.0)
            .max(lowered.oob_atom.0);
        for &(_, sym) in &lowered.custom_atoms {
            max_sym = max_sym.max(sym.0);
        }
        for (_, cv) in module.consts.iter_enumerated() {
            if let ConstVal::Atom(sym) = cv {
                max_sym = max_sym.max(sym.0);
            }
        }
        for (_, node) in module.nodes.iter_enumerated() {
            if let NodeKind::Prim(PrimOp::AtomIs(sym)) = node.kind {
                max_sym = max_sym.max(sym.0);
            }
        }
        let mut map = Self {
            id_to_sym: BTreeMap::new(),
            sym_to_id: BTreeMap::new(),
            overflow_sym: SymId(0),
            next_fresh_sym: max_sym.saturating_add(1).max(0x4000_0000),
        };
        map.seed_pair(atoms.exists, lowered.exists_atom);
        map.seed_pair(atoms.missing, lowered.missing_atom);
        map.seed_pair(atoms.out_of_bounds, lowered.oob_atom);
        for &(cid, sym) in &lowered.custom_atoms {
            map.seed_pair(cid, sym);
        }
        map.overflow_sym = map.intern_atom_id(PATCH_EVAL_ATOM_OVERFLOW);
        map
    }

    fn seed_pair(&mut self, id: u32, sym: SymId) {
        self.id_to_sym.entry(id).or_insert(sym);
        self.sym_to_id.entry(sym).or_insert(id);
    }

    pub(super) fn intern_atom_id(&mut self, id: u32) -> SymId {
        if let Some(&sym) = self.id_to_sym.get(&id) {
            return sym;
        }
        let sym = SymId(self.next_fresh_sym);
        self.next_fresh_sym = self.next_fresh_sym.saturating_add(1);
        self.id_to_sym.insert(id, sym);
        self.sym_to_id.insert(sym, id);
        sym
    }

    pub(super) fn resolve_sym(&self, sym: SymId) -> u32 {
        self.sym_to_id.get(&sym).copied().unwrap_or(sym.0)
    }
}

pub(super) fn eval_val_to_vm(v: PatchEvalVal, atom_map: &mut InterpAtomMap) -> VmVal {
    match v {
        PatchEvalVal::Int(n) => VmVal::Int(n),
        PatchEvalVal::Atom(id) => VmVal::Atom(atom_map.intern_atom_id(id)),
    }
}

pub(super) fn vm_to_eval_val(
    v: &VmVal,
    atom_map: &InterpAtomMap,
) -> Result<PatchEvalVal, PatchPlanError> {
    match *v {
        VmVal::Int(n) => Ok(PatchEvalVal::Int(n)),
        VmVal::Atom(sym) => Ok(PatchEvalVal::Atom(atom_map.resolve_sym(sym))),
        _ => Err(eval_err(
            "expected Int or Atom value in lowered patch VM output",
        )),
    }
}

#[derive(Clone, Debug)]
pub(crate) struct LoweredFnOverlayExec {
    module: ZirModule,
    closure_body: RegionId,
    param_count: u32,
    captures: Vec<VmVal>,
    atom_map: InterpAtomMap,
}

impl LoweredFnOverlayExec {
    pub(crate) fn eval_at(&self, key: i64) -> Result<Option<PatchEvalVal>, PatchPlanError> {
        if self.param_count != 1 {
            return Err(eval_err("expected unary overlay Lambda in lowered patch"));
        }
        let mut args = Vec::with_capacity(1 + self.captures.len());
        args.push(VmVal::Int(key));
        args.extend(self.captures.iter().cloned());
        let out = run_region(&self.module, self.closure_body, &args, &self.atom_map)?;
        let VmVal::Tuple(parts) = out else {
            return Err(eval_err("overlay Lambda did not return (Bool, val) tuple"));
        };
        let [VmVal::Bool(present), val] = parts.as_slice() else {
            return Err(eval_err("malformed (Bool, val) tuple from overlay Lambda"));
        };
        if !*present {
            Ok(None)
        } else {
            Ok(Some(vm_to_eval_val(val, &self.atom_map)?))
        }
    }
}

pub(super) fn encode_fn_input(
    base: &BTreeMap<i64, PatchEvalVal>,
    divergent_keys: &BTreeSet<i64>,
    missing_atom: SymId,
    atom_map: &mut InterpAtomMap,
) -> VmVal {
    let mut vm_base = BTreeMap::new();
    for (&k, &v) in base {
        vm_base.insert(k, eval_val_to_vm(v, atom_map));
    }
    VmVal::HostBaseFn {
        base: vm_base,
        divergent_keys: divergent_keys.clone(),
        dummy_atom: missing_atom,
    }
}

pub(super) fn decode_fn_overlay(
    module: &ZirModule,
    lowered: &PatchLoweredIr,
    input: &PatchEvalInput,
    out: &VmVal,
    atom_map: InterpAtomMap,
    atoms: PatchEvalAtoms,
) -> Result<PatchEvalResult, PatchPlanError> {
    let PatchEvalInput::FunctionOverride {
        base,
        divergent_keys,
    } = input
    else {
        return Err(eval_err("expected FunctionOverride input"));
    };
    let VmVal::Closure {
        body,
        param_count,
        captures,
    } = out
    else {
        return Err(eval_err(
            "expected Closure output from FunctionOverride driver",
        ));
    };
    let Some(VmVal::Map(eager_vm)) = captures.get(1) else {
        return Err(eval_err(
            "expected eager override Map in Closure capture[1]",
        ));
    };
    let mut overrides: BTreeMap<i64, EvalFunctionSlot> = BTreeMap::new();
    for (&k, pair) in eager_vm {
        let VmVal::Tuple(parts) = pair else {
            return Err(eval_err("expected (Bool, val) tuple in eager override Map"));
        };
        let [VmVal::Bool(fp), fv] = parts.as_slice() else {
            return Err(eval_err("malformed eager override tuple"));
        };
        let slot = if *fp {
            EvalFunctionSlot::Value(vm_to_eval_val(fv, &atom_map)?)
        } else {
            EvalFunctionSlot::Tombstone
        };
        overrides.insert(k, slot);
    }
    collect_deferred_groups(&lowered.plan.edits, &mut overrides);
    Ok(PatchEvalResult::FunctionOverlay(EvalFunctionOverlay {
        overrides,
        base: base.clone(),
        divergent_keys: divergent_keys.clone(),
        atoms,
        zir_exec: Some(Box::new(LoweredFnOverlayExec {
            module: module.clone(),
            closure_body: *body,
            param_count: *param_count,
            captures: captures.clone(),
            atom_map,
        })),
    }))
}

fn collect_deferred_groups(
    edits: &[PatchEditSpec],
    overrides: &mut BTreeMap<i64, EvalFunctionSlot>,
) {
    let mut i = 0usize;
    while i < edits.len() {
        let key = edits[i].key;
        let start = i;
        while i < edits.len() && edits[i].key == key {
            i += 1;
        }
        overrides
            .entry(key)
            .or_insert_with(|| EvalFunctionSlot::Deferred(edits[start..i].to_vec()));
    }
}

pub(super) fn encode_eval_input(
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
            let mut seen = BTreeSet::new();
            let check_unique = lowered.plan.dynamic_delta.is_none();
            for &(k, v) in items {
                if check_unique && !seen.insert(k) {
                    return Err(eval_err("duplicate origin key in input Seq"));
                }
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

pub(super) fn decode_eval_output(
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
            let mut seen = BTreeSet::new();
            let check_unique =
                lowered.plan.dynamic_delta.is_none() && lowered.plan.op_kind == PatchOpKind::Splice;
            for item in xs {
                let VmVal::Tuple(parts) = item else {
                    return Err(eval_err("expected (key, val) tuple in Seq driver output"));
                };
                let [VmVal::Int(k), val] = parts.as_slice() else {
                    return Err(eval_err("expected (Int, val) 2-tuple in Seq driver output"));
                };
                if check_unique && !seen.insert(*k) {
                    return Err(eval_err("Seq splice insert collided with kept origin key"));
                }
                let v = vm_to_eval_val(val, &atom_map)?;
                decoded.push((*k, v));
            }
            Ok(PatchEvalResult::Seq(decoded))
        }
        _ => Err(eval_err("lowered patch driver output kind mismatch")),
    }
}
