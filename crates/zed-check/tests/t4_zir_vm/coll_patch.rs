//! `PrimOp::CollPatch` interpreter support for the test-only ZIR VM (`t4_zir_vm`).

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_zir::{
    COLL_PATCH_FLAG_ARRAY_EDITS, COLL_PATCH_FLAG_CHECK_OOB, COLL_PATCH_FLAG_MAP,
    COLL_PATCH_FLAG_RANKED, COLL_PATCH_FLAG_SPLICE, RegionId, ZirModule,
};

use super::V;

#[derive(Clone, Copy)]
struct PatchAtomIds {
    set: SymId,
    insert: SymId,
    delete: SymId,
    update: SymId,
    exists: SymId,
    missing: SymId,
    oob: SymId,
}

enum EditOp {
    Set(V),
    Insert(V),
    Delete,
    Update { body: RegionId, captures: Vec<V> },
    Ignore,
}

enum MapSlot {
    Absent,
    Present(V),
    Failed(SymId),
}

fn atom_id(v: &V) -> Result<SymId, String> {
    match *v {
        V::Atom(s, _) => Ok(s),
        _ => Err(format!("expected Atom in CollPatch, got {v:?}")),
    }
}

fn decode_edit(raw: &V, atoms: PatchAtomIds, atom_heap: &[Vec<V>]) -> EditOp {
    match raw {
        V::Atom(tag, None) if *tag == atoms.delete => EditOp::Delete,
        V::Atom(tag, Some(slot)) => {
            let payload = match atom_heap.get(*slot).map(Vec::as_slice) {
                Some([single]) => single.clone(),
                Some(many) => V::Tuple(many.to_vec()),
                None => return EditOp::Ignore,
            };
            if *tag == atoms.set {
                EditOp::Set(payload)
            } else if *tag == atoms.insert {
                EditOp::Insert(payload)
            } else if *tag == atoms.update {
                match payload {
                    V::Closure { body, captures } => EditOp::Update { body, captures },
                    _ => EditOp::Ignore,
                }
            } else {
                EditOp::Ignore
            }
        }
        _ => EditOp::Ignore,
    }
}

fn extract_edits(
    raw: &V,
    flags: u32,
    atoms: PatchAtomIds,
    atom_heap: &[Vec<V>],
) -> Result<Vec<EditOp>, String> {
    if (flags & COLL_PATCH_FLAG_RANKED) != 0 {
        let V::Map(m) = raw else {
            return Err(format!("ranked CollPatch expects Map, got {raw:?}"));
        };
        Ok(m.values()
            .map(|e| decode_edit(e, atoms, atom_heap))
            .collect())
    } else if (flags & COLL_PATCH_FLAG_ARRAY_EDITS) != 0 {
        let V::Array(xs) = raw else {
            return Err(format!("array-edits CollPatch expects Array, got {raw:?}"));
        };
        Ok(xs
            .iter()
            .map(|e| decode_edit(e, atoms, atom_heap))
            .collect())
    } else {
        Ok(vec![decode_edit(raw, atoms, atom_heap)])
    }
}

pub(super) fn eval_coll_patch(
    module: &ZirModule,
    inputs: &[V],
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
    call_clo: &mut impl FnMut(
        &ZirModule,
        RegionId,
        &[V],
        V,
        &Interner,
        &mut Vec<Vec<V>>,
    ) -> Result<V, String>,
) -> Result<V, String> {
    if inputs.len() < 10 {
        return Err(format!("CollPatch expects 10 inputs, got {}", inputs.len()));
    }
    if matches!(inputs[0], V::Atom(..)) {
        return Ok(inputs[0].clone());
    }
    if matches!(inputs[1], V::Atom(..)) {
        return Ok(inputs[1].clone());
    }
    let flags = u32::try_from(inputs[2].as_int()?).map_err(|_| "bad CollPatch flags".to_owned())?;
    let atoms = PatchAtomIds {
        set: atom_id(&inputs[3])?,
        insert: atom_id(&inputs[4])?,
        delete: atom_id(&inputs[5])?,
        update: atom_id(&inputs[6])?,
        exists: atom_id(&inputs[7])?,
        missing: atom_id(&inputs[8])?,
        oob: atom_id(&inputs[9])?,
    };
    let V::Map(delta) = &inputs[1] else {
        return Err(format!("CollPatch delta must be Map, got {:?}", inputs[1]));
    };
    if delta.is_empty() {
        return Ok(inputs[0].clone());
    }
    if (flags & COLL_PATCH_FLAG_MAP) != 0 {
        eval_map_patch(
            module, &inputs[0], delta, flags, atoms, interner, atom_heap, call_clo,
        )
    } else if (flags & COLL_PATCH_FLAG_SPLICE) != 0 {
        eval_array_splice(
            module, &inputs[0], delta, flags, atoms, interner, atom_heap, call_clo,
        )
    } else {
        eval_array_patch(
            module, &inputs[0], delta, flags, atoms, interner, atom_heap, call_clo,
        )
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "test VM patch evaluator threads module, delta, flags, atoms, and callback"
)]
fn eval_map_patch(
    module: &ZirModule,
    coll: &V,
    delta: &BTreeMap<V, V>,
    flags: u32,
    atoms: PatchAtomIds,
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
    call_clo: &mut impl FnMut(
        &ZirModule,
        RegionId,
        &[V],
        V,
        &Interner,
        &mut Vec<Vec<V>>,
    ) -> Result<V, String>,
) -> Result<V, String> {
    let V::Map(base) = coll else {
        return Err(format!("map CollPatch expects Map, got {coll:?}"));
    };
    let mut out = base.clone();
    for (k, raw_e) in delta {
        let ops = extract_edits(raw_e, flags, atoms, atom_heap)?;
        let mut state = match out.get(k) {
            Some(V::Atom(a, None)) if *a == atoms.exists || *a == atoms.missing => {
                MapSlot::Failed(*a)
            }
            Some(v) => MapSlot::Present(v.clone()),
            None => MapSlot::Absent,
        };
        for op in ops {
            state = match (state, op) {
                (_, EditOp::Set(v)) => MapSlot::Present(v),
                (MapSlot::Absent, EditOp::Insert(v)) => MapSlot::Present(v),
                (MapSlot::Present(_), EditOp::Insert(_)) => MapSlot::Failed(atoms.exists),
                (MapSlot::Present(_), EditOp::Delete) => MapSlot::Absent,
                (MapSlot::Absent, EditOp::Delete | EditOp::Update { .. }) => {
                    MapSlot::Failed(atoms.missing)
                }
                (MapSlot::Present(old), EditOp::Update { body, captures }) => {
                    let res = call_clo(module, body, &captures, old, interner, atom_heap)?;
                    match res {
                        V::Atom(a, None) if a == atoms.exists || a == atoms.missing => {
                            MapSlot::Failed(a)
                        }
                        other => MapSlot::Present(other),
                    }
                }
                (s, _) => s,
            };
        }
        match state {
            MapSlot::Absent => {
                out.remove(k);
            }
            MapSlot::Present(v) => {
                out.insert(k.clone(), v);
            }
            MapSlot::Failed(a) => {
                out.insert(k.clone(), V::Atom(a, None));
            }
        }
    }
    Ok(V::Map(out))
}

#[expect(
    clippy::too_many_arguments,
    reason = "test VM patch evaluator threads module, delta, flags, atoms, and callback"
)]
fn eval_array_patch(
    module: &ZirModule,
    coll: &V,
    delta: &BTreeMap<V, V>,
    flags: u32,
    atoms: PatchAtomIds,
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
    call_clo: &mut impl FnMut(
        &ZirModule,
        RegionId,
        &[V],
        V,
        &Interner,
        &mut Vec<Vec<V>>,
    ) -> Result<V, String>,
) -> Result<V, String> {
    let V::Array(base) = coll else {
        return Err(format!("array CollPatch expects Array, got {coll:?}"));
    };
    let mut parsed = Vec::with_capacity(delta.len());
    for (k, raw_e) in delta {
        let Ok(idx) = k.as_int() else {
            return Ok(V::Atom(atoms.oob, None));
        };
        let ops = extract_edits(raw_e, flags, atoms, atom_heap)?;
        if ops
            .iter()
            .any(|op| matches!(op, EditOp::Insert(_) | EditOp::Delete))
        {
            return Ok(V::Atom(atoms.oob, None));
        }
        if idx < 0 || (idx as usize) >= base.len() {
            return Ok(V::Atom(atoms.oob, None));
        }
        parsed.push((idx as usize, ops));
    }
    let mut out = base.clone();
    for (idx, ops) in parsed {
        let mut cur = out[idx].clone();
        for op in ops {
            match op {
                EditOp::Set(v) => cur = v,
                EditOp::Update { body, captures } => {
                    cur = call_clo(module, body, &captures, cur, interner, atom_heap)?;
                }
                _ => {}
            }
        }
        out[idx] = cur;
    }
    Ok(V::Array(out))
}

#[expect(
    clippy::too_many_arguments,
    reason = "test VM splice evaluator threads module, delta, flags, atoms, and callback"
)]
fn eval_array_splice(
    module: &ZirModule,
    coll: &V,
    delta: &BTreeMap<V, V>,
    flags: u32,
    atoms: PatchAtomIds,
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
    call_clo: &mut impl FnMut(
        &ZirModule,
        RegionId,
        &[V],
        V,
        &Interner,
        &mut Vec<Vec<V>>,
    ) -> Result<V, String>,
) -> Result<V, String> {
    let V::Array(base) = coll else {
        return Err(format!(
            "array splice CollPatch expects Array, got {coll:?}"
        ));
    };
    let check_oob = (flags & COLL_PATCH_FLAG_CHECK_OOB) != 0;
    let mut by_idx: BTreeMap<usize, Vec<EditOp>> = BTreeMap::new();
    for (k, raw_e) in delta {
        let Ok(idx) = k.as_int() else {
            return Ok(V::Atom(atoms.oob, None));
        };
        let ops = extract_edits(raw_e, flags, atoms, atom_heap)?;
        let in_bounds = idx >= 0
            && ((idx as usize) < base.len()
                || ((idx as usize) == base.len()
                    && ops.iter().all(|e| matches!(e, EditOp::Insert(_)))));
        if !in_bounds {
            if check_oob || idx < 0 || (idx as usize) > base.len() {
                return Ok(V::Atom(atoms.oob, None));
            }
            return Ok(V::Atom(atoms.oob, None));
        }
        by_idx.insert(idx as usize, ops);
    }
    let mut out = Vec::with_capacity(base.len() + by_idx.len());
    for pos in 0..=base.len() {
        let ops = by_idx.remove(&pos);
        let mut entry_ops = Vec::new();
        if let Some(ops) = ops {
            for op in ops {
                match op {
                    EditOp::Insert(v) => out.push(v),
                    other => entry_ops.push(other),
                }
            }
        }
        if pos < base.len() {
            let mut alive = true;
            let mut cur = base[pos].clone();
            for op in entry_ops {
                match op {
                    EditOp::Set(v) => {
                        cur = v;
                        alive = true;
                    }
                    EditOp::Delete => alive = false,
                    EditOp::Update { body, captures } if alive => {
                        cur = call_clo(module, body, &captures, cur, interner, atom_heap)?;
                    }
                    _ => {}
                }
            }
            if alive {
                out.push(cur);
            }
        }
    }
    Ok(V::Array(out))
}
