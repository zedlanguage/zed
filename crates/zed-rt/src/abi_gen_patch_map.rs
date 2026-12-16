//! Safe-delegating C-ABI (`extern "C"`) entrypoint for `O(|Delta| log(n/|Delta| + 1))`
//! persistent keyed `PMap` `patch` (`design/03-04 §4.5`, `R4-01b/patch-splice`).

use crate::abi::{ctx_mut, error_atom};
use crate::abi_gen_patch::{
    AbiPatchAtoms, DecodedEdit, FLAG_CHECK_OOB, NoopUpdate, extract_edit_list,
    invoke_update_closure, patch_err_atom, propagate_atom, release_pool, retain_owned_pvec,
    retain_owned_word, wrap_owned,
};
use crate::heap::{ObjTag, RtError};
use crate::owned::OwnedWord;
use crate::patch::{
    EditRank, HeapEditOp, HeapIndexEdit, HeapKeyedEdit, SpliceOutcome, patch_pmap_owned,
    splice_pvec_owned,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

#[derive(Clone, Copy)]
enum SpliceStagedOp {
    Insert(usize),
    Set(usize),
    Delete,
}

#[derive(Clone, Copy)]
enum MapStagedOp {
    Set(usize),
    Insert(usize),
    Delete,
}

enum MapFoldSlot {
    Absent,
    Present(OwnedWord),
    Failed(u32),
}

/// Applies `O(|Delta| log(n/|Delta| + 1))` persistent keyed `m.patch(delta)`
/// backed by [`patch_pmap_owned`]. Borrows `map` and `delta`; returns owned `Word`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `map` and `delta` must be live
/// words in `ctx.heap`; `atoms_ptr` must be null or point to 7 `u32` atom IDs.
#[expect(unsafe_code, reason = "C-ABI O(|Delta| log n) PMap patch entrypoint")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pmap_patch(
    ctx: *mut RtContext,
    map: Word,
    delta: Word,
    flags: u32,
    atoms_ptr: *const u32,
) -> Word {
    // SAFETY: Caller supplies valid exclusive `ctx` and live `map`/`delta`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let atoms = AbiPatchAtoms::from_ptr(atoms_ptr);
    if let Some(atom) = propagate_atom(&mut c.heap, map, delta) {
        return atom;
    }
    if !matches!(
        c.heap.header_inner(map).map(|h| h.tag),
        Ok(ObjTag::PMap | ObjTag::FlatMap)
    ) {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    }
    let Ok(base) = retain_owned_word(&mut c.heap, map) else {
        return Word::atom(builtin_atom::ALLOC_FAILED);
    };
    let out = run_pmap_patch_inner(c, &base, delta, flags, atoms);
    let _ = c.heap.release(base);
    out
}

fn run_pmap_patch_inner(
    c: &mut RtContext,
    base: &OwnedWord,
    delta: Word,
    flags: u32,
    atoms: AbiPatchAtoms,
) -> Word {
    let Ok(entries) = c.heap.pmap_entries_inner(delta) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if entries.is_empty() {
        return match c.heap.retain_owned(base) {
            Ok(owned) => owned.into_raw_word(),
            Err(e) => error_atom(&e),
        };
    }
    let mut owned_pool: Vec<OwnedWord> = Vec::new();
    let mut staged: Vec<(usize, i64, MapStagedOp)> = Vec::new();
    for (k, raw_e) in entries {
        let Ok(ops) = extract_edit_list(&c.heap, raw_e, flags, atoms) else {
            release_pool(&mut c.heap, owned_pool);
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Err(ref err) = stage_map_group(
            c,
            base.as_raw_word(),
            k,
            &ops,
            atoms,
            &mut owned_pool,
            &mut staged,
        ) {
            release_pool(&mut c.heap, owned_pool);
            return error_atom(err);
        }
    }
    let edits: Vec<HeapKeyedEdit<'_, NoopUpdate>> = staged
        .iter()
        .map(|&(key_slot, rank, op)| HeapKeyedEdit {
            key: &owned_pool[key_slot],
            rank: EditRank(rank),
            op: match op {
                MapStagedOp::Set(vslot) => HeapEditOp::Set(&owned_pool[vslot]),
                MapStagedOp::Insert(vslot) => HeapEditOp::Insert(&owned_pool[vslot]),
                MapStagedOp::Delete => HeapEditOp::Delete,
            },
        })
        .collect();
    let res = patch_pmap_owned(&mut c.heap, base, &edits, atoms.patch_atoms());
    release_pool(&mut c.heap, owned_pool);
    match res {
        Ok(w) => w.into_raw_word(),
        Err(ref err) => patch_err_atom(err, atoms.oob),
    }
}

fn stage_map_group(
    c: &mut RtContext,
    map_w: Word,
    key: Word,
    ops: &[DecodedEdit],
    atoms: AbiPatchAtoms,
    pool: &mut Vec<OwnedWord>,
    staged: &mut Vec<(usize, i64, MapStagedOp)>,
) -> Result<(), RtError> {
    let key_slot = pool.len();
    pool.push(retain_owned_word(&mut c.heap, key)?);
    if !ops.iter().any(|e| matches!(e, DecodedEdit::Update(_))) {
        return stage_map_group_no_update(&mut c.heap, key_slot, ops, pool, staged);
    }
    fold_map_group_with_updates(c, map_w, key, key_slot, ops, atoms, pool, staged)
}

fn stage_map_group_no_update(
    heap: &mut crate::heap::RtHeap,
    key_slot: usize,
    ops: &[DecodedEdit],
    pool: &mut Vec<OwnedWord>,
    staged: &mut Vec<(usize, i64, MapStagedOp)>,
) -> Result<(), RtError> {
    let mut rank = 0i64;
    for &op in ops {
        match op {
            DecodedEdit::Set(v) => {
                let vslot = pool.len();
                pool.push(retain_owned_word(heap, v)?);
                staged.push((key_slot, rank, MapStagedOp::Set(vslot)));
                rank += 1;
            }
            DecodedEdit::Insert(v) => {
                let vslot = pool.len();
                pool.push(retain_owned_word(heap, v)?);
                staged.push((key_slot, rank, MapStagedOp::Insert(vslot)));
                rank += 1;
            }
            DecodedEdit::Delete => {
                staged.push((key_slot, rank, MapStagedOp::Delete));
                rank += 1;
            }
            DecodedEdit::Update(_) | DecodedEdit::Ignore => {}
        }
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "ranked map update fold threads context, map, key, ops, atoms, and staging pools"
)]
fn fold_map_group_with_updates(
    c: &mut RtContext,
    map_w: Word,
    key: Word,
    key_slot: usize,
    ops: &[DecodedEdit],
    atoms: AbiPatchAtoms,
    pool: &mut Vec<OwnedWord>,
    staged: &mut Vec<(usize, i64, MapStagedOp)>,
) -> Result<(), RtError> {
    let existed = c.heap.pmap_get_inner(map_w, key)?;
    let mut state = match existed {
        Some(w) if w.as_atom() == Some(atoms.exists) || w.as_atom() == Some(atoms.missing) => {
            MapFoldSlot::Failed(w.as_atom().unwrap_or(atoms.missing))
        }
        Some(w) => MapFoldSlot::Present(retain_owned_word(&mut c.heap, w)?),
        None => MapFoldSlot::Absent,
    };
    for &op in ops {
        state = step_map_fold_slot(c, state, op, atoms)?;
    }
    match state {
        MapFoldSlot::Absent if existed.is_some() => {
            staged.push((key_slot, 0, MapStagedOp::Delete));
        }
        MapFoldSlot::Absent => {}
        MapFoldSlot::Present(ow) => {
            staged.push((key_slot, 0, MapStagedOp::Set(pool.len())));
            pool.push(ow);
        }
        MapFoldSlot::Failed(id) => {
            staged.push((key_slot, 0, MapStagedOp::Set(pool.len())));
            pool.push(OwnedWord::atom(id));
        }
    }
    Ok(())
}

fn step_map_fold_slot(
    c: &mut RtContext,
    state: MapFoldSlot,
    op: DecodedEdit,
    atoms: AbiPatchAtoms,
) -> Result<MapFoldSlot, RtError> {
    Ok(match (state, op) {
        (MapFoldSlot::Present(old), DecodedEdit::Set(v)) => {
            let next = retain_owned_word(&mut c.heap, v)?;
            let _ = c.heap.release(old);
            MapFoldSlot::Present(next)
        }
        (_, DecodedEdit::Set(v)) => MapFoldSlot::Present(retain_owned_word(&mut c.heap, v)?),
        (MapFoldSlot::Absent, DecodedEdit::Insert(v)) => {
            MapFoldSlot::Present(retain_owned_word(&mut c.heap, v)?)
        }
        (MapFoldSlot::Present(old), DecodedEdit::Insert(_)) => {
            let _ = c.heap.release(old);
            MapFoldSlot::Failed(atoms.exists)
        }
        (MapFoldSlot::Present(old), DecodedEdit::Delete) => {
            let _ = c.heap.release(old);
            MapFoldSlot::Absent
        }
        (MapFoldSlot::Absent, DecodedEdit::Delete | DecodedEdit::Update(_)) => {
            MapFoldSlot::Failed(atoms.missing)
        }
        (MapFoldSlot::Present(old), DecodedEdit::Update(clo)) => {
            let res = invoke_update_closure(c, clo, old.as_raw_word());
            let _ = c.heap.release(old);
            if res.as_atom() == Some(atoms.exists) || res.as_atom() == Some(atoms.missing) {
                MapFoldSlot::Failed(res.as_atom().unwrap_or(atoms.missing))
            } else {
                MapFoldSlot::Present(wrap_owned(&c.heap, res))
            }
        }
        (s, _) => s,
    })
}

/// Applies `O(k + q log(n / q + 1))` persistent atomic-wave `xs.splice(delta)`
/// backed by [`splice_pvec_owned`]'s `WB(3, 2)` chunk tree.
/// Borrows `arr` and `delta`; returns an owned `Word` or `#outOfBounds`.
///
/// # Safety
/// `ctx` must be null or exclusively borrowed; `arr` and `delta` must be live
/// words in `ctx.heap`; `atoms_ptr` must be null or point to 7 `u32` atom IDs.
#[expect(
    unsafe_code,
    reason = "C-ABI O(|Delta| log n) PVec atomic-wave splice entrypoint"
)]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn zed_rt_pvec_splice(
    ctx: *mut RtContext,
    arr: Word,
    delta: Word,
    flags: u32,
    atoms_ptr: *const u32,
) -> Word {
    // SAFETY: Caller supplies valid exclusive `ctx` and live `arr`/`delta`.
    let Some(c) = (unsafe { ctx_mut(ctx) }) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let atoms = AbiPatchAtoms::from_ptr(atoms_ptr);
    if let Some(atom) = propagate_atom(&mut c.heap, arr, delta) {
        return atom;
    }
    let Ok(base) = retain_owned_pvec(&mut c.heap, arr) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let out = run_pvec_splice_inner(c, &base, delta, flags, atoms);
    let _ = c.heap.release(base);
    out
}

fn run_pvec_splice_inner(
    c: &mut RtContext,
    base: &OwnedWord,
    delta: Word,
    flags: u32,
    atoms: AbiPatchAtoms,
) -> Word {
    let Ok(len) = c.heap.pvec_len_inner(base.as_raw_word()) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(entries) = c.heap.pmap_entries_inner(delta) else {
        return Word::atom(builtin_atom::TYPE_MISMATCH);
    };
    if entries.is_empty() {
        return match c.heap.retain_owned(base) {
            Ok(owned) => owned.into_raw_word(),
            Err(e) => error_atom(&e),
        };
    }
    let check_oob = (flags & FLAG_CHECK_OOB) != 0;
    let mut parsed: Vec<(i64, Vec<DecodedEdit>)> = Vec::with_capacity(entries.len());
    for (k, raw_e) in entries {
        let Some(idx) = k.as_int() else {
            return Word::atom(atoms.oob);
        };
        let Ok(ops) = extract_edit_list(&c.heap, raw_e, flags, atoms) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if check_oob && !splice_ops_in_bounds(idx, len, &ops) {
            return Word::atom(atoms.oob);
        }
        parsed.push((idx, ops));
    }
    let mut owned_vals: Vec<OwnedWord> = Vec::new();
    let mut staged: Vec<(i64, i64, SpliceStagedOp)> = Vec::new();
    for (idx, ops) in parsed {
        if let Err(ref err) = stage_splice_group(
            c,
            base.as_raw_word(),
            len,
            idx,
            &ops,
            &mut owned_vals,
            &mut staged,
        ) {
            release_pool(&mut c.heap, owned_vals);
            return error_atom(err);
        }
    }
    let edits: Vec<HeapIndexEdit<'_, NoopUpdate>> = staged
        .iter()
        .map(|&(index, rank, op)| HeapIndexEdit {
            index,
            rank: EditRank(rank),
            op: match op {
                SpliceStagedOp::Insert(slot) => HeapEditOp::Insert(&owned_vals[slot]),
                SpliceStagedOp::Set(slot) => HeapEditOp::Set(&owned_vals[slot]),
                SpliceStagedOp::Delete => HeapEditOp::Delete,
            },
        })
        .collect();
    let res = splice_pvec_owned(&mut c.heap, base, &edits, atoms.patch_atoms());
    release_pool(&mut c.heap, owned_vals);
    match res {
        Ok(SpliceOutcome::Applied(w)) => w.into_raw_word(),
        Ok(SpliceOutcome::OutOfBounds(a) | SpliceOutcome::MissingOrigin(a)) => Word::atom(a),
        Err(ref err) => patch_err_atom(err, atoms.oob),
    }
}

fn splice_ops_in_bounds(idx: i64, len: u64, ops: &[DecodedEdit]) -> bool {
    if idx < 0 {
        return false;
    }
    let pos = idx as u64;
    pos < len || (pos == len && ops.iter().all(|e| matches!(e, DecodedEdit::Insert(_))))
}

fn stage_splice_group(
    c: &mut RtContext,
    pvec_w: Word,
    len: u64,
    idx: i64,
    ops: &[DecodedEdit],
    owned_vals: &mut Vec<OwnedWord>,
    staged: &mut Vec<(i64, i64, SpliceStagedOp)>,
) -> Result<(), RtError> {
    let mut rank = 0i64;
    let mut has_entry_edit = false;
    for &op in ops {
        match op {
            DecodedEdit::Insert(v) => {
                let slot = owned_vals.len();
                owned_vals.push(retain_owned_word(&mut c.heap, v)?);
                staged.push((idx, rank, SpliceStagedOp::Insert(slot)));
                rank += 1;
            }
            DecodedEdit::Set(_) | DecodedEdit::Delete | DecodedEdit::Update(_) => {
                has_entry_edit = true;
            }
            DecodedEdit::Ignore => {}
        }
    }
    if !has_entry_edit || idx < 0 || (idx as u64) >= len {
        return Ok(());
    }
    let orig = c.heap.pvec_get_inner(pvec_w, idx as u64)?;
    let mut alive = true;
    let mut cur = retain_owned_word(&mut c.heap, orig)?;
    for &op in ops {
        match op {
            DecodedEdit::Set(v) => {
                let next = retain_owned_word(&mut c.heap, v)?;
                let _ = c.heap.release(cur);
                cur = next;
                alive = true;
            }
            DecodedEdit::Delete => alive = false,
            DecodedEdit::Update(clo) if alive => {
                let next_w = invoke_update_closure(c, clo, cur.as_raw_word());
                let _ = c.heap.release(cur);
                cur = wrap_owned(&c.heap, next_w);
            }
            _ => {}
        }
    }
    if alive {
        staged.push((idx, rank, SpliceStagedOp::Set(owned_vals.len())));
        owned_vals.push(cur);
    } else {
        let _ = c.heap.release(cur);
        staged.push((idx, rank, SpliceStagedOp::Delete));
    }
    Ok(())
}
