//! C-ABI runtime shims for `PrimOp::Discard` (`filter` / `where` / `discard` /
//! `discardTopDown`) over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{
    closure_arity, conv_err_word, extract_sorted_kv_res, invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, user_atom_id_of};

/// Flag bit selecting recursive top-down prefix-closed map filtering (`discardTopDown`).
pub(crate) const DISCARD_FLAG_TOP_DOWN: u8 = 1;
/// Flag bit selecting explicit dropping of emptied nested map levels (`EmptyLevelPolicy::DropExplicit`).
pub(crate) const DISCARD_FLAG_DROP_EMPTY: u8 = 2;

struct DiscardFrame {
    entries: Vec<(Word, Word)>,
    idx: usize,
    prefix: Vec<Word>,
    kept: Vec<(Word, Word)>,
    parent_key: Option<Word>,
}

/// Evaluates shallow `PrimOp::Discard` (`filter` / `where`) on `PSet`, `PMap`,
/// `PamSeq`, `Array`, `PVec`, and finite `Range`, retaining predicate failure
/// atoms per key/slot rather than aborting the whole collection.
#[cfg(test)]
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for shallow Discard / filter"
)]
pub(crate) unsafe extern "C" fn zed_jit_seq_filter_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    ft: u64,
    fp: u64,
) -> Word {
    // SAFETY: Forwarding C-ABI arguments with shallow PreserveEmpty flags (`0`).
    unsafe { zed_jit_discard_owned(ctx, atoms, ct, cp, ft, fp, 0) }
}

/// Evaluates `PrimOp::Discard` with mode/policy `flags` (`DISCARD_FLAG_TOP_DOWN`,
/// `DISCARD_FLAG_DROP_EMPTY`), retaining per-key predicate failure atoms (`[T | F_p]` /
/// `Map(K, V | F_p)`) and filtering nested maps iteratively when `top_down` is set.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for shallow and top-down PrimOp::Discard"
)]
pub(crate) unsafe extern "C" fn zed_jit_discard_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    ft: u64,
    fp: u64,
    flags: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`/`pred`.
    unsafe {
        let (coll, pred) = (Word::from_raw_parts(ct, cp), Word::from_raw_parts(ft, fp));
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[coll, pred]) {
            return merged;
        }
        let Ok(hdr) = c.heap.header(coll) else {
            return Word::atom(at.type_mismatch);
        };
        let Some(ar) = closure_arity(c, pred) else {
            return Word::atom(at.type_mismatch);
        };
        let two_arg = ar == 2;
        let top_down = (flags & DISCARD_FLAG_TOP_DOWN) != 0;
        let drop_empty = (flags & DISCARD_FLAG_DROP_EMPTY) != 0;
        if hdr.tag == ObjTag::PSet && !top_down {
            return discard_pset(c, at, coll, pred, two_arg);
        }
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        discard_map_iterative(c, at, entries, pred, two_arg, top_down, drop_empty)
    }
}

enum DiscardFrameStep {
    Next(DiscardFrame),
    Done(Word),
}

#[expect(
    unsafe_code,
    reason = "filtering PSet elements while retaining per-key predicate failure atoms and #boundary"
)]
unsafe fn discard_pset(
    c: &mut RtContext,
    at: &AtomTable,
    coll: Word,
    pred: Word,
    two_arg: bool,
) -> Word {
    // SAFETY: Caller verified `coll` is a live `ObjTag::PSet` and `pred` is a live closure.
    unsafe {
        let items = match c.heap.pset_to_vec(coll) {
            Ok(xs) => xs,
            Err(err) => return or_rt_err(at, Err(err)),
        };
        let mut pairs: Vec<(Word, Word)> = Vec::with_capacity(items.len());
        let mut owned_temps: Vec<Word> = Vec::new();
        let mut had_atom = false;
        for x in items {
            let r = if two_arg {
                invoke_closure_borrowed(c, at, pred, &[x, x])
            } else {
                invoke_closure_borrowed(c, at, pred, &[x])
            };
            if let Some(keep) = r.as_bool() {
                if keep {
                    pairs.push((x, x));
                }
            } else if let Some(aid) = user_atom_id_of(c, r) {
                if aid == at.boundary {
                    let _ = c.heap.dec_rc(r);
                    pairs.push((x, x));
                } else {
                    had_atom = true;
                    owned_temps.push(r);
                    pairs.push((x, r));
                }
            } else {
                let _ = c.heap.dec_rc(r);
                release_items(c, &owned_temps);
                return Word::atom(at.type_mismatch);
            }
        }
        let out = if had_atom {
            or_rt_err(at, c.heap.alloc_pmap(&pairs))
        } else {
            let kept: Vec<Word> = pairs.into_iter().map(|(x, _)| x).collect();
            or_rt_err(at, c.heap.alloc_pset(&kept))
        };
        release_items(c, &owned_temps);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "completing one nested or root DiscardFrame on RtHeap"
)]
unsafe fn finish_discard_frame(
    c: &mut RtContext,
    at: &AtomTable,
    cur: DiscardFrame,
    stack: &mut Vec<DiscardFrame>,
    owned_temps: &mut Vec<Word>,
    drop_empty: bool,
) -> DiscardFrameStep {
    // SAFETY: Caller guarantees all Words in `cur` and `owned_temps` are live in `c.heap`.
    unsafe {
        let (Some(pk), Some(mut parent)) = (cur.parent_key, stack.pop()) else {
            let out = or_rt_err(at, c.heap.alloc_pmap(&cur.kept));
            release_items(c, owned_temps);
            return DiscardFrameStep::Done(out);
        };
        if !(drop_empty && cur.kept.is_empty()) {
            let child = match c.heap.alloc_pmap(&cur.kept) {
                Ok(w) => w,
                Err(err) => {
                    release_items(c, owned_temps);
                    return DiscardFrameStep::Done(or_rt_err(at, Err(err)));
                }
            };
            owned_temps.push(child);
            parent.kept.push((pk, child));
        }
        DiscardFrameStep::Next(parent)
    }
}

#[expect(
    unsafe_code,
    reason = "descending into nested PMap, PSet, or finite Range child families for discardTopDown"
)]
unsafe fn try_descend_child_family(
    c: &RtContext,
    at: &AtomTable,
    val: Word,
) -> Result<Option<Vec<(Word, Word)>>, Word> {
    // SAFETY: Caller guarantees `val` is a live Word in `c.heap`.
    unsafe {
        let Ok(hdr) = c.heap.header(val) else {
            return Ok(None);
        };
        if !matches!(
            hdr.tag,
            ObjTag::PMap | ObjTag::FlatMap | ObjTag::PSet | ObjTag::Range
        ) {
            return Ok(None);
        }
        extract_sorted_kv_res(c, val)
            .map(Some)
            .map_err(|err| conv_err_word(at, err))
    }
}

enum DiscardDecisionStep {
    Continue,
    Descend(DiscardFrame),
    Abort(Word),
}

#[expect(
    unsafe_code,
    reason = "handling one Discard predicate result with #boundary, failure retention, and top-down descent"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "internal helper threads heap context, atom table, entry, frame state, and temp list"
)]
unsafe fn apply_discard_decision(
    c: &mut RtContext,
    at: &AtomTable,
    pred_res: Word,
    k: Word,
    v: Word,
    top_down: bool,
    cur: &mut DiscardFrame,
    owned_temps: &mut Vec<Word>,
) -> DiscardDecisionStep {
    // SAFETY: Caller guarantees `pred_res`, `k`, `v`, and `cur` words are live in `c.heap`.
    unsafe {
        if let Some(keep) = pred_res.as_bool() {
            if !keep {
                return DiscardDecisionStep::Continue;
            }
            if top_down {
                match try_descend_child_family(c, at, v) {
                    Ok(Some(child_entries)) => {
                        let mut child_prefix = Vec::with_capacity(cur.prefix.len() + 1);
                        child_prefix.extend_from_slice(&cur.prefix);
                        child_prefix.push(k);
                        return DiscardDecisionStep::Descend(DiscardFrame {
                            entries: child_entries,
                            idx: 0,
                            prefix: child_prefix,
                            kept: Vec::new(),
                            parent_key: Some(k),
                        });
                    }
                    Ok(None) => {}
                    Err(err_word) => return DiscardDecisionStep::Abort(err_word),
                }
            }
            cur.kept.push((k, v));
            return DiscardDecisionStep::Continue;
        }
        if let Some(aid) = user_atom_id_of(c, pred_res) {
            if aid == at.boundary {
                let _ = c.heap.dec_rc(pred_res);
                cur.kept.push((k, k));
            } else {
                owned_temps.push(pred_res);
                cur.kept.push((k, pred_res));
            }
            return DiscardDecisionStep::Continue;
        }
        let _ = c.heap.dec_rc(pred_res);
        DiscardDecisionStep::Abort(Word::atom(at.type_mismatch))
    }
}

#[expect(
    unsafe_code,
    reason = "iterative shallow and top-down map discard with #boundary and per-key failure retention"
)]
unsafe fn discard_map_iterative(
    c: &mut RtContext,
    at: &AtomTable,
    root_entries: Vec<(Word, Word)>,
    pred: Word,
    two_arg: bool,
    top_down: bool,
    drop_empty: bool,
) -> Word {
    // SAFETY: Caller verified `root_entries` words and `pred` are live in `c.heap`.
    unsafe {
        let mut owned_temps: Vec<Word> = Vec::new();
        let mut stack: Vec<DiscardFrame> = Vec::new();
        let mut cur = DiscardFrame {
            entries: root_entries,
            idx: 0,
            prefix: Vec::new(),
            kept: Vec::new(),
            parent_key: None,
        };
        loop {
            if cur.idx >= cur.entries.len() {
                match finish_discard_frame(c, at, cur, &mut stack, &mut owned_temps, drop_empty) {
                    DiscardFrameStep::Next(parent) => {
                        cur = parent;
                        continue;
                    }
                    DiscardFrameStep::Done(out) => return out,
                }
            }
            let (k, v) = cur.entries[cur.idx];
            cur.idx += 1;
            let pred_res = match eval_discard_pred(
                c,
                at,
                pred,
                two_arg,
                &cur.prefix,
                k,
                v,
                &mut owned_temps,
            ) {
                Ok(w) => w,
                Err(err_word) => {
                    release_items(c, &owned_temps);
                    return err_word;
                }
            };
            match apply_discard_decision(
                c,
                at,
                pred_res,
                k,
                v,
                top_down,
                &mut cur,
                &mut owned_temps,
            ) {
                DiscardDecisionStep::Continue => {}
                DiscardDecisionStep::Descend(child) => {
                    stack.push(cur);
                    cur = child;
                }
                DiscardDecisionStep::Abort(err_word) => {
                    release_items(c, &owned_temps);
                    return err_word;
                }
            }
        }
    }
}

#[expect(
    unsafe_code,
    reason = "invoking Discard predicate with key or nested keypath tuple"
)]
#[expect(
    clippy::too_many_arguments,
    reason = "internal helper threads context, atom table, closure, arity, keypath prefix, entry, and temp list"
)]
unsafe fn eval_discard_pred(
    c: &mut RtContext,
    at: &AtomTable,
    pred: Word,
    two_arg: bool,
    prefix: &[Word],
    k: Word,
    v: Word,
    owned_temps: &mut Vec<Word>,
) -> Result<Word, Word> {
    // SAFETY: Caller verified `pred`, `prefix`, `k`, and `v` are live in `c.heap`.
    unsafe {
        if !two_arg {
            return Ok(invoke_closure_borrowed(c, at, pred, &[v]));
        }
        let key_arg = if prefix.is_empty() {
            k
        } else {
            let mut kp = Vec::with_capacity(prefix.len() + 1);
            kp.extend_from_slice(prefix);
            kp.push(k);
            let tup = c.heap.alloc_tuple(&kp).map_err(|e| or_rt_err(at, Err(e)))?;
            owned_temps.push(tup);
            tup
        };
        Ok(invoke_closure_borrowed(c, at, pred, &[key_arg, v]))
    }
}
