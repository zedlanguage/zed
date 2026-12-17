//! Multi-level C-ABI runtime shim for `R3-02a` calculus-register `as`/`into`
//! `PrimOp::Reindex` over [`zed_rt::RtContext`].
//!
//! Compiles with zero compiler/kernel dependencies into both Cranelift JIT and
//! the standalone `< 1 MB` `libzed_aot_rt.a` archive.

#![expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT multi-level Reindex shim over live RtContext and Word slices"
)]

use std::cmp::Ordering;

use zed_rt::{RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{
    ConvErr, closure_arity, cmp_words_canon, conv_err_word, extract_sorted_kv_res,
    invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

type ClosureTrampoline = unsafe extern "C" fn(*mut RtContext, u64, u64, *const Word, usize) -> Word;

struct FlatEntry {
    path: Vec<Word>,
    leaf: Option<Word>,
}

struct BuildFrame {
    depth: usize,
    end: usize,
    cursor: usize,
    pairs: Vec<(Word, Word)>,
    owned_children: Vec<Word>,
    pending_key: Option<Word>,
}

enum OutEntryRes {
    Skip,
    Push(Vec<Word>, Option<Word>),
    Abort(Word),
}

/// Evaluates multi-level `PrimOp::Reindex` with `(in_depth, out_depth)` levels,
/// preserving empty inner maps via short-tuple prefixes and returning a
/// canonical nested `PMap` or `#collision`.
pub(crate) unsafe extern "C" fn zed_jit_reindex_nested_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
    in_depth: u32,
    out_depth: u32,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `(ptr, len)` words.
    unsafe {
        let (Some(c), at, Some(args)) = (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if args.len() < 2 || args.len() > 3 || in_depth == 0 || out_depth == 0 {
            return Word::atom(at.arity_mismatch);
        }
        if let Some(merged) = propagate_borrowed_atoms(c, at, args) {
            return merged;
        }
        let (source, key_fn, val_fn) = (args[0], args[1], args.get(2).copied());
        let Some(kf_ar) = closure_arity(c, key_fn) else {
            return Word::atom(at.type_mismatch);
        };
        let vf_pair = match val_fn {
            Some(vf) => match closure_arity(c, vf) {
                Some(ar) => Some((vf, ar)),
                None => return Word::atom(at.type_mismatch),
            },
            None => None,
        };
        let flat = match flatten_nested_words(c, source, in_depth as usize) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let mut owned_temps: Vec<Word> = Vec::with_capacity(flat.len() * 3);
        let mut out_entries: Vec<(Vec<Word>, Option<Word>)> = Vec::with_capacity(flat.len());
        for entry in &flat {
            match eval_flat_entry(
                c,
                at,
                entry,
                (key_fn, kf_ar),
                vf_pair,
                (in_depth as usize, out_depth as usize),
                &mut owned_temps,
            ) {
                OutEntryRes::Skip => {}
                OutEntryRes::Push(path, leaf) => out_entries.push((path, leaf)),
                OutEntryRes::Abort(word) => {
                    release_items(c, &owned_temps);
                    return word;
                }
            }
        }
        let out = finalize_nested_pmap(c, at, out_entries);
        release_items(c, &owned_temps);
        out
    }
}

unsafe fn invoke_closure_many(c: &mut RtContext, at: &AtomTable, clo: Word, args: &[Word]) -> Word {
    // SAFETY: Caller passes live `c`, `clo`, and borrowed `args` in `c.heap`.
    unsafe {
        if args.len() <= 4 {
            return invoke_closure_borrowed(c, at, clo, args);
        }
        let Ok((raw_fn_ptr, _, _)) = c.heap.closure_info(clo) else {
            return Word::atom(at.type_mismatch);
        };
        if raw_fn_ptr == 0 {
            return Word::atom(at.type_mismatch);
        }
        let fn_ptr = if (raw_fn_ptr & 1) != 0 {
            let desc_ptr = (raw_fn_ptr & !1usize) as *const [usize; 2];
            if desc_ptr.is_null() || !desc_ptr.is_aligned() {
                return Word::atom(at.type_mismatch);
            }
            (*desc_ptr)[1]
        } else {
            raw_fn_ptr
        };
        if fn_ptr == 0 {
            return Word::atom(at.type_mismatch);
        }
        let mut owned = Vec::with_capacity(args.len());
        for &w in args {
            let _ = c.heap.inc_rc(w);
            owned.push(w);
        }
        let f: ClosureTrampoline = std::mem::transmute::<usize, ClosureTrampoline>(fn_ptr);
        f(
            c as *mut RtContext,
            clo.tag(),
            clo.payload_bits(),
            owned.as_ptr(),
            owned.len(),
        )
    }
}

unsafe fn flatten_nested_words(
    c: &RtContext,
    source: Word,
    in_depth: usize,
) -> Result<Vec<FlatEntry>, ConvErr> {
    // SAFETY: Caller guarantees `source` is live in `c.heap`.
    unsafe {
        let mut out = Vec::new();
        let mut stack: Vec<(Vec<Word>, Word)> = vec![(Vec::new(), source)];
        while let Some((prefix, cur)) = stack.pop() {
            let entries = extract_sorted_kv_res(c, cur)?;
            if entries.is_empty() {
                if !prefix.is_empty() {
                    out.push(FlatEntry {
                        path: prefix,
                        leaf: None,
                    });
                }
                continue;
            }
            let next_depth = prefix.len() + 1;
            if next_depth == in_depth {
                for (k, v) in entries {
                    let mut path = Vec::with_capacity(in_depth);
                    path.extend_from_slice(&prefix);
                    path.push(k);
                    out.push(FlatEntry {
                        path,
                        leaf: Some(v),
                    });
                }
            } else {
                for (k, v) in entries.into_iter().rev() {
                    let mut path = Vec::with_capacity(next_depth);
                    path.extend_from_slice(&prefix);
                    path.push(k);
                    stack.push((path, v));
                }
            }
        }
        Ok(out)
    }
}

unsafe fn eval_flat_entry(
    c: &mut RtContext,
    at: &AtomTable,
    entry: &FlatEntry,
    key_fn: (Word, u16),
    val_fn: Option<(Word, u16)>,
    depths: (usize, usize),
    owned_temps: &mut Vec<Word>,
) -> OutEntryRes {
    // SAFETY: Caller guarantees all Words in `entry` and closures are live in `c.heap`.
    unsafe {
        let (in_depth, out_depth) = depths;
        let kp_word = if in_depth == 1 {
            entry.path.first().copied().unwrap_or(Word::unit())
        } else {
            match c.heap.alloc_tuple(&entry.path) {
                Ok(t) => {
                    owned_temps.push(t);
                    t
                }
                Err(err) => return OutEntryRes::Abort(or_rt_err(at, Err(err))),
            }
        };
        let mut flat_args = Vec::with_capacity(entry.path.len() + 1);
        flat_args.extend_from_slice(&entry.path);
        flat_args.push(entry.leaf.unwrap_or(Word::unit()));
        let nk = match dispatch_entry_fn(c, at, key_fn, entry, in_depth, kp_word, &flat_args, true)
        {
            Ok(Some(w)) => {
                owned_temps.push(w);
                w
            }
            Ok(None) => return OutEntryRes::Skip,
            Err(err_w) => return OutEntryRes::Abort(err_w),
        };
        let out_path = match decode_out_path(c, at, nk, out_depth, entry.leaf.is_some()) {
            Ok(Some(p)) => p,
            Ok(None) => return OutEntryRes::Skip,
            Err(err_w) => return OutEntryRes::Abort(err_w),
        };
        if entry.leaf.is_none() || out_path.len() < out_depth {
            return OutEntryRes::Push(out_path, None);
        }
        let leaf_v = entry.leaf.unwrap_or(Word::unit());
        let out_leaf = match val_fn {
            Some(vf) => {
                match dispatch_entry_fn(c, at, vf, entry, in_depth, kp_word, &flat_args, false) {
                    Ok(Some(w)) => {
                        owned_temps.push(w);
                        w
                    }
                    Ok(None) => leaf_v,
                    Err(err_w) => return OutEntryRes::Abort(err_w),
                }
            }
            None => leaf_v,
        };
        OutEntryRes::Push(out_path, Some(out_leaf))
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "shared key/value closure dispatcher threads context, atoms, closure, entry, depth, packed key, flat args, and role flag"
)]
unsafe fn dispatch_entry_fn(
    c: &mut RtContext,
    at: &AtomTable,
    func: (Word, u16),
    entry: &FlatEntry,
    in_depth: usize,
    kp_word: Word,
    flat_args: &[Word],
    is_key_fn: bool,
) -> Result<Option<Word>, Word> {
    // SAFETY: Caller guarantees all words are live in `c.heap`.
    unsafe {
        let (clo, ar) = func;
        let v_w = entry.leaf.unwrap_or(Word::unit());
        if ar == 2 {
            Ok(Some(invoke_closure_borrowed(c, at, clo, &[kp_word, v_w])))
        } else if in_depth == 1 && ar == 1 {
            let arg = if is_key_fn { kp_word } else { v_w };
            Ok(Some(invoke_closure_borrowed(c, at, clo, &[arg])))
        } else if usize::from(ar) == in_depth + 1 {
            if entry.leaf.is_none() {
                return Ok(None);
            }
            Ok(Some(invoke_closure_many(c, at, clo, flat_args)))
        } else {
            Err(Word::atom(at.arity_mismatch))
        }
    }
}

unsafe fn decode_out_path(
    c: &mut RtContext,
    at: &AtomTable,
    nk: Word,
    out_depth: usize,
    has_leaf: bool,
) -> Result<Option<Vec<Word>>, Word> {
    // SAFETY: Caller guarantees `nk` is live in `c.heap`.
    unsafe {
        if out_depth == 1 {
            return Ok(if !has_leaf && nk.is_unit() {
                None
            } else {
                Some(vec![nk])
            });
        }
        if nk.is_unit() {
            return Ok(None);
        }
        if user_atom_id_of(c, nk).is_some() {
            let _ = c.heap.inc_rc(nk);
            return Err(nk);
        }
        let Ok(items) = c.heap.tuple_items(nk) else {
            return Err(Word::atom(at.type_mismatch));
        };
        if items.is_empty() {
            return Ok(None);
        }
        if items.len() > out_depth {
            return Err(Word::atom(at.type_mismatch));
        }
        Ok(Some(items.to_vec()))
    }
}

unsafe fn cmp_path_canon(c: &RtContext, a: &[Word], b: &[Word]) -> Ordering {
    // SAFETY: Caller guarantees all Words in `a` and `b` are live in `c.heap`.
    unsafe {
        for (&wa, &wb) in a.iter().zip(b.iter()) {
            let ord = cmp_words_canon(c, wa, wb);
            if ord != Ordering::Equal {
                return ord;
            }
        }
        a.len().cmp(&b.len())
    }
}

unsafe fn is_prefix_path(c: &RtContext, prefix: &[Word], full: &[Word]) -> bool {
    // SAFETY: Caller guarantees all Words are live in `c.heap`.
    unsafe {
        prefix.len() < full.len()
            && prefix
                .iter()
                .zip(full.iter())
                .all(|(&a, &b)| cmp_words_canon(c, a, b) == Ordering::Equal)
    }
}

unsafe fn finalize_nested_pmap(
    c: &mut RtContext,
    at: &AtomTable,
    mut entries: Vec<(Vec<Word>, Option<Word>)>,
) -> Word {
    // SAFETY: Caller guarantees all Words in `entries` are live in `c.heap`.
    unsafe {
        if entries.is_empty() {
            return or_rt_err(at, c.heap.alloc_pmap(&[]));
        }
        entries.sort_by(|(pa, _), (pb, _)| cmp_path_canon(c, pa, pb));
        let mut filtered: Vec<(Vec<Word>, Option<Word>)> = Vec::with_capacity(entries.len());
        let n = entries.len();
        for i in 0..n {
            if i + 1 < n {
                if cmp_path_canon(c, &entries[i].0, &entries[i + 1].0) == Ordering::Equal {
                    return Word::atom(at.collision);
                }
                if entries[i].1.is_none() && is_prefix_path(c, &entries[i].0, &entries[i + 1].0) {
                    continue;
                }
            }
            filtered.push(std::mem::take(&mut entries[i]));
        }
        build_nested_pmap_iter(c, at, &filtered)
    }
}

unsafe fn build_nested_pmap_iter(
    c: &mut RtContext,
    at: &AtomTable,
    entries: &[(Vec<Word>, Option<Word>)],
) -> Word {
    // SAFETY: Caller guarantees `entries` is sorted, prefix-free, and all Words are live in `c.heap`.
    unsafe {
        let mut stack = vec![BuildFrame {
            depth: 0,
            end: entries.len(),
            cursor: 0,
            pairs: Vec::new(),
            owned_children: Vec::new(),
            pending_key: None,
        }];
        while let Some(top) = stack.last_mut() {
            if top.cursor < top.end {
                if let Err(err_w) = step_build_frame(c, at, entries, &mut stack) {
                    release_build_stack(c, &stack);
                    return err_w;
                }
                continue;
            }
            let Some(frame) = stack.pop() else {
                break;
            };
            let built = c.heap.alloc_pmap(&frame.pairs);
            release_items(c, &frame.owned_children);
            let map_w = match built {
                Ok(w) => w,
                Err(err) => {
                    release_build_stack(c, &stack);
                    return or_rt_err(at, Err(err));
                }
            };
            if let Some(parent) = stack.last_mut() {
                let pk = parent.pending_key.take().unwrap_or(Word::unit());
                parent.owned_children.push(map_w);
                parent.pairs.push((pk, map_w));
            } else {
                return map_w;
            }
        }
        or_rt_err(at, c.heap.alloc_pmap(&[]))
    }
}

unsafe fn step_build_frame(
    c: &mut RtContext,
    at: &AtomTable,
    entries: &[(Vec<Word>, Option<Word>)],
    stack: &mut Vec<BuildFrame>,
) -> Result<(), Word> {
    // SAFETY: Caller guarantees `stack` is non-empty and `top.cursor < top.end`.
    unsafe {
        let Some(top) = stack.last_mut() else {
            return Ok(());
        };
        let d = top.depth;
        let k = entries[top.cursor].0[d];
        let grp_start = top.cursor;
        let mut grp_end = grp_start + 1;
        while grp_end < top.end && cmp_words_canon(c, k, entries[grp_end].0[d]) == Ordering::Equal {
            grp_end += 1;
        }
        top.cursor = grp_end;
        if grp_end - grp_start == 1 && entries[grp_start].0.len() == d + 1 {
            match entries[grp_start].1 {
                Some(leaf) => top.pairs.push((k, leaf)),
                None => {
                    let empty = c
                        .heap
                        .alloc_pmap(&[])
                        .map_err(|err| or_rt_err(at, Err(err)))?;
                    top.owned_children.push(empty);
                    top.pairs.push((k, empty));
                }
            }
        } else {
            top.pending_key = Some(k);
            stack.push(BuildFrame {
                depth: d + 1,
                end: grp_end,
                cursor: grp_start,
                pairs: Vec::new(),
                owned_children: Vec::new(),
                pending_key: None,
            });
        }
        Ok(())
    }
}

unsafe fn release_build_stack(c: &mut RtContext, stack: &[BuildFrame]) {
    // SAFETY: Caller guarantees every word in `owned_children` holds RC >= 1 in `c.heap`.
    unsafe {
        for frame in stack {
            release_items(c, &frame.owned_children);
        }
    }
}
