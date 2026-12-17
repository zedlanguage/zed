//! C-ABI runtime shims for `R3-02a` morphism remap primitives (`Reindex`,
//! `Group`, `MapInverse`, `MapImage`, `Classes`) over [`zed_rt::RtContext`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{ObjTag, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_seq::{
    ConvErr, closure_arity, cmp_words_canon, conv_err_word, extract_seq_words_res,
    extract_sorted_kv_res, invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

/// Mode code for `ZirClassesMode::PairSeq` (`[(T, T)]`).
pub(crate) const CLASSES_MODE_PAIR_SEQ: u8 = 0;
/// Mode code for `ZirClassesMode::PairSet` (`Set((T, T))`).
pub(crate) const CLASSES_MODE_PAIR_SET: u8 = 1;
/// Mode code for `ZirClassesMode::LinkMap` (`Map(T, T)`).
pub(crate) const CLASSES_MODE_LINK_MAP: u8 = 2;
/// Mode code for `ZirClassesMode::AdjMap` (`Map(T, Set(T) | [T])`).
pub(crate) const CLASSES_MODE_ADJ_MAP: u8 = 3;

/// Evaluates `PrimOp::Reindex` with 2 inputs `[source, key_fn]` or 3 inputs
/// `[source, key_fn, val_fn]`, returning a canonical `PMap` or `#collision`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for 2- and 3-arity PrimOp::Reindex"
)]
pub(crate) unsafe extern "C" fn zed_jit_reindex_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ptr: *const Word,
    len: usize,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `(ptr, len)` words.
    unsafe {
        let (Some(c), at, Some(args)) = (ctx_mut(ctx), atoms_ref(atoms), slice_from_raw(ptr, len))
        else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if args.len() < 2 || args.len() > 3 {
            return Word::atom(at.arity_mismatch);
        }
        if let Some(merged) = propagate_borrowed_atoms(c, at, args) {
            return merged;
        }
        let source = args[0];
        let key_fn = args[1];
        let val_fn = args.get(2).copied();
        let entries = match extract_sorted_kv_res(c, source) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let Some(kf_arity) = closure_arity(c, key_fn) else {
            return Word::atom(at.type_mismatch);
        };
        let vf_arity = match val_fn {
            Some(vf) => match closure_arity(c, vf) {
                Some(ar) => Some(ar),
                None => return Word::atom(at.type_mismatch),
            },
            None => None,
        };
        if !matches!(kf_arity, 1 | 2) || vf_arity.is_some_and(|a| !matches!(a, 1 | 2)) {
            return Word::atom(at.arity_mismatch);
        }
        let kf_two = kf_arity == 2;
        let vf_two = vf_arity == Some(2);
        let mut owned_temps: Vec<Word> = Vec::with_capacity(entries.len() * 2);
        let mut pairs: Vec<(Word, Word)> = Vec::with_capacity(entries.len());
        for (k, v) in entries {
            let nk = if kf_two {
                invoke_closure_borrowed(c, at, key_fn, &[k, v])
            } else {
                invoke_closure_borrowed(c, at, key_fn, &[k])
            };
            owned_temps.push(nk);
            let nv = match val_fn {
                Some(vf) => {
                    let w = if vf_two {
                        invoke_closure_borrowed(c, at, vf, &[k, v])
                    } else {
                        invoke_closure_borrowed(c, at, vf, &[v])
                    };
                    owned_temps.push(w);
                    w
                }
                None => v,
            };
            pairs.push((nk, nv));
        }
        pairs.sort_by(|(ka, _), (kb, _)| cmp_words_canon(c, *ka, *kb));
        if pairs
            .windows(2)
            .any(|w| cmp_words_canon(c, w[0].0, w[1].0) == Ordering::Equal)
        {
            release_items(c, &owned_temps);
            return Word::atom(at.collision);
        }
        let out = or_rt_err(at, c.heap.alloc_pmap(&pairs));
        release_items(c, &owned_temps);
        out
    }
}

/// Evaluates `PrimOp::Group` (`(source, key_fn) -> PMap<K2, PMap<K1, V>>`).
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for widening PrimOp::Group")]
pub(crate) unsafe extern "C" fn zed_jit_group_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    ft: u64,
    fp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`/`key_fn`.
    unsafe {
        let (coll, key_fn) = (Word::from_raw_parts(ct, cp), Word::from_raw_parts(ft, fp));
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[coll, key_fn]) {
            return merged;
        }
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let Some(ar) = closure_arity(c, key_fn) else {
            return Word::atom(at.type_mismatch);
        };
        if !matches!(ar, 1 | 2) {
            return Word::atom(at.arity_mismatch);
        }
        let two_arg = ar == 2;
        let mut owned_keys: Vec<Word> = Vec::with_capacity(entries.len());
        let mut keyed: Vec<(Word, Word, Word)> = Vec::with_capacity(entries.len());
        for (k, v) in entries {
            let gk = if two_arg {
                invoke_closure_borrowed(c, at, key_fn, &[k, v])
            } else {
                invoke_closure_borrowed(c, at, key_fn, &[v])
            };
            owned_keys.push(gk);
            keyed.push((gk, k, v));
        }
        keyed.sort_by(|(ga, _, _), (gb, _, _)| cmp_words_canon(c, *ga, *gb));
        let out = build_group_pmap(c, at, &keyed);
        release_items(c, &owned_keys);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "allocating nested bucket PMaps for PrimOp::Group"
)]
unsafe fn build_group_pmap(
    c: &mut RtContext,
    at: &AtomTable,
    keyed: &[(Word, Word, Word)],
) -> Word {
    // SAFETY: Caller guarantees every word in `keyed` is live in `c.heap`.
    unsafe {
        let mut outer_pairs: Vec<(Word, Word)> = Vec::new();
        let mut owned_buckets: Vec<Word> = Vec::new();
        let mut start = 0usize;
        while start < keyed.len() {
            let gk = keyed[start].0;
            let mut end = start + 1;
            while end < keyed.len() && cmp_words_canon(c, gk, keyed[end].0) == Ordering::Equal {
                end += 1;
            }
            let inner: Vec<(Word, Word)> =
                keyed[start..end].iter().map(|&(_, k, v)| (k, v)).collect();
            let bucket = match c.heap.alloc_pmap(&inner) {
                Ok(b) => b,
                Err(err) => {
                    release_items(c, &owned_buckets);
                    return or_rt_err(at, Err(err));
                }
            };
            owned_buckets.push(bucket);
            outer_pairs.push((gk, bucket));
            start = end;
        }
        let out = or_rt_err(at, c.heap.alloc_pmap(&outer_pairs));
        release_items(c, &owned_buckets);
        out
    }
}

/// Evaluates `PrimOp::MapInverse` (`source -> PMap<V, K> | #collision`).
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PrimOp::MapInverse")]
pub(crate) unsafe extern "C" fn zed_jit_map_inverse_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`.
    unsafe {
        let coll = Word::from_raw_parts(ct, cp);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, coll).is_some() {
            let _ = c.heap.inc_rc(coll);
            return coll;
        }
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let mut inv: Vec<(Word, Word)> = entries.into_iter().map(|(k, v)| (v, k)).collect();
        inv.sort_by(|(va, _), (vb, _)| cmp_words_canon(c, *va, *vb));
        if inv
            .windows(2)
            .any(|w| cmp_words_canon(c, w[0].0, w[1].0) == Ordering::Equal)
        {
            return Word::atom(at.collision);
        }
        or_rt_err(at, c.heap.alloc_pmap(&inv))
    }
}

/// Evaluates `PrimOp::MapImage` (`source -> PSet<V>`).
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PrimOp::MapImage")]
pub(crate) unsafe extern "C" fn zed_jit_map_image_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`.
    unsafe {
        let coll = Word::from_raw_parts(ct, cp);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, coll).is_some() {
            let _ = c.heap.inc_rc(coll);
            return coll;
        }
        let entries = match extract_sorted_kv_res(c, coll) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let vals: Vec<Word> = entries.into_iter().map(|(_, v)| v).collect();
        or_rt_err(at, c.heap.alloc_pset(&vals))
    }
}

/// Evaluates `PrimOp::Classes` (`classes(links) -> Map(K, Map(K, ()))`) across
/// all 4 `ZirClassesMode` input encodings (`0..=3`), returning minimum-key
/// canonical connected-component partitions matching `zed-kernel`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for PrimOp::Classes")]
pub(crate) unsafe extern "C" fn zed_jit_classes_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    mode: u8,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `links` word.
    unsafe {
        let links = Word::from_raw_parts(ct, cp);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if user_atom_id_of(c, links).is_some() {
            let _ = c.heap.inc_rc(links);
            return links;
        }
        let mut nodes: Vec<Word> = Vec::new();
        let mut edges: Vec<(Word, Word)> = Vec::new();
        if let Err(err) = extract_class_graph(c, mode, links, &mut nodes, &mut edges) {
            return conv_err_word(at, err);
        }
        if nodes.is_empty() {
            return or_rt_err(at, c.heap.alloc_pmap(&[]));
        }
        nodes.sort_by(|a, b| cmp_words_canon(c, *a, *b));
        nodes.dedup_by(|a, b| cmp_words_canon(c, *a, *b) == Ordering::Equal);
        build_min_key_classes_pmap(c, at, &nodes, &edges)
    }
}

#[expect(
    unsafe_code,
    reason = "extracting undirected graph nodes and edges from collection Words"
)]
unsafe fn extract_class_graph(
    c: &RtContext,
    mode: u8,
    links: Word,
    nodes: &mut Vec<Word>,
    edges: &mut Vec<(Word, Word)>,
) -> Result<(), ConvErr> {
    // SAFETY: Caller guarantees `links` is a live word in `c.heap`.
    unsafe {
        match mode {
            CLASSES_MODE_PAIR_SEQ => {
                let items = extract_seq_words_res(c, links)?;
                for item in items {
                    let (a, b) = extract_pair_words(c, item)?;
                    nodes.push(a);
                    nodes.push(b);
                    edges.push((a, b));
                }
                Ok(())
            }
            CLASSES_MODE_PAIR_SET => {
                let entries = extract_sorted_kv_res(c, links)?;
                for (k, _) in entries {
                    let (a, b) = extract_pair_words(c, k)?;
                    nodes.push(a);
                    nodes.push(b);
                    edges.push((a, b));
                }
                Ok(())
            }
            CLASSES_MODE_LINK_MAP => {
                let entries = extract_sorted_kv_res(c, links)?;
                for (k, v) in entries {
                    nodes.push(k);
                    nodes.push(v);
                    edges.push((k, v));
                }
                Ok(())
            }
            CLASSES_MODE_ADJ_MAP => {
                let entries = extract_sorted_kv_res(c, links)?;
                for (k, v) in entries {
                    nodes.push(k);
                    let nbs = extract_sorted_kv_res(c, v)?;
                    for (_, nb) in nbs {
                        nodes.push(nb);
                        edges.push((k, nb));
                    }
                }
                Ok(())
            }
            _ => Err(ConvErr::TypeMismatch),
        }
    }
}

#[expect(
    unsafe_code,
    reason = "extracting 2-element pair from Tuple or sequence Word"
)]
unsafe fn extract_pair_words(c: &RtContext, pair: Word) -> Result<(Word, Word), ConvErr> {
    // SAFETY: Caller guarantees `pair` is live in `c.heap`.
    unsafe {
        let Ok(hdr) = c.heap.header(pair) else {
            return Err(ConvErr::TypeMismatch);
        };
        if hdr.tag == ObjTag::Tuple {
            let items = c
                .heap
                .tuple_items(pair)
                .map_err(|_| ConvErr::TypeMismatch)?;
            return match items {
                [a, b] => Ok((*a, *b)),
                _ => Err(ConvErr::TypeMismatch),
            };
        }
        let items = extract_seq_words_res(c, pair)?;
        match items.as_slice() {
            [a, b] => Ok((*a, *b)),
            _ => Err(ConvErr::TypeMismatch),
        }
    }
}

fn uf_find(parent: &mut [usize], mut x: usize) -> usize {
    while parent[x] != x {
        let gp = parent[parent[x]];
        parent[x] = gp;
        x = gp;
    }
    x
}

#[expect(
    unsafe_code,
    reason = "building canonical min-key connected-component PMap<K, PMap<K, ()>>"
)]
unsafe fn build_min_key_classes_pmap(
    c: &mut RtContext,
    at: &AtomTable,
    nodes: &[Word],
    edges: &[(Word, Word)],
) -> Word {
    // SAFETY: Caller guarantees `nodes` is sorted/deduped and all words are live in `c.heap`.
    unsafe {
        let n = nodes.len();
        let mut parent: Vec<usize> = (0..n).collect();
        for &(a, b) in edges {
            let Ok(ia) = nodes.binary_search_by(|w| cmp_words_canon(c, *w, a)) else {
                continue;
            };
            let Ok(ib) = nodes.binary_search_by(|w| cmp_words_canon(c, *w, b)) else {
                continue;
            };
            let ra = uf_find(&mut parent, ia);
            let rb = uf_find(&mut parent, ib);
            if ra < rb {
                parent[rb] = ra;
            } else if rb < ra {
                parent[ra] = rb;
            }
        }
        let mut buckets: Vec<Vec<(Word, Word)>> = vec![Vec::new(); n];
        for (idx, &node) in nodes.iter().enumerate() {
            let root = uf_find(&mut parent, idx);
            buckets[root].push((node, Word::unit()));
        }
        let mut outer_pairs: Vec<(Word, Word)> = Vec::new();
        let mut owned_buckets: Vec<Word> = Vec::new();
        for (root, members) in buckets.into_iter().enumerate() {
            if members.is_empty() {
                continue;
            }
            let inner = match c.heap.alloc_pmap(&members) {
                Ok(b) => b,
                Err(err) => {
                    release_items(c, &owned_buckets);
                    return or_rt_err(at, Err(err));
                }
            };
            owned_buckets.push(inner);
            outer_pairs.push((nodes[root], inner));
        }
        let out = or_rt_err(at, c.heap.alloc_pmap(&outer_pairs));
        release_items(c, &owned_buckets);
        out
    }
}
