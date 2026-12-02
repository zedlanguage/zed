//! C-ABI runtime shims for `R3-02b2` n-way Veldhuizen Leapfrog joins (`joinN`,
//! `zipN`), `MaxEnd` interval overlap joins (`intervalJoin`), and canonical
//! range-algebra joins (`rangeUnion`, `rangeIntersect`, `rangeDiff`).
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::join::{
    IntervalKey, IntervalTree, OverlapKind, canonical_half_open_ranges, interval_overlap_join,
    leapfrog_join_pam_by_budgeted, range_algebra_difference, range_algebra_intersect,
    range_algebra_union,
};
use zed_rt::{ObjTag, PamBudget, PamError, PamTree, RtContext, SizeOnly, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_ops::{HeapWordOrd, pam_budget_from_heap};
use crate::rt_join_seq::{
    closure_arity, cmp_words_canon, extract_seq_words, extract_sorted_kv, invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

const NWAY_JOIN_INNER: i64 = 0;
const NWAY_ZIP: i64 = 1;
const NWAY_INTERVAL_CLOSED: i64 = 2;
const NWAY_INTERVAL_HALF_OPEN: i64 = 3;
const NWAY_RANGE_UNION: i64 = 4;
const NWAY_RANGE_INTERSECT: i64 = 5;
const NWAY_RANGE_DIFF: i64 = 6;

/// Evaluates `PrimOp::JoinNWay` (`joinN`, `zipN`, `intervalJoin`, `rangeUnion/Intersect/Diff`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for n-way leapfrog, interval, and range-algebra joins"
)]
pub(crate) unsafe extern "C" fn zed_jit_join_nway_owned(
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
        if args.len() < 3 {
            return Word::atom(at.arity_mismatch);
        }
        let mode = args[0].as_int().unwrap_or(0);
        let colls = &args[1..];
        if let Some(merged) = propagate_borrowed_atoms(c, at, colls) {
            return merged;
        }
        match mode {
            NWAY_JOIN_INNER => eval_leapfrog_nway(c, at, colls, false),
            NWAY_ZIP => eval_leapfrog_nway(c, at, colls, true),
            NWAY_INTERVAL_CLOSED => eval_interval_overlap(c, at, colls, OverlapKind::Closed),
            NWAY_INTERVAL_HALF_OPEN => eval_interval_overlap(c, at, colls, OverlapKind::HalfOpen),
            NWAY_RANGE_UNION | NWAY_RANGE_INTERSECT | NWAY_RANGE_DIFF => {
                eval_range_algebra_join(c, at, colls, mode)
            }
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[expect(unsafe_code, reason = "n-way Veldhuizen Leapfrog join over PamTrees")]
unsafe fn eval_leapfrog_nway(
    c: &mut RtContext,
    at: &AtomTable,
    colls: &[Word],
    assert_equal: bool,
) -> Word {
    // SAFETY: Caller guarantees all `colls` words live in `c.heap`.
    unsafe {
        let mut trees: Vec<PamTree<Word, Word, SizeOnly>> = Vec::with_capacity(colls.len());
        let mut budget_val = pam_budget_from_heap(c);
        let mut budget = budget_val.as_mut();
        {
            let ord = HeapWordOrd(c);
            for &coll in colls {
                let Some(kvs) = extract_sorted_kv(c, coll) else {
                    return Word::atom(at.type_mismatch);
                };
                let Ok(tree) = PamTree::<Word, Word, SizeOnly>::from_sorted_checked_by_budgeted(
                    &ord,
                    kvs,
                    &mut budget,
                ) else {
                    return Word::atom(at.alloc_failed);
                };
                trees.push(tree);
            }
        }
        let expected_len = trees[0].len();
        if assert_equal && trees.iter().any(|t| t.len() != expected_len) {
            return Word::atom(at.assert_empty);
        }
        let matched: Vec<(Word, Vec<Word>)> = {
            let ord = HeapWordOrd(c);
            let refs: Vec<&PamTree<Word, Word, SizeOnly>> = trees.iter().collect();
            let Ok(joined): Result<PamTree<Word, Vec<Word>, SizeOnly>, _> =
                leapfrog_join_pam_by_budgeted(
                    &refs,
                    &ord,
                    |_, vals| vals.iter().map(|&&v| v).collect::<Vec<Word>>(),
                    &mut budget,
                )
            else {
                return Word::atom(at.alloc_failed);
            };
            joined.iter().map(|(&k, row)| (k, row.clone())).collect()
        };
        if assert_equal && matched.len() as u64 != expected_len {
            return Word::atom(at.assert_empty);
        }
        let Some(owned_rows) = alloc_tuple_rows(c, matched.iter().map(|(_, r)| r.as_slice()))
        else {
            return Word::atom(at.alloc_failed);
        };
        let pairs: Vec<(Word, Word)> = matched
            .iter()
            .zip(owned_rows.iter())
            .map(|(&(k, _), &tup)| (k, tup))
            .collect();
        let out = or_rt_err(at, c.heap.alloc_pmap(&pairs));
        release_items(c, &owned_rows);
        out
    }
}

#[expect(unsafe_code, reason = "allocating owned tuple list with OOM cleanup")]
unsafe fn alloc_tuple_rows<'a>(
    c: &mut RtContext,
    rows: impl Iterator<Item = &'a [Word]>,
) -> Option<Vec<Word>> {
    // SAFETY: Caller guarantees every word in `rows` is live in `c.heap`.
    unsafe {
        let mut owned = Vec::new();
        for row in rows {
            let Ok(tup) = c.heap.alloc_tuple(row) else {
                release_items(c, &owned);
                return None;
            };
            owned.push(tup);
        }
        Some(owned)
    }
}

#[expect(
    unsafe_code,
    reason = "rank-compressed MaxEnd interval overlap join on RtHeap"
)]
unsafe fn eval_interval_overlap(
    c: &mut RtContext,
    at: &AtomTable,
    colls: &[Word],
    kind: OverlapKind,
) -> Word {
    // SAFETY: Caller guarantees `colls` words live in `c.heap`.
    unsafe {
        if colls.len() != 2 {
            return Word::atom(at.arity_mismatch);
        }
        let (Some(li), Some(ri)) = (
            extract_seq_words(c, colls[0]),
            extract_seq_words(c, colls[1]),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(l_triples), Some(r_triples)) = (parse_triples(c, &li), parse_triples(c, &ri))
        else {
            return Word::atom(at.type_mismatch);
        };
        let mut eps = Vec::with_capacity((l_triples.len() + r_triples.len()) * 2);
        for &(lo, hi, _) in l_triples.iter().chain(r_triples.iter()) {
            eps.push(lo);
            eps.push(hi);
        }
        let ranked = build_ranked_endpoints(c, eps);
        let mut budget_val = pam_budget_from_heap(c);
        let mut budget = budget_val.as_mut();
        let l_tree = build_interval_tree(c, &l_triples, &ranked, &mut budget);
        let r_tree = build_interval_tree(c, &r_triples, &ranked, &mut budget);
        let (Ok(lt), Ok(rt)) = (l_tree, r_tree) else {
            return Word::atom(at.alloc_failed);
        };
        let matches = interval_overlap_join(&lt, &rt, kind);
        let raw_pairs: Vec<[Word; 2]> = matches.iter().map(|m| [m.left_val, m.right_val]).collect();
        let Some(pairs) = alloc_tuple_rows(c, raw_pairs.iter().map(|p| p.as_slice())) else {
            return Word::atom(at.alloc_failed);
        };
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&pairs));
        release_items(c, &pairs);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "rank-compressed canonical range-algebra join on RtHeap"
)]
unsafe fn eval_range_algebra_join(
    c: &mut RtContext,
    at: &AtomTable,
    colls: &[Word],
    mode: i64,
) -> Word {
    // SAFETY: Caller guarantees `colls` words live in `c.heap`.
    unsafe {
        if colls.len() != 2 {
            return Word::atom(at.arity_mismatch);
        }
        let (Some(li), Some(ri)) = (
            extract_seq_words(c, colls[0]),
            extract_seq_words(c, colls[1]),
        ) else {
            return Word::atom(at.type_mismatch);
        };
        let (Some(l_pairs), Some(r_pairs)) = (parse_pairs(c, &li), parse_pairs(c, &ri)) else {
            return Word::atom(at.type_mismatch);
        };
        let mut eps = Vec::with_capacity((l_pairs.len() + r_pairs.len()) * 2);
        for &(lo, hi) in l_pairs.iter().chain(r_pairs.iter()) {
            eps.push(lo);
            eps.push(hi);
        }
        let ranked = build_ranked_endpoints(c, eps);
        let l_r: Vec<(u64, u64)> = l_pairs
            .iter()
            .map(|&(lo, hi)| (rank_of(c, &ranked, lo), rank_of(c, &ranked, hi)))
            .collect();
        let r_r: Vec<(u64, u64)> = r_pairs
            .iter()
            .map(|&(lo, hi)| (rank_of(c, &ranked, lo), rank_of(c, &ranked, hi)))
            .collect();
        let mut budget_val = pam_budget_from_heap(c);
        let mut budget = budget_val.as_mut();
        let (Ok(ta), Ok(tb)) = (
            canonical_half_open_ranges(&l_r, &mut budget),
            canonical_half_open_ranges(&r_r, &mut budget),
        ) else {
            return Word::atom(at.alloc_failed);
        };
        let res_tree = match mode {
            NWAY_RANGE_UNION => range_algebra_union(&ta, &tb, &mut budget),
            NWAY_RANGE_INTERSECT => range_algebra_intersect(&ta, &tb, &mut budget),
            _ => range_algebra_difference(&ta, &tb, &mut budget),
        };
        let Ok(tree) = res_tree else {
            return Word::atom(at.alloc_failed);
        };
        let raw_out: Vec<[Word; 2]> = tree
            .iter()
            .map(|(k, _)| [ranked[k.lo as usize], ranked[k.hi as usize]])
            .collect();
        let Some(out_pairs) = alloc_tuple_rows(c, raw_out.iter().map(|p| p.as_slice())) else {
            return Word::atom(at.alloc_failed);
        };
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&out_pairs));
        release_items(c, &out_pairs);
        out
    }
}

#[expect(unsafe_code, reason = "reading (lo, hi, val) 3-tuple Words on RtHeap")]
unsafe fn parse_triples(c: &RtContext, items: &[Word]) -> Option<Vec<(Word, Word, Word)>> {
    // SAFETY: Caller guarantees `items` are live words in `c.heap`.
    unsafe {
        let mut out = Vec::with_capacity(items.len());
        for &it in items {
            let xs = extract_seq_words(c, it)?;
            if xs.len() != 3 {
                return None;
            }
            out.push((xs[0], xs[1], xs[2]));
        }
        Some(out)
    }
}

#[expect(unsafe_code, reason = "reading (lo, hi) 2-tuple Words on RtHeap")]
unsafe fn parse_pairs(c: &RtContext, items: &[Word]) -> Option<Vec<(Word, Word)>> {
    // SAFETY: Caller guarantees `items` are live words in `c.heap`.
    unsafe {
        let mut out = Vec::with_capacity(items.len());
        for &it in items {
            let xs = extract_seq_words(c, it)?;
            if xs.len() != 2 {
                return None;
            }
            out.push((xs[0], xs[1]));
        }
        Some(out)
    }
}

#[expect(unsafe_code, reason = "sorting endpoint Words canonically on RtHeap")]
unsafe fn build_ranked_endpoints(c: &RtContext, mut eps: Vec<Word>) -> Vec<Word> {
    // SAFETY: Caller guarantees all words in `eps` live in `c.heap`.
    unsafe {
        eps.sort_by(|&a, &b| cmp_words_canon(c, a, b));
        eps.dedup_by(|a, b| cmp_words_canon(c, *a, *b) == Ordering::Equal);
        eps
    }
}

#[expect(
    unsafe_code,
    reason = "binary-searching ranked endpoint table on RtHeap"
)]
unsafe fn rank_of(c: &RtContext, ranked: &[Word], target: Word) -> u64 {
    // SAFETY: Caller guarantees `ranked` and `target` live in `c.heap`.
    unsafe {
        ranked
            .binary_search_by(|&w| cmp_words_canon(c, w, target))
            .unwrap_or(0) as u64
    }
}

#[expect(
    unsafe_code,
    reason = "building MaxEnd IntervalTree over rank-compressed endpoints"
)]
unsafe fn build_interval_tree(
    c: &RtContext,
    triples: &[(Word, Word, Word)],
    ranked: &[Word],
    budget: &mut Option<&mut PamBudget>,
) -> Result<IntervalTree<u64, Word>, PamError> {
    // SAFETY: Caller guarantees all words live in `c.heap`.
    unsafe {
        let mut entries: Vec<(IntervalKey<u64>, Word)> = triples
            .iter()
            .enumerate()
            .map(|(i, &(lo, hi, v))| {
                (
                    IntervalKey::new(rank_of(c, ranked, lo), rank_of(c, ranked, hi), i as u64),
                    v,
                )
            })
            .collect();
        entries.sort_by(|a, b| a.0.cmp(&b.0));
        PamTree::from_sorted_budgeted(entries, budget)
    }
}

/// Evaluates `PrimOp::Discard` (`filter` / `where`) on `PSet`, `PMap`, `PamSeq`, `Array`, `PVec`.
#[expect(unsafe_code, reason = "C-ABI JIT/AOT shim for Discard / filter")]
pub(crate) unsafe extern "C" fn zed_jit_seq_filter_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ct: u64,
    cp: u64,
    ft: u64,
    fp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `coll`/`pred_fn`.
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
        let two_arg = closure_arity(c, pred) == Some(2);
        if hdr.tag == ObjTag::PSet {
            let items = c.heap.pset_to_vec(coll).unwrap_or_default();
            let mut kept = Vec::new();
            for x in items {
                let r = if two_arg {
                    invoke_closure_borrowed(c, at, pred, &[x, x])
                } else {
                    invoke_closure_borrowed(c, at, pred, &[x])
                };
                if user_atom_id_of(c, r).is_some() {
                    return r;
                }
                let keep = r.as_bool().unwrap_or(false);
                let _ = c.heap.dec_rc(r);
                if keep {
                    kept.push(x);
                }
            }
            return or_rt_err(at, c.heap.alloc_pset(&kept));
        }
        let Some(entries) = extract_sorted_kv(c, coll) else {
            return Word::atom(at.type_mismatch);
        };
        let mut kept: Vec<(Word, Word)> = Vec::new();
        for (k, v) in entries {
            let r = if two_arg {
                invoke_closure_borrowed(c, at, pred, &[k, v])
            } else {
                invoke_closure_borrowed(c, at, pred, &[v])
            };
            if user_atom_id_of(c, r).is_some() {
                return r;
            }
            let keep = r.as_bool().unwrap_or(false);
            let _ = c.heap.dec_rc(r);
            if keep {
                kept.push((k, v));
            }
        }
        or_rt_err(at, c.heap.alloc_pmap(&kept))
    }
}
