//! C-ABI runtime shim for `R3-02b2` prefix scans (`scan`, `scanLeft`,
//! `scanInclusive`, `scanExclusive`), delegating `#parallel` associative scans
//! to [`crate::rt_join_scan_par`] and running canonical-tree / linear closure
//! scans with exact IEEE-754 `f64` `min`/`max` semantics.
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::{CANON_NAN_BITS, RtContext, Word, builtin_atom};

use crate::abi_map::AtomTable;
use crate::rt_arith::{int_to_word_with_atom, word_to_int};
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
use crate::rt_join_scan_par::{try_blelloch_fast_scan, try_blelloch_summary_scan};
use crate::rt_join_seq::{conv_err_word, extract_seq_words_res, invoke_closure_borrowed};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

const SCAN_DIR_EXCLUSIVE: i64 = 1;
const SCAN_STRAT_CANONICAL_TREE: i64 = 1;
const SCAN_STRAT_BLELLOCH_PAR: i64 = 2;
const SCAN_FLAG_HAS_INIT: i64 = 16;
const SCAN_FLAG_ALLOW_ATOM_ACC: i64 = 1024;

pub(crate) const FAST_OP_CLOSURE: i64 = 0;
pub(crate) const FAST_OP_INT_ADD: i64 = 1;
pub(crate) const FAST_OP_INT_MUL: i64 = 2;
pub(crate) const FAST_OP_INT_MIN: i64 = 3;
pub(crate) const FAST_OP_INT_MAX: i64 = 4;
pub(crate) const FAST_OP_INT_BIT_AND: i64 = 5;
pub(crate) const FAST_OP_INT_BIT_OR: i64 = 6;
pub(crate) const FAST_OP_INT_BIT_XOR: i64 = 7;
pub(crate) const FAST_OP_BOOL_AND: i64 = 8;
pub(crate) const FAST_OP_BOOL_OR: i64 = 9;
pub(crate) const FAST_OP_BOOL_XOR: i64 = 10;
pub(crate) const FAST_OP_F64_ADD: i64 = 11;
pub(crate) const FAST_OP_F64_MUL: i64 = 12;
pub(crate) const FAST_OP_F64_MIN: i64 = 13;
pub(crate) const FAST_OP_F64_MAX: i64 = 14;
pub(crate) const FAST_OP_STR_CONCAT: i64 = 15;

#[derive(Clone, Copy)]
pub(crate) struct ScanCfg {
    pub(crate) exclusive: bool,
    pub(crate) strategy: i64,
    pub(crate) has_init: bool,
    pub(crate) fast_op: i64,
    pub(crate) allow_atom_acc: bool,
}

/// Evaluates `PrimOp::PrefixScan` with operands `(coll, flags, step_fn [, init])`.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for Blelloch / canonical-tree / sequential prefix scan"
)]
pub(crate) unsafe extern "C" fn zed_jit_prefix_scan_owned(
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
        if args.len() < 3 || args.len() > 4 {
            return Word::atom(at.arity_mismatch);
        }
        let coll = args[0];
        let flags = args[1].as_int().unwrap_or(0);
        let step_fn = args[2];
        let init_opt = args.get(3).copied();
        let cfg = ScanCfg {
            exclusive: (flags & 3) == SCAN_DIR_EXCLUSIVE,
            strategy: (flags >> 2) & 3,
            has_init: (flags & SCAN_FLAG_HAS_INIT) != 0,
            fast_op: (flags >> 5) & 0x1F,
            allow_atom_acc: (flags & SCAN_FLAG_ALLOW_ATOM_ACC) != 0,
        };
        let mut check_atoms = vec![coll, step_fn];
        if !cfg.allow_atom_acc
            && let Some(iv) = init_opt
        {
            check_atoms.push(iv);
        }
        if let Some(merged) = propagate_borrowed_atoms(c, at, &check_atoms) {
            return merged;
        }
        let elems = match extract_seq_words_res(c, coll) {
            Ok(elems) => elems,
            Err(err) => return conv_err_word(at, err),
        };
        if elems.is_empty() {
            return or_rt_err(at, c.heap.alloc_pam_seq(&[]));
        }
        if cfg.strategy == SCAN_STRAT_BLELLOCH_PAR {
            if cfg.fast_op != FAST_OP_CLOSURE
                && let Some(out) = try_blelloch_fast_scan(c, at, &elems, init_opt, cfg)
            {
                return out;
            }
            let par_summary = flags >> 11;
            if par_summary != 0
                && let Some(out) =
                    try_blelloch_summary_scan(c, at, &elems, step_fn, init_opt, cfg, par_summary)
            {
                return out;
            }
        }
        if cfg.strategy == SCAN_STRAT_CANONICAL_TREE {
            return eval_canonical_tree_scan(c, at, &elems, step_fn, init_opt, cfg);
        }
        eval_linear_scan(c, at, &elems, step_fn, init_opt, cfg)
    }
}

#[expect(
    unsafe_code,
    reason = "canonical balanced-tree prefix scan matching zed-kernel bit-for-bit"
)]
unsafe fn eval_canonical_tree_scan(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    step_fn: Word,
    init_opt: Option<Word>,
    cfg: ScanCfg,
) -> Word {
    // SAFETY: Caller guarantees all input words live in `c.heap`.
    unsafe {
        let mut blocks: Vec<(u32, Word)> = Vec::new();
        let mut owned_out: Vec<Word> = Vec::with_capacity(elems.len());
        let n = elems.len();
        for (idx, &elem) in elems.iter().enumerate() {
            if !cfg.allow_atom_acc && user_atom_id_of(c, elem).is_some() {
                let _ = c.heap.inc_rc(elem);
                release_tree_blocks(c, &blocks);
                release_items(c, &owned_out);
                return elem;
            }
            if cfg.exclusive {
                let cur = if idx == 0 {
                    let Some(iv) = init_opt else {
                        release_tree_blocks(c, &blocks);
                        release_items(c, &owned_out);
                        return Word::atom(at.type_mismatch);
                    };
                    let _ = c.heap.inc_rc(iv);
                    iv
                } else {
                    finish_tree_prefix_word(c, at, &blocks, init_opt, cfg, step_fn)
                };
                if !cfg.allow_atom_acc && user_atom_id_of(c, cur).is_some() {
                    release_tree_blocks(c, &blocks);
                    release_items(c, &owned_out);
                    return cur;
                }
                owned_out.push(cur);
                if idx + 1 < n
                    && let Some(err) = push_tree_block(c, at, &mut blocks, elem, cfg, step_fn)
                {
                    release_tree_blocks(c, &blocks);
                    release_items(c, &owned_out);
                    return err;
                }
            } else {
                if let Some(err) = push_tree_block(c, at, &mut blocks, elem, cfg, step_fn) {
                    release_tree_blocks(c, &blocks);
                    release_items(c, &owned_out);
                    return err;
                }
                let cur = finish_tree_prefix_word(c, at, &blocks, init_opt, cfg, step_fn);
                if !cfg.allow_atom_acc && user_atom_id_of(c, cur).is_some() {
                    release_tree_blocks(c, &blocks);
                    release_items(c, &owned_out);
                    return cur;
                }
                owned_out.push(cur);
            }
        }
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&owned_out));
        release_tree_blocks(c, &blocks);
        release_items(c, &owned_out);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "merging owned canonical-tree block words in RtHeap"
)]
unsafe fn push_tree_block(
    c: &mut RtContext,
    at: &AtomTable,
    blocks: &mut Vec<(u32, Word)>,
    elem: Word,
    cfg: ScanCfg,
    step_fn: Word,
) -> Option<Word> {
    // SAFETY: Caller guarantees `blocks` contains owned words and `elem`/`step_fn` are live.
    unsafe {
        let _ = c.heap.inc_rc(elem);
        let mut cur = elem;
        let mut h = 0u32;
        while let Some((_, left)) = blocks.pop_if(|(th, _)| *th == h) {
            let next = apply_scan_word(c, at, cfg.fast_op, cfg.allow_atom_acc, step_fn, left, cur);
            let _ = c.heap.dec_rc(left);
            let _ = c.heap.dec_rc(cur);
            if !cfg.allow_atom_acc && user_atom_id_of(c, next).is_some() {
                return Some(next);
            }
            cur = next;
            h += 1;
        }
        blocks.push((h, cur));
        None
    }
}

#[expect(
    unsafe_code,
    reason = "reducing canonical-tree blocks right-to-left in RtHeap"
)]
unsafe fn finish_tree_prefix_word(
    c: &mut RtContext,
    at: &AtomTable,
    blocks: &[(u32, Word)],
    init_opt: Option<Word>,
    cfg: ScanCfg,
    step_fn: Word,
) -> Word {
    // SAFETY: Caller guarantees `blocks` and `init_opt`/`step_fn` are live words in `c.heap`.
    unsafe {
        let mut it = blocks.iter().rev().map(|&(_, w)| w);
        let Some(first) = it.next() else {
            return Word::atom(at.type_mismatch);
        };
        let _ = c.heap.inc_rc(first);
        let mut acc = first;
        for left in it {
            let next = apply_scan_word(c, at, cfg.fast_op, cfg.allow_atom_acc, step_fn, left, acc);
            let _ = c.heap.dec_rc(acc);
            if !cfg.allow_atom_acc && user_atom_id_of(c, next).is_some() {
                return next;
            }
            acc = next;
        }
        if cfg.has_init
            && let Some(iv) = init_opt
        {
            let res = apply_scan_word(c, at, cfg.fast_op, cfg.allow_atom_acc, step_fn, iv, acc);
            let _ = c.heap.dec_rc(acc);
            return res;
        }
        acc
    }
}

#[expect(unsafe_code, reason = "releasing owned canonical-tree block words")]
unsafe fn release_tree_blocks(c: &mut RtContext, blocks: &[(u32, Word)]) {
    // SAFETY: Caller guarantees every block word is owned in `c.heap`.
    unsafe {
        for &(_, w) in blocks {
            let _ = c.heap.dec_rc(w);
        }
    }
}

#[expect(
    unsafe_code,
    reason = "linear prefix scan over borrowed sequence Words in RtHeap"
)]
unsafe fn eval_linear_scan(
    c: &mut RtContext,
    at: &AtomTable,
    elems: &[Word],
    step_fn: Word,
    init_opt: Option<Word>,
    cfg: ScanCfg,
) -> Word {
    // SAFETY: Caller guarantees all input words live in `c.heap`.
    unsafe {
        let mut owned_out: Vec<Word> = Vec::with_capacity(elems.len());
        let mut acc: Option<Word> = if cfg.has_init {
            init_opt.inspect(|&w| {
                let _ = c.heap.inc_rc(w);
            })
        } else {
            None
        };
        for &elem in elems {
            if cfg.exclusive {
                let Some(cur) = acc else {
                    release_items(c, &owned_out);
                    return Word::atom(at.type_mismatch);
                };
                let _ = c.heap.inc_rc(cur);
                owned_out.push(cur);
                let next =
                    apply_scan_word(c, at, cfg.fast_op, cfg.allow_atom_acc, step_fn, cur, elem);
                let _ = c.heap.dec_rc(cur);
                if !cfg.allow_atom_acc && user_atom_id_of(c, next).is_some() {
                    release_items(c, &owned_out);
                    return next;
                }
                acc = Some(next);
            } else {
                let next = match acc {
                    None => {
                        let _ = c.heap.inc_rc(elem);
                        elem
                    }
                    Some(prev) => {
                        let n = apply_scan_word(
                            c,
                            at,
                            cfg.fast_op,
                            cfg.allow_atom_acc,
                            step_fn,
                            prev,
                            elem,
                        );
                        let _ = c.heap.dec_rc(prev);
                        n
                    }
                };
                if !cfg.allow_atom_acc && user_atom_id_of(c, next).is_some() {
                    release_items(c, &owned_out);
                    return next;
                }
                let _ = c.heap.inc_rc(next);
                owned_out.push(next);
                acc = Some(next);
            }
        }
        if let Some(a) = acc {
            let _ = c.heap.dec_rc(a);
        }
        let out = or_rt_err(at, c.heap.alloc_pam_seq(&owned_out));
        release_items(c, &owned_out);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "applying scan fast_op or closure trampoline to borrowed Words"
)]
unsafe fn apply_scan_word(
    c: &mut RtContext,
    at: &AtomTable,
    fast_op: i64,
    allow_atom_acc: bool,
    step_fn: Word,
    lhs: Word,
    rhs: Word,
) -> Word {
    // SAFETY: Caller guarantees `lhs`, `rhs`, and `step_fn` are live words in `c.heap`.
    unsafe {
        if !allow_atom_acc && user_atom_id_of(c, lhs).is_some() {
            let _ = c.heap.inc_rc(lhs);
            return lhs;
        }
        if !allow_atom_acc && user_atom_id_of(c, rhs).is_some() {
            let _ = c.heap.inc_rc(rhs);
            return rhs;
        }
        if fast_op == FAST_OP_CLOSURE {
            return invoke_closure_borrowed(c, at, step_fn, &[lhs, rhs]);
        }
        match fast_op {
            FAST_OP_INT_ADD | FAST_OP_INT_MUL | FAST_OP_INT_MIN | FAST_OP_INT_MAX
            | FAST_OP_INT_BIT_AND | FAST_OP_INT_BIT_OR | FAST_OP_INT_BIT_XOR => {
                let (Some(a), Some(b)) = (word_to_int(c, lhs), word_to_int(c, rhs)) else {
                    return Word::atom(at.type_mismatch);
                };
                let res = match fast_op {
                    FAST_OP_INT_ADD => a.add(&b),
                    FAST_OP_INT_MUL => a.mul(&b),
                    FAST_OP_INT_MIN => {
                        if a <= b {
                            a
                        } else {
                            b
                        }
                    }
                    FAST_OP_INT_MAX => {
                        if a >= b {
                            a
                        } else {
                            b
                        }
                    }
                    FAST_OP_INT_BIT_AND => zed_num::Int::from_bigint(a.to_bigint() & b.to_bigint()),
                    FAST_OP_INT_BIT_OR => zed_num::Int::from_bigint(a.to_bigint() | b.to_bigint()),
                    _ => zed_num::Int::from_bigint(a.to_bigint() ^ b.to_bigint()),
                };
                int_to_word_with_atom(c, &res, at.alloc_failed)
            }
            FAST_OP_BOOL_AND | FAST_OP_BOOL_OR | FAST_OP_BOOL_XOR => {
                let (Some(a), Some(b)) = (lhs.as_bool(), rhs.as_bool()) else {
                    return Word::atom(at.type_mismatch);
                };
                Word::bool(match fast_op {
                    FAST_OP_BOOL_AND => a && b,
                    FAST_OP_BOOL_OR => a || b,
                    _ => a ^ b,
                })
            }
            FAST_OP_F64_ADD | FAST_OP_F64_MUL | FAST_OP_F64_MIN | FAST_OP_F64_MAX => {
                let (Some(a), Some(b)) = (lhs.as_f64(), rhs.as_f64()) else {
                    return Word::atom(at.type_mismatch);
                };
                Word::f64(match fast_op {
                    FAST_OP_F64_ADD => a + b,
                    FAST_OP_F64_MUL => a * b,
                    FAST_OP_F64_MIN => ieee_min_f64(a, b),
                    _ => ieee_max_f64(a, b),
                })
            }
            FAST_OP_STR_CONCAT => or_rt_err(at, c.heap.rope_concat(lhs, rhs)),
            _ => Word::atom(at.type_mismatch),
        }
    }
}

#[inline]
pub(crate) fn ieee_min_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::from_bits(CANON_NAN_BITS);
    }
    if a == 0.0 && b == 0.0 {
        return if a.is_sign_negative() || b.is_sign_negative() {
            -0.0
        } else {
            0.0
        };
    }
    match a.total_cmp(&b) {
        Ordering::Greater => b,
        Ordering::Less | Ordering::Equal => a,
    }
}

#[inline]
pub(crate) fn ieee_max_f64(a: f64, b: f64) -> f64 {
    if a.is_nan() || b.is_nan() {
        return f64::from_bits(CANON_NAN_BITS);
    }
    if a == 0.0 && b == 0.0 {
        return if a.is_sign_positive() || b.is_sign_positive() {
            0.0
        } else {
            -0.0
        };
    }
    match a.total_cmp(&b) {
        Ordering::Less => b,
        Ordering::Greater | Ordering::Equal => a,
    }
}
