//! C-ABI runtime shims for `R3-02b2` three-region binary relational joins and
//! `O(1)` shared-subtree persistent `diff` over [`zed_rt::RtContext`]. N-way
//! Leapfrog, interval overlap, and range-algebra joins live in [`crate::rt_join_nway`].
//!
//! Zero compiler or kernel dependencies so this module compiles directly into
//! both Cranelift JIT and the standalone `< 1 MB` `libzed_aot_rt.a` archive.

use std::cmp::Ordering;

use zed_rt::join::{JoinEntry, canonicalize_region_error_by, join3_entries_by_budgeted};
use zed_rt::{
    Join3Policy, ObjTag, PMapDiffAtoms, PamBudget, PamError, PamOrder, PamTree, RegionPolicy,
    RtContext, SizeOnly, Word, builtin_atom,
};

use crate::abi_map::AtomTable;
use crate::rt_coll::{or_rt_err, propagate_borrowed_atoms};
pub(crate) use crate::rt_join_nway::zed_jit_join_nway_owned;
use crate::rt_join_seq::{
    ConvErr, closure_arity, cmp_words_canon, conv_err_word, extract_sorted_kv_res,
    invoke_closure_borrowed,
};
use crate::rt_shims::{atoms_ref, ctx_mut, release_items, slice_from_raw, user_atom_id_of};

const POL_KEEP: i64 = 1;
const POL_ASSERT_EMPTY: i64 = 2;

const ABS_NOT_FOUND: i64 = 2;
const JOIN3_FLAG_HAS_HANDLERS: i64 = 1024;
const JOIN3_FLAG_LEFT_SEMI: i64 = 2048;

pub(crate) fn pam_budget_from_heap(c: &RtContext) -> Option<PamBudget> {
    c.heap
        .memory_limit()
        .map(|lim| PamBudget::with_limit(lim.saturating_sub(c.heap.stats().live_bytes)))
}

pub(crate) struct HeapWordOrd<'a>(pub(crate) &'a RtContext);

impl PamOrder<Word> for HeapWordOrd<'_> {
    fn cmp_keys(&self, a: &Word, b: &Word) -> Result<Ordering, PamError> {
        // SAFETY: `self.0` borrows the live `RtContext` whose heap owns `a` and `b`.
        #[expect(unsafe_code, reason = "canonical Word comparison inside PamOrder")]
        Ok(unsafe { cmp_words_canon(self.0, *a, *b) })
    }
}

#[derive(Clone, Copy)]
struct Join3Cfg {
    policy: Join3Policy,
    left_abs: i64,
    right_abs: i64,
    has_handlers: bool,
    left_semi: bool,
}

const fn dec_region_pol(bits: i64) -> RegionPolicy {
    match bits {
        POL_KEEP => RegionPolicy::Keep,
        POL_ASSERT_EMPTY => RegionPolicy::AssertEmpty,
        _ => RegionPolicy::Drop,
    }
}

impl Join3Cfg {
    const fn decode(flags: i64) -> Self {
        Self {
            policy: Join3Policy {
                left_only: dec_region_pol(flags & 3),
                both: dec_region_pol((flags >> 2) & 3),
                right_only: dec_region_pol((flags >> 4) & 3),
            },
            left_abs: (flags >> 6) & 3,
            right_abs: (flags >> 8) & 3,
            has_handlers: (flags & JOIN3_FLAG_HAS_HANDLERS) != 0,
            left_semi: (flags & JOIN3_FLAG_LEFT_SEMI) != 0,
        }
    }
}

/// Evaluates `PrimOp::Join3` (`(lhs, rhs, flags [, onL, onB, onR]) -> PMap | #assertEmpty`).
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for 3-region binary relational join"
)]
pub(crate) unsafe extern "C" fn zed_jit_join3_owned(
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
        if args.len() != 3 && args.len() != 6 {
            return Word::atom(at.arity_mismatch);
        }
        let cfg = Join3Cfg::decode(args[2].as_int().unwrap_or(0));
        let mut atom_check = vec![args[0], args[1]];
        if cfg.has_handlers && args.len() == 6 {
            atom_check.extend_from_slice(&args[3..6]);
        }
        if let Some(merged) = propagate_borrowed_atoms(c, at, &atom_check) {
            return merged;
        }
        let le = match extract_sorted_kv_res(c, args[0]) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let re = match extract_sorted_kv_res(c, args[1]) {
            Ok(es) => es,
            Err(err) => return conv_err_word(at, err),
        };
        let joined_entries = {
            let ord = HeapWordOrd(c);
            let mut budget_val = pam_budget_from_heap(c);
            let mut budget = budget_val.as_mut();
            let Ok(pam_a) = PamTree::<Word, Word, SizeOnly>::from_sorted_checked_by_budgeted(
                &ord,
                le,
                &mut budget,
            ) else {
                return Word::atom(at.alloc_failed);
            };
            let Ok(pam_b) = PamTree::<Word, Word, SizeOnly>::from_sorted_checked_by_budgeted(
                &ord,
                re,
                &mut budget,
            ) else {
                return Word::atom(at.alloc_failed);
            };
            match join3_entries_by_budgeted(&pam_a, &pam_b, &ord, cfg.policy, &mut budget) {
                Ok(tree) => tree
                    .iter()
                    .map(|(&k, e)| (k, e.clone()))
                    .collect::<Vec<(Word, JoinEntry<Word, Word>)>>(),
                Err(PamError::RegionNotEmpty { region }) => {
                    let _ = canonicalize_region_error_by(&pam_a, &pam_b, &ord, cfg.policy, region);
                    return Word::atom(at.assert_empty);
                }
                Err(_) => return Word::atom(at.alloc_failed),
            }
        };
        let handlers = if cfg.has_handlers && args.len() == 6 {
            Some([args[3], args[4], args[5]])
        } else {
            None
        };
        materialize_join3_entries(c, at, cfg, handlers, &joined_entries)
    }
}

#[expect(
    unsafe_code,
    reason = "materializing Join3 entries with LeftOnly < Both < RightOnly error priority"
)]
unsafe fn materialize_join3_entries(
    c: &mut RtContext,
    at: &AtomTable,
    cfg: Join3Cfg,
    handlers: Option<[Word; 3]>,
    entries: &[(Word, JoinEntry<Word, Word>)],
) -> Word {
    // SAFETY: Caller guarantees every `Word` in `entries` and `handlers` is live in `c.heap`.
    unsafe {
        let mut owned_vals: Vec<Word> = Vec::new();
        let mut pairs: Vec<(Word, Word)> = Vec::with_capacity(entries.len());
        let (mut err_l, mut err_b, mut err_r): (Option<Word>, Option<Word>, Option<Word>) =
            (None, None, None);

        for &(k, ref entry) in entries {
            let built = match *entry {
                JoinEntry::LeftOnly(va) => {
                    build_left_val(c, at, cfg, handlers, k, va).map(|(v, o)| (v, o, 0u8))
                }
                JoinEntry::Both(va, vb) => {
                    build_both_val(c, at, cfg, handlers, k, va, vb).map(|(v, o)| (v, o, 1u8))
                }
                JoinEntry::RightOnly(vb) => {
                    build_right_val(c, at, cfg, handlers, k, vb).map(|(v, o)| (v, o, 2u8))
                }
            };
            let Ok((val, is_owned, region_idx)) = built else {
                release_items(c, &owned_vals);
                return Word::atom(at.alloc_failed);
            };
            if is_owned {
                owned_vals.push(val);
            }
            if handlers.is_some() && user_atom_id_of(c, val).is_some() {
                match region_idx {
                    0 if err_l.is_none() => err_l = Some(val),
                    1 if err_b.is_none() => err_b = Some(val),
                    2 if err_r.is_none() => err_r = Some(val),
                    _ => {}
                }
            } else {
                pairs.push((k, val));
            }
        }
        if let Some(err_w) = err_l.or(err_b).or(err_r) {
            let _ = c.heap.inc_rc(err_w);
            release_items(c, &owned_vals);
            return err_w;
        }
        let out = or_rt_err(at, c.heap.alloc_pmap(&pairs));
        release_items(c, &owned_vals);
        out
    }
}

#[expect(
    unsafe_code,
    reason = "constructing LeftOnly value or calling custom handler"
)]
unsafe fn build_left_val(
    c: &mut RtContext,
    at: &AtomTable,
    cfg: Join3Cfg,
    handlers: Option<[Word; 3]>,
    k: Word,
    va: Word,
) -> Result<(Word, bool), ()> {
    // SAFETY: Caller guarantees `k`, `va`, and handlers are live words in `c.heap`.
    unsafe {
        if let Some(hs) = handlers {
            let h = hs[0];
            let v = if closure_arity(c, h) == Some(2) {
                invoke_closure_borrowed(c, at, h, &[k, va])
            } else {
                invoke_closure_borrowed(c, at, h, &[va])
            };
            return Ok((v, true));
        }
        if cfg.policy.both == RegionPolicy::Keep {
            let abs = abs_word(cfg.right_abs, at);
            return c
                .heap
                .alloc_tuple(&[va, abs])
                .map(|w| (w, true))
                .map_err(|_| ());
        }
        if cfg.policy.right_only == RegionPolicy::Keep && cfg.policy.both == RegionPolicy::Drop {
            return c
                .heap
                .alloc_atom_payload(at.left, va)
                .map(|w| (w, true))
                .map_err(|_| ());
        }
        Ok((va, false))
    }
}

#[expect(
    unsafe_code,
    reason = "constructing Both value or calling custom handler"
)]
unsafe fn build_both_val(
    c: &mut RtContext,
    at: &AtomTable,
    cfg: Join3Cfg,
    handlers: Option<[Word; 3]>,
    k: Word,
    va: Word,
    vb: Word,
) -> Result<(Word, bool), ()> {
    // SAFETY: Caller guarantees `k`, `va`, `vb`, and handlers are live words in `c.heap`.
    unsafe {
        if let Some(hs) = handlers {
            let h = hs[1];
            let v = if closure_arity(c, h) == Some(3) {
                invoke_closure_borrowed(c, at, h, &[k, va, vb])
            } else {
                invoke_closure_borrowed(c, at, h, &[va, vb])
            };
            return Ok((v, true));
        }
        if cfg.left_semi {
            return Ok((va, false));
        }
        c.heap
            .alloc_tuple(&[va, vb])
            .map(|w| (w, true))
            .map_err(|_| ())
    }
}

#[expect(
    unsafe_code,
    reason = "constructing RightOnly value or calling custom handler"
)]
unsafe fn build_right_val(
    c: &mut RtContext,
    at: &AtomTable,
    cfg: Join3Cfg,
    handlers: Option<[Word; 3]>,
    k: Word,
    vb: Word,
) -> Result<(Word, bool), ()> {
    // SAFETY: Caller guarantees `k`, `vb`, and handlers are live words in `c.heap`.
    unsafe {
        if let Some(hs) = handlers {
            let h = hs[2];
            let v = if closure_arity(c, h) == Some(2) {
                invoke_closure_borrowed(c, at, h, &[k, vb])
            } else {
                invoke_closure_borrowed(c, at, h, &[vb])
            };
            return Ok((v, true));
        }
        if cfg.policy.both == RegionPolicy::Keep {
            let abs = abs_word(cfg.left_abs, at);
            return c
                .heap
                .alloc_tuple(&[abs, vb])
                .map(|w| (w, true))
                .map_err(|_| ());
        }
        if cfg.policy.left_only == RegionPolicy::Keep && cfg.policy.both == RegionPolicy::Drop {
            return c
                .heap
                .alloc_atom_payload(at.right, vb)
                .map(|w| (w, true))
                .map_err(|_| ());
        }
        Ok((vb, false))
    }
}

const fn abs_word(abs_tag: i64, at: &AtomTable) -> Word {
    if abs_tag == ABS_NOT_FOUND {
        Word::atom(at.not_found)
    } else {
        Word::atom(at.none)
    }
}

/// Evaluates `PrimOp::JoinDiff` using `RtHeap::pmap_struct_diff` with `O(1)`
/// physical pointer-identity shared-subtree skipping.
#[expect(
    unsafe_code,
    reason = "C-ABI JIT/AOT shim for O(1) shared-subtree persistent diff"
)]
pub(crate) unsafe extern "C" fn zed_jit_join_diff_owned(
    ctx: *mut RtContext,
    atoms: *const AtomTable,
    ot: u64,
    op: u64,
    nt: u64,
    np: u64,
    mt: u64,
    mp: u64,
) -> Word {
    // SAFETY: Caller passes valid `ctx`, `atoms`, and borrowed `old`/`new`/`mode`.
    unsafe {
        let old_w = Word::from_raw_parts(ot, op);
        let new_w = Word::from_raw_parts(nt, np);
        let mode_w = Word::from_raw_parts(mt, mp);
        let (Some(c), at) = (ctx_mut(ctx), atoms_ref(atoms)) else {
            return Word::atom(builtin_atom::TYPE_MISMATCH);
        };
        if let Some(merged) = propagate_borrowed_atoms(c, at, &[old_w, new_w]) {
            return merged;
        }
        let mode = match mode_w.as_int().unwrap_or(0) {
            1 => 1u8,
            2 => 2u8,
            3 => 3u8,
            _ => 0u8,
        };
        let diff_atoms = PMapDiffAtoms {
            mode,
            removed: at.removed,
            changed: at.changed,
            added: at.added,
        };
        let (m_old, old_tmp) = match ensure_pmap(c, old_w) {
            Ok(p) => p,
            Err(err) => return conv_err_word(at, err),
        };
        let (m_new, new_tmp) = match ensure_pmap(c, new_w) {
            Ok(p) => p,
            Err(err) => {
                if old_tmp {
                    let _ = c.heap.dec_rc(m_old);
                }
                return conv_err_word(at, err);
            }
        };
        let out = or_rt_err(at, c.heap.pmap_struct_diff(m_old, m_new, diff_atoms));
        if old_tmp {
            let _ = c.heap.dec_rc(m_old);
        }
        if new_tmp {
            let _ = c.heap.dec_rc(m_new);
        }
        out
    }
}

#[expect(
    unsafe_code,
    reason = "borrowing PMap or converting collection Word to PMap"
)]
unsafe fn ensure_pmap(c: &mut RtContext, w: Word) -> Result<(Word, bool), ConvErr> {
    // SAFETY: Caller guarantees `w` is live in `c.heap`.
    unsafe {
        if matches!(
            c.heap.header(w).map_err(|_| ConvErr::TypeMismatch)?.tag,
            ObjTag::PMap | ObjTag::FlatMap
        ) {
            return Ok((w, false));
        }
        let kvs = extract_sorted_kv_res(c, w)?;
        let m = c.heap.alloc_pmap(&kvs).map_err(ConvErr::Rt)?;
        Ok((m, true))
    }
}
