//! Zero-copy canonical-tree reductions over flat unboxed `i64`/`f64` arrays
//! ([`crate::ObjTag::FlatI64`], [`crate::ObjTag::FlatF64`]), dispatched through
//! [`FoldBackend`] so sub-quantum and single-core builds run zero-allocation
//! inline serial leaves without referencing the heartbeat thread pool.

#![forbid(unsafe_code)]

use crate::heap::RtError;
use crate::pam_f64::ExactF64Acc;
use crate::pam_monoid::canon_f64;
use crate::par_fold::{
    F64ReduceOp, NeumaierPair, par_fold_f64_canonical, par_fold_f64_compensated,
    par_fold_f64_exact, reduce_canonical_leaf, try_par_fold_map_scaled, try_reduce_canonical_leaf,
};
use crate::par_fold_rt::{
    ParFoldCfg, decode_f64_op, empty_result_word, par_fold_carrier, par_fold_op, par_fold_policy,
};
use crate::par_fold_rt_ops::{
    ElemKind, FoldBackend, FoldOut, apply_i64_infallible, op_valid_for_kind,
};
use crate::stack::RtContext;
use crate::word::{Word, builtin_atom};

fn validate_flat_cfg(cfg: ParFoldCfg, kind: ElemKind, want_carrier: u8) -> bool {
    (cfg.carrier == par_fold_carrier::AUTO || cfg.carrier == want_carrier)
        && op_valid_for_kind(cfg.op, cfg.policy, kind)
}

fn reduce_flat_i64_serial(slice: &[i64], op: u8) -> FoldOut {
    match op {
        par_fold_op::ADD => {
            // `FlatI64::len <= u32::MAX`, so `|sum| <= 2^32 * 2^63 < 2^95 << i128::MAX`;
            // exact `i128` addition is strictly associative and provably infallible.
            let mut sum = 0_i128;
            for &x in slice {
                sum += i128::from(x);
            }
            FoldOut::Int128(sum)
        }
        par_fold_op::MIN => {
            let mut acc = slice[0];
            for &x in &slice[1..] {
                if x < acc {
                    acc = x;
                }
            }
            FoldOut::Word(Word::int(acc))
        }
        par_fold_op::MAX => {
            let mut acc = slice[0];
            for &x in &slice[1..] {
                if x > acc {
                    acc = x;
                }
            }
            FoldOut::Word(Word::int(acc))
        }
        par_fold_op::BIT_AND => {
            let mut acc = slice[0];
            for &x in &slice[1..] {
                acc &= x;
            }
            FoldOut::Word(Word::int(acc))
        }
        par_fold_op::BIT_OR => {
            let mut acc = slice[0];
            for &x in &slice[1..] {
                acc |= x;
            }
            FoldOut::Word(Word::int(acc))
        }
        par_fold_op::BIT_XOR => {
            let mut acc = slice[0];
            for &x in &slice[1..] {
                acc ^= x;
            }
            FoldOut::Word(Word::int(acc))
        }
        _ => {
            let comb = |a: i64, b: i64| {
                if op == par_fold_op::MUL {
                    a.checked_mul(b).ok_or(())
                } else {
                    Ok(apply_i64_infallible(op, a, b))
                }
            };
            match try_reduce_canonical_leaf(slice, &|&x| Ok(x), &comb) {
                Ok(v) => FoldOut::Word(Word::int(v)),
                Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
            }
        }
    }
}

fn reduce_flat_f64_serial(slice: &[f64], cfg: ParFoldCfg) -> FoldOut {
    let val = match cfg.policy {
        par_fold_policy::COMPENSATED_F64 => reduce_canonical_leaf(
            slice,
            &|&x| NeumaierPair::from_f64(canon_f64(x)),
            &NeumaierPair::combine,
        )
        .finish(),
        par_fold_policy::EXACT_F64 => {
            reduce_canonical_leaf(slice, &|&x| ExactF64Acc::from_f64(canon_f64(x)), &|a, b| {
                a.combine(&b)
            })
            .to_f64()
        }
        _ => {
            let op = decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add);
            reduce_canonical_leaf(slice, &|&x| canon_f64(x), &|a, b| op.apply(a, b))
        }
    };
    FoldOut::Word(Word::f64(val))
}

/// Zero-copy canonical-tree reduction over [`crate::ObjTag::FlatI64`] (`&[i64]`).
pub(crate) fn reduce_flat_i64_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    let slice = ctx.heap.flat_i64_slice_inner(coll)?;
    if slice.is_empty() {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    if !validate_flat_cfg(cfg, ElemKind::Int, par_fold_carrier::INT) {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let workers = ctx.par_fold_workers();
    let op = cfg.op;
    Ok(B::run_flat(
        &mut ctx.par_fold_sched,
        workers,
        slice.len(),
        cfg,
        || reduce_flat_i64_serial(slice, op),
        |sched| {
            sched.scope(|wc| {
                let g = wc.min_grain();
                if op == par_fold_op::ADD {
                    return match try_par_fold_map_scaled(
                        wc,
                        slice,
                        g,
                        1,
                        &|&x| Ok(i128::from(x)),
                        &|a, b| a.checked_add(b).ok_or(()),
                    ) {
                        Ok(v) => FoldOut::Int128(v),
                        Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
                    };
                }
                let comb = |a: i64, b: i64| {
                    if op == par_fold_op::MUL {
                        a.checked_mul(b).ok_or(())
                    } else {
                        Ok(apply_i64_infallible(op, a, b))
                    }
                };
                match try_par_fold_map_scaled(wc, slice, g, 1, &|&x| Ok(x), &comb) {
                    Ok(v) => FoldOut::Word(Word::int(v)),
                    Err(()) => FoldOut::Word(Word::atom(builtin_atom::INT_OVERFLOW)),
                }
            })
        },
    ))
}

/// Zero-copy canonical-tree reduction over [`crate::ObjTag::FlatF64`] (`&[f64]`).
pub(crate) fn reduce_flat_f64_inner<B: FoldBackend>(
    ctx: &mut RtContext,
    coll: Word,
    cfg: ParFoldCfg,
) -> Result<FoldOut, RtError> {
    let slice = ctx.heap.flat_f64_slice_inner(coll)?;
    if slice.is_empty() {
        return Ok(FoldOut::Word(empty_result_word(cfg)));
    }
    if !validate_flat_cfg(cfg, ElemKind::F64, par_fold_carrier::F64) {
        return Ok(FoldOut::Word(Word::atom(cfg.type_err_atom)));
    }
    let workers = ctx.par_fold_workers();
    Ok(B::run_flat(
        &mut ctx.par_fold_sched,
        workers,
        slice.len(),
        cfg,
        || reduce_flat_f64_serial(slice, cfg),
        |sched| {
            let val = match cfg.policy {
                par_fold_policy::COMPENSATED_F64 => par_fold_f64_compensated(sched, slice),
                par_fold_policy::EXACT_F64 => par_fold_f64_exact(sched, slice),
                _ => par_fold_f64_canonical(
                    sched,
                    slice,
                    decode_f64_op(cfg.op).unwrap_or(F64ReduceOp::Add),
                )
                .unwrap_or(-0.0),
            };
            FoldOut::Word(Word::f64(val))
        },
    ))
}

impl crate::heap::RtHeap {
    /// Returns the logical element count of a live flat array.
    pub(crate) fn flat_len_inner(&self, word: Word) -> Result<u64, RtError> {
        Ok(self.flat_view(word)?.len as u64)
    }

    /// Zero-allocation canonical comparison of two same-tag flat arrays (`FlatI64` or `FlatF64`).
    pub(crate) fn flat_cmp_same_ptr(
        &self,
        pa: std::ptr::NonNull<crate::heap::RcHeader>,
        pb: std::ptr::NonNull<crate::heap::RcHeader>,
        tag: crate::heap::ObjTag,
    ) -> std::cmp::Ordering {
        let sa = self.flat_bits_raw(pa, self.header_ref(pa).len as usize);
        let sb = self.flat_bits_raw(pb, self.header_ref(pb).len as usize);
        let is_f64 = tag == crate::heap::ObjTag::FlatF64;
        for (&a, &b) in sa.iter().zip(sb.iter()) {
            let ord = if is_f64 {
                f64::from_bits(a).total_cmp(&f64::from_bits(b))
            } else {
                a.cast_signed().cmp(&b.cast_signed())
            };
            if ord != std::cmp::Ordering::Equal {
                return ord;
            }
        }
        sa.len().cmp(&sb.len())
    }

    /// Returns the element count of any sequence (`FlatI64`, `FlatF64`, `Array`, `PVec`, `PamSeq`).
    #[inline]
    pub(crate) fn array_any_len_inner(&self, word: Word) -> Result<u64, RtError> {
        let hdr = self.header_inner(word)?;
        match hdr.tag {
            crate::heap::ObjTag::FlatI64
            | crate::heap::ObjTag::FlatF64
            | crate::heap::ObjTag::Array => Ok(u64::from(hdr.len)),
            crate::heap::ObjTag::PVecRoot => self.pvec_len_inner(word),
            crate::heap::ObjTag::PamSeq => self.pam_seq_len_inner(word),
            actual => Err(RtError::TagMismatch {
                expected: crate::heap::ObjTag::Array,
                actual,
            }),
        }
    }

    /// Reads element `idx` of any sequence (`FlatI64`, `FlatF64`, `Array`, `PVec`, `PamSeq`).
    #[inline]
    pub(crate) fn array_any_get_inner(&self, word: Word, idx: usize) -> Result<Word, RtError> {
        let (ptr, hdr) = self.live_ptr_and_header(word)?;
        match hdr.tag {
            crate::heap::ObjTag::FlatI64 | crate::heap::ObjTag::FlatF64 => {
                let len = hdr.len as usize;
                let kind = if hdr.tag == crate::heap::ObjTag::FlatI64 {
                    crate::flat_vec::FlatKind::I64
                } else {
                    crate::flat_vec::FlatKind::F64
                };
                self.flat_bits_raw(ptr, len)
                    .get(idx)
                    .map(|&b| kind.word_of(b))
                    .ok_or(RtError::OutOfBounds { index: idx, len })
            }
            crate::heap::ObjTag::Array => self.array_get_inner(word, idx),
            crate::heap::ObjTag::PVecRoot => self.pvec_get_inner(word, idx as u64),
            crate::heap::ObjTag::PamSeq => self.pam_seq_get_inner(word, idx as u64),
            actual => Err(RtError::TagMismatch {
                expected: crate::heap::ObjTag::Array,
                actual,
            }),
        }
    }

    /// Slices `word[start..end)` for `FlatI64`, `FlatF64`, `Array`, or `PVec`.
    pub(crate) fn array_any_slice_inner(
        &mut self,
        word: Word,
        start: usize,
        end: usize,
    ) -> Result<Word, RtError> {
        match self.header_inner(word)?.tag {
            crate::heap::ObjTag::FlatI64 | crate::heap::ObjTag::FlatF64 => {
                self.flat_slice_inner(word, start as u64, end as u64)
            }
            crate::heap::ObjTag::Array => self.array_slice_inner(word, start, end),
            crate::heap::ObjTag::PVecRoot => self.pvec_slice_inner(word, start as u64, end as u64),
            actual => Err(RtError::TagMismatch {
                expected: crate::heap::ObjTag::Array,
                actual,
            }),
        }
    }
}
