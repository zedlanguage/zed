//! Pure deterministic execution of [`RtOp`] over [`RtHeap`] and [`OwnedWord`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use crate::heap::RtHeap;
use crate::owned::OwnedWord;
use crate::word::builtin_atom;

use super::model::{ReactiveDagError, RtNodeId, RtOp};

enum IntBinOp {
    Add,
    Sub,
    Mul,
    Div,
    Mod,
}

enum IntCmpOp {
    Lt,
    Le,
    Gt,
    Ge,
}

/// Evaluates `op` on borrowed `args`, returning a freshly owned [`OwnedWord`] on `heap`.
pub(super) fn eval_rt_op(
    heap: &mut RtHeap,
    nid: RtNodeId,
    op: &RtOp,
    args: &[&OwnedWord],
    input_slots: &BTreeMap<u32, OwnedWord>,
) -> Result<OwnedWord, ReactiveDagError> {
    match op {
        RtOp::ConstInt(v) => Ok(OwnedWord::int(*v)),
        RtOp::ConstBool(b) => Ok(OwnedWord::bool(*b)),
        RtOp::ConstAtom(a) => Ok(OwnedWord::atom(*a)),
        RtOp::InputSlot(slot) => eval_input_slot(heap, *slot, input_slots),
        RtOp::StaticLutLookup { table } => {
            expect_arity(nid, 1, args.len())?;
            Ok(eval_lut_lookup(table, args[0]))
        }
        RtOp::Add => eval_checked_bin(nid, IntBinOp::Add, args),
        RtOp::Sub => eval_checked_bin(nid, IntBinOp::Sub, args),
        RtOp::Mul => eval_checked_bin(nid, IntBinOp::Mul, args),
        RtOp::Div => eval_checked_bin(nid, IntBinOp::Div, args),
        RtOp::Mod => eval_checked_bin(nid, IntBinOp::Mod, args),
        RtOp::Neg => eval_int_unary(nid, true, args),
        RtOp::Abs => eval_int_unary(nid, false, args),
        RtOp::Eq => eval_word_eq(heap, nid, true, args),
        RtOp::Ne => eval_word_eq(heap, nid, false, args),
        RtOp::Lt => eval_checked_cmp(nid, IntCmpOp::Lt, args),
        RtOp::Le => eval_checked_cmp(nid, IntCmpOp::Le, args),
        RtOp::Gt => eval_checked_cmp(nid, IntCmpOp::Gt, args),
        RtOp::Ge => eval_checked_cmp(nid, IntCmpOp::Ge, args),
        RtOp::And => eval_bool_bin(nid, true, args),
        RtOp::Or => eval_bool_bin(nid, false, args),
        RtOp::Not => eval_bool_not(nid, args),
        RtOp::Select => eval_select(heap, nid, args),
        RtOp::ThresholdGt(thr) => eval_threshold_gt(nid, *thr, args),
        RtOp::BucketMod(m) => eval_bucket_mod(nid, *m, args),
        RtOp::ExpensiveHashMix { rounds } => eval_hash_mix(nid, *rounds, args),
        RtOp::HeapTupleMake => Ok(heap.alloc_tuple_owned(args)?),
        RtOp::HeapTupleGetScalar(idx) => eval_tuple_get_scalar(heap, nid, *idx, args),
        RtOp::HeapArrayMake => Ok(heap.alloc_array_owned(args)?),
        RtOp::HeapArraySum => eval_array_sum(heap, nid, args),
    }
}

fn eval_input_slot(
    heap: &mut RtHeap,
    slot: u32,
    input_slots: &BTreeMap<u32, OwnedWord>,
) -> Result<OwnedWord, ReactiveDagError> {
    let val = input_slots
        .get(&slot)
        .ok_or(ReactiveDagError::MissingInputSlot { slot })?;
    Ok(heap.retain_owned(val)?)
}

fn eval_word_eq(
    heap: &RtHeap,
    nid: RtNodeId,
    is_eq: bool,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 2, args.len())?;
    let eq = heap.inspect_words_eq(args[0].as_ref(heap)?, args[1].as_ref(heap)?)?;
    Ok(OwnedWord::bool(if is_eq { eq } else { !eq }))
}

fn eval_select(
    heap: &mut RtHeap,
    nid: RtNodeId,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 3, args.len())?;
    let Some(c) = args[0].as_bool() else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    Ok(heap.retain_owned(if c { args[1] } else { args[2] })?)
}

fn eval_bool_not(nid: RtNodeId, args: &[&OwnedWord]) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    Ok(args[0]
        .as_bool()
        .map_or(OwnedWord::atom(builtin_atom::TYPE_MISMATCH), |b| {
            OwnedWord::bool(!b)
        }))
}

fn eval_threshold_gt(
    nid: RtNodeId,
    thr: i64,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    Ok(args[0]
        .as_int()
        .map_or(OwnedWord::atom(builtin_atom::TYPE_MISMATCH), |x| {
            OwnedWord::bool(x > thr)
        }))
}

fn eval_bucket_mod(
    nid: RtNodeId,
    m: i64,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    if m <= 0 {
        return Ok(OwnedWord::atom(builtin_atom::DIV_BY_ZERO));
    }
    Ok(args[0]
        .as_int()
        .map_or(OwnedWord::atom(builtin_atom::TYPE_MISMATCH), |x| {
            OwnedWord::int(x.rem_euclid(m))
        }))
}

const fn expect_arity(nid: RtNodeId, expected: usize, got: usize) -> Result<(), ReactiveDagError> {
    if got == expected {
        Ok(())
    } else {
        Err(ReactiveDagError::ArityMismatch {
            node: nid.0,
            expected,
            got,
        })
    }
}

fn eval_lut_lookup(table: &[i64], idx_word: &OwnedWord) -> OwnedWord {
    let Some(idx) = idx_word.as_int() else {
        return OwnedWord::atom(builtin_atom::TYPE_MISMATCH);
    };
    let Ok(u) = usize::try_from(idx) else {
        return OwnedWord::atom(builtin_atom::OUT_OF_BOUNDS);
    };
    table
        .get(u)
        .copied()
        .map_or(OwnedWord::atom(builtin_atom::OUT_OF_BOUNDS), OwnedWord::int)
}

fn eval_checked_bin(
    nid: RtNodeId,
    op: IntBinOp,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 2, args.len())?;
    let (a, b) = (args[0], args[1]);
    if let Some(atom) = a.as_atom().or_else(|| b.as_atom()) {
        return Ok(OwnedWord::atom(atom));
    }
    let (Some(x), Some(y)) = (a.as_int(), b.as_int()) else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    let out = match op {
        IntBinOp::Add => x
            .checked_add(y)
            .map_or(OwnedWord::atom(builtin_atom::INT_OVERFLOW), OwnedWord::int),
        IntBinOp::Sub => x
            .checked_sub(y)
            .map_or(OwnedWord::atom(builtin_atom::INT_OVERFLOW), OwnedWord::int),
        IntBinOp::Mul => x
            .checked_mul(y)
            .map_or(OwnedWord::atom(builtin_atom::INT_OVERFLOW), OwnedWord::int),
        IntBinOp::Div => {
            if y == 0 {
                OwnedWord::atom(builtin_atom::DIV_BY_ZERO)
            } else {
                x.checked_div_euclid(y)
                    .map_or(OwnedWord::atom(builtin_atom::INT_OVERFLOW), OwnedWord::int)
            }
        }
        IntBinOp::Mod => {
            if y <= 0 {
                OwnedWord::atom(builtin_atom::DIV_BY_ZERO)
            } else {
                OwnedWord::int(x.rem_euclid(y))
            }
        }
    };
    Ok(out)
}

fn eval_int_unary(
    nid: RtNodeId,
    is_neg: bool,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    let a = args[0];
    if let Some(atom) = a.as_atom() {
        return Ok(OwnedWord::atom(atom));
    }
    let Some(x) = a.as_int() else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    let res = if is_neg {
        x.checked_neg()
    } else {
        x.checked_abs()
    };
    Ok(res.map_or(OwnedWord::atom(builtin_atom::INT_OVERFLOW), OwnedWord::int))
}

fn eval_checked_cmp(
    nid: RtNodeId,
    op: IntCmpOp,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 2, args.len())?;
    let (Some(x), Some(y)) = (args[0].as_int(), args[1].as_int()) else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    let res = match op {
        IntCmpOp::Lt => x < y,
        IntCmpOp::Le => x <= y,
        IntCmpOp::Gt => x > y,
        IntCmpOp::Ge => x >= y,
    };
    Ok(OwnedWord::bool(res))
}

fn eval_bool_bin(
    nid: RtNodeId,
    is_and: bool,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 2, args.len())?;
    let (Some(x), Some(y)) = (args[0].as_bool(), args[1].as_bool()) else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    Ok(OwnedWord::bool(if is_and { x && y } else { x || y }))
}

fn eval_hash_mix(
    nid: RtNodeId,
    rounds: u32,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    let Some(x) = args[0].as_int() else {
        return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
    };
    let mut state = x.cast_unsigned() ^ 0x9e37_79b9_7f4a_7c15;
    for _ in 0..rounds.max(1) {
        state = state.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        state ^= state >> 30;
        state = state.wrapping_mul(0x94d0_49bb_1331_11eb);
        state ^= state >> 27;
    }
    Ok(OwnedWord::int(
        (state & 0x7fff_ffff_ffff_ffff).cast_signed(),
    ))
}

fn eval_tuple_get_scalar(
    heap: &RtHeap,
    nid: RtNodeId,
    idx: u32,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    let wref = args[0].as_ref(heap)?;
    let items = heap.inspect_tuple_items(wref)?;
    let Some(&slot) = items.get(idx as usize) else {
        return Ok(OwnedWord::atom(builtin_atom::OUT_OF_BOUNDS));
    };
    Ok(OwnedWord::from_scalar(slot.as_word())?)
}

fn eval_array_sum(
    heap: &RtHeap,
    nid: RtNodeId,
    args: &[&OwnedWord],
) -> Result<OwnedWord, ReactiveDagError> {
    expect_arity(nid, 1, args.len())?;
    let wref = args[0].as_ref(heap)?;
    let items = heap.inspect_array_items(wref)?;
    let mut sum = 0i64;
    for item in items {
        let Some(v) = item.as_int() else {
            return Ok(OwnedWord::atom(builtin_atom::TYPE_MISMATCH));
        };
        let Some(next) = sum.checked_add(v) else {
            return Ok(OwnedWord::atom(builtin_atom::INT_OVERFLOW));
        };
        sum = next;
    }
    Ok(OwnedWord::int(sum))
}
