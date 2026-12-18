//! Canonical closed integer interval sets (`Value::IntervalSet`) and static
//! `TestIntervalSet` evaluation for the reference kernel (`design/04-01 §1.2`,
//! `design/05-04 §5c`).

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::coll_prims::{propagate_args, take_n};
use crate::error::{BuiltinAtoms, KernelError};
use crate::family::{FamilyArena, LazyFamilyNode};
use crate::term::Prim;
use crate::value::{IntRange, Value};

/// Magic 8-byte header shared with `zed_zir::interval_set::INTERVAL_SET_SPEC_MAGIC`.
pub const KERNEL_INTERVAL_SET_MAGIC: &[u8; 8] = b"ZEDIS\x01\x00\x00";

/// Normalizes `raw` closed `(lo, hi)` pairs in `O(K log K)` time: drops empty
/// pairs (`lo > hi`), sorts ascending, and merges overlapping or adjacent
/// intervals (`hi_i + 1 >= lo_{i+1}`) without signed overflow.
pub fn coalesce_kernel_intervals(raw: &mut Vec<(i64, i64)>) {
    raw.retain(|&(lo, hi)| lo <= hi);
    if raw.len() <= 1 {
        return;
    }
    raw.sort_unstable();
    let mut write = 0usize;
    for read in 1..raw.len() {
        let cur = raw[read];
        let prev = raw[write];
        if touches_or_overlaps(prev, cur) {
            raw[write] = (prev.0.min(cur.0), prev.1.max(cur.1));
        } else {
            write += 1;
            raw[write] = cur;
        }
    }
    raw.truncate(write + 1);
}

#[inline]
const fn touches_or_overlaps(a: (i64, i64), b: (i64, i64)) -> bool {
    let a_touches_b = a.1 == i64::MAX || a.1.saturating_add(1) >= b.0;
    let b_touches_a = b.1 == i64::MAX || b.1.saturating_add(1) >= a.0;
    a_touches_b && b_touches_a
}

/// Tests whether `x` lies in a sorted disjoint interval slice (`O(log K)`).
#[must_use]
pub fn kernel_intervals_contains(ivs: &[(i64, i64)], x: i64) -> bool {
    if ivs.len() <= 4 {
        return ivs.iter().any(|&(lo, hi)| x >= lo && x <= hi);
    }
    let idx = ivs.partition_point(|&(_, hi)| hi < x);
    ivs.get(idx).is_some_and(|&(lo, hi)| x >= lo && x <= hi)
}

/// Computes the exact integer cardinality across all disjoint intervals.
#[must_use]
pub fn kernel_intervals_total_len(ivs: &[(i64, i64)]) -> Int {
    let mut total: u128 = 0;
    for &(lo, hi) in ivs {
        let span = u128::from(hi.abs_diff(lo)).saturating_add(1);
        total = total.saturating_add(span);
    }
    Int::from(total)
}

/// Computes `a ∪ b` over canonical slices in `O(K_1 + K_2)` merge-pass time.
#[must_use]
pub fn kernel_intervals_union(a: &[(i64, i64)], b: &[(i64, i64)]) -> Vec<(i64, i64)> {
    let mut out: Vec<(i64, i64)> = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() || j < b.len() {
        let next = match (a.get(i), b.get(j)) {
            (Some(&x), Some(&y)) if x.0 <= y.0 => {
                i += 1;
                x
            }
            (Some(_), Some(&y)) => {
                j += 1;
                y
            }
            (Some(&x), None) => {
                i += 1;
                x
            }
            (None, Some(&y)) => {
                j += 1;
                y
            }
            (None, None) => break,
        };
        if let Some(last) = out.last_mut()
            && touches_or_overlaps(*last, next)
        {
            *last = (last.0.min(next.0), last.1.max(next.1));
        } else {
            out.push(next);
        }
    }
    out
}

/// Computes `a ∩ b` over canonical slices in `O(K_1 + K_2)` sweep time.
#[must_use]
pub fn kernel_intervals_intersect(a: &[(i64, i64)], b: &[(i64, i64)]) -> Vec<(i64, i64)> {
    let mut out = Vec::new();
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        let (x, y) = (a[i], b[j]);
        let lo = x.0.max(y.0);
        let hi = x.1.min(y.1);
        if lo <= hi {
            out.push((lo, hi));
        }
        if x.1 < y.1 {
            i += 1;
        } else {
            j += 1;
        }
    }
    out
}

/// Computes `a \ b` over canonical slices in `O(K_1 + K_2)` sweep time.
#[must_use]
pub fn kernel_intervals_diff(a: &[(i64, i64)], b: &[(i64, i64)]) -> Vec<(i64, i64)> {
    let mut out = Vec::with_capacity(a.len());
    let mut j = 0usize;
    for &(orig_lo, orig_hi) in a {
        let mut cur_lo = orig_lo;
        let mut alive = true;
        while j < b.len() && b[j].1 < cur_lo {
            j += 1;
        }
        let mut k = j;
        while k < b.len() && b[k].0 <= orig_hi {
            let cut = b[k];
            if cut.0 > cur_lo {
                out.push((cur_lo, cut.0 - 1));
            }
            if cut.1 >= orig_hi || cut.1 == i64::MAX {
                alive = false;
                break;
            }
            cur_lo = cut.1 + 1;
            k += 1;
        }
        if alive && cur_lo <= orig_hi {
            out.push((cur_lo, orig_hi));
        }
    }
    out
}

/// Evaluates `Prim::TestIntervalSet(spec_bytes, scrut)` identically to native
/// 5-tier codegen: non-`Int` or out-of-`i64` values safely return `negated`.
pub(crate) fn eval_test_interval_set(
    families: &FamilyArena,
    args: Vec<Value>,
) -> Result<Value, KernelError> {
    let [spec_val, scrut] = take_n::<2>(args, Prim::TestIntervalSet)?;
    let raw_buf: Vec<u8>;
    let raw: &[u8] = match &spec_val {
        Value::Bytes(bs) => bs,
        Value::Lazy(fid) => {
            let root = families
                .pbytes_root(*fid)
                .ok_or(KernelError::TypeMismatch {
                    prim: Prim::TestIntervalSet,
                })?;
            raw_buf = families.pbytes.to_vec(root);
            &raw_buf
        }
        _ => {
            return Err(KernelError::TypeMismatch {
                prim: Prim::TestIntervalSet,
            });
        }
    };
    let Some((negated, ivs)) = decode_spec_bytes(raw) else {
        return Err(KernelError::TypeMismatch {
            prim: Prim::TestIntervalSet,
        });
    };
    let in_set = match scrut {
        Value::Int(ref k) => k
            .to_i64()
            .is_some_and(|x| kernel_intervals_contains(&ivs, x)),
        _ => false,
    };
    Ok(Value::Bool(in_set ^ negated))
}

/// Decodes a canonical `ZEDIS\x01\x00\x00` static interval-set specification.
#[must_use]
pub fn decode_spec_bytes(bytes: &[u8]) -> Option<(bool, Vec<(i64, i64)>)> {
    if bytes.len() < 16 || &bytes[..8] != KERNEL_INTERVAL_SET_MAGIC {
        return None;
    }
    let flags = bytes[8];
    if flags > 3 || bytes[9..12] != [0, 0, 0] {
        return None;
    }
    let negated = (flags & 1) != 0;
    let count = u32::from_le_bytes(bytes[12..16].try_into().ok()?) as usize;
    if bytes.len() != 16usize.checked_add(count.checked_mul(16)?)? {
        return None;
    }
    let mut ivs: Vec<(i64, i64)> = Vec::with_capacity(count);
    let mut off = 16usize;
    for _ in 0..count {
        let lo = i64::from_le_bytes(bytes[off..off + 8].try_into().ok()?);
        let hi = i64::from_le_bytes(bytes[off + 8..off + 16].try_into().ok()?);
        if lo > hi {
            return None;
        }
        if let Some(&(_, prev_hi)) = ivs.last()
            && i128::from(lo) <= i128::from(prev_hi) + 1
        {
            return None;
        }
        ivs.push((lo, hi));
        off += 16;
    }
    Some((negated, ivs))
}

/// Evaluates `Prim::IntervalSetMake`: accepts `[]`, `[()]`, `[range]`,
/// `[lo, hi]`, `[array_of_items]`, or flat `[item0, item1, ...]`.
pub(crate) fn eval_interval_set_make(
    families: &FamilyArena,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let prim = Prim::IntervalSetMake;
    if args.is_empty() || matches!(args.as_slice(), [Value::Unit]) {
        return Ok(Value::IntervalSet(Vec::new()));
    }
    if args.len() == 1 {
        let [only] = take_n::<1>(args, prim)?;
        if only.is_atom() {
            return Ok(only);
        }
        let items = match &only {
            Value::Tuple(xs) => xs.clone(),
            Value::Lazy(fid) => {
                if let Some(root) = families.pvec_root(*fid) {
                    families.pvecs.to_vec(root)
                } else if matches!(families.get(*fid), Some(LazyFamilyNode::Range(_))) {
                    vec![only]
                } else {
                    return Err(KernelError::TypeMismatch { prim });
                }
            }
            _ => vec![only],
        };
        return build_interval_set_from_items(families, &items, prim, atoms);
    }
    build_interval_set_from_items(families, &args, prim, atoms)
}

fn is_interval_item(families: &FamilyArena, val: &Value) -> bool {
    match val {
        Value::Int(_) | Value::Range(_) | Value::IntervalSet(_) => true,
        Value::Lazy(fid) => matches!(families.get(*fid), Some(LazyFamilyNode::Range(_))),
        _ => false,
    }
}

fn build_interval_set_from_items(
    families: &FamilyArena,
    items: &[Value],
    prim: Prim,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if items.iter().any(Value::is_atom) {
        let checks: Vec<(&Value, bool)> = items
            .iter()
            .map(|v| (v, is_interval_item(families, v)))
            .collect();
        return propagate_args(prim, &checks, atoms);
    }
    let mut ivs = Vec::with_capacity(items.len());
    for item in items {
        collect_interval_value(families, item, prim, &mut ivs)?;
    }
    coalesce_kernel_intervals(&mut ivs);
    Ok(Value::IntervalSet(ivs))
}

/// Evaluates `Prim::IntervalSetCount(s)` returning `K` in `O(1)`.
pub(crate) fn eval_interval_set_count(args: Vec<Value>) -> Result<Value, KernelError> {
    let prim = Prim::IntervalSetCount;
    let [s] = take_n::<1>(args, prim)?;
    if s.is_atom() {
        return Ok(s);
    }
    let Value::IntervalSet(ref ivs) = s else {
        return Err(KernelError::TypeMismatch { prim });
    };
    let k = i64::try_from(ivs.len()).unwrap_or(i64::MAX);
    Ok(Value::Int(Int::from(k)))
}

/// Evaluates `union`/`intersect`/`diff` when either operand is `IntervalSet` or `Range`.
pub(crate) fn eval_interval_set_binary(
    families: &FamilyArena,
    prim: Prim,
    lhs: Value,
    rhs: Value,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    if lhs.is_atom() || rhs.is_atom() {
        return propagate_args(
            prim,
            &[
                (&lhs, is_interval_item(families, &lhs)),
                (&rhs, is_interval_item(families, &rhs)),
            ],
            atoms,
        );
    }
    let mut a = Vec::new();
    let mut b = Vec::new();
    collect_interval_value(families, &lhs, prim, &mut a)?;
    collect_interval_value(families, &rhs, prim, &mut b)?;
    coalesce_kernel_intervals(&mut a);
    coalesce_kernel_intervals(&mut b);
    let out = match prim {
        Prim::SetUnion => kernel_intervals_union(&a, &b),
        Prim::SetInter => kernel_intervals_intersect(&a, &b),
        _ => kernel_intervals_diff(&a, &b),
    };
    Ok(Value::IntervalSet(out))
}

fn collect_interval_value(
    families: &FamilyArena,
    val: &Value,
    prim: Prim,
    out: &mut Vec<(i64, i64)>,
) -> Result<(), KernelError> {
    match val {
        Value::Int(k) => {
            let x = k.to_i64().ok_or(KernelError::TypeMismatch { prim })?;
            out.push((x, x));
            Ok(())
        }
        Value::IntervalSet(ivs) => {
            out.extend_from_slice(ivs);
            Ok(())
        }
        Value::Range(r) => {
            if let Some(iv) = range_to_closed_i64(r, prim)? {
                out.push(iv);
            }
            Ok(())
        }
        Value::Lazy(fid) => match families.get(*fid) {
            Some(LazyFamilyNode::Range(r)) => {
                if let Some(iv) = range_to_closed_i64(r, prim)? {
                    out.push(iv);
                }
                Ok(())
            }
            _ => Err(KernelError::TypeMismatch { prim }),
        },
        _ => Err(KernelError::TypeMismatch { prim }),
    }
}

fn range_to_closed_i64(r: &IntRange, prim: Prim) -> Result<Option<(i64, i64)>, KernelError> {
    if r.is_unbounded() {
        return Err(KernelError::UnboundedFamily("IntervalSet"));
    }
    let Some(last) = r.last() else {
        return Ok(None);
    };
    let lo = r.start.to_i64().ok_or(KernelError::TypeMismatch { prim })?;
    let hi = last.to_i64().ok_or(KernelError::TypeMismatch { prim })?;
    Ok(if lo <= hi { Some((lo, hi)) } else { None })
}
