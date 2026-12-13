//! Binary decoder and flat node arena for `ZEDTY\x01\x00\x00` dynamic type-test
//! descriptors inside `zed-kernel`.

#![forbid(unsafe_code)]

use std::cmp::Ordering;

use zed_num::Int;

use crate::family::{FamilyArena, LazyFamilyNode};
use crate::interval_set::kernel_intervals_contains;
use crate::value::Value;

/// Shared 8-byte wire magic matching `zed_zir::type_test::TYPE_TEST_SPEC_MAGIC`.
pub const KERNEL_TYPE_TEST_MAGIC: &[u8; 8] = b"ZEDTY\x01\x00\x00";

pub(crate) struct KTypeSpec {
    pub(crate) negated: bool,
    pub(crate) root: usize,
    pub(crate) nodes: Vec<KTypeNode>,
}

pub(crate) enum KTypeNode {
    Carrier(u8),
    BoolLit(bool),
    IntBound {
        lo: Option<i64>,
        hi: Option<i64>,
    },
    IntMod {
        modulus: i64,
        rem: i64,
    },
    IntSet(Vec<(i64, i64)>),
    FloatBound {
        lo_bits: Option<u64>,
        hi_bits: Option<u64>,
        may_nan: bool,
    },
    AtomTag(u32),
    AtomBare(u32),
    AtomPayload {
        tag: u32,
        payload: usize,
    },
    Tuple(Vec<usize>),
    Record {
        fields: Vec<(u32, usize)>,
        open: bool,
    },
    Array(usize),
    Union(Vec<usize>),
    Inter(Vec<usize>),
    Not(usize),
}

pub(crate) fn decode_spec(bytes: &[u8]) -> Option<KTypeSpec> {
    if bytes.len() < 17 || &bytes[..8] != KERNEL_TYPE_TEST_MAGIC {
        return None;
    }
    let negated = (bytes[8] & 1) != 0;
    let root = u32::from_le_bytes(bytes[9..13].try_into().ok()?) as usize;
    let count = u32::from_le_bytes(bytes[13..17].try_into().ok()?) as usize;
    if count == 0 || root >= count || bytes.len().saturating_sub(17) < count.checked_mul(2)? {
        return None;
    }
    let mut cur = 17usize;
    let mut nodes = Vec::with_capacity(count);
    for _ in 0..count {
        nodes.push(decode_node(bytes, &mut cur, count)?);
    }
    if cur != bytes.len() || !is_acyclic_type_dag(&nodes, root) {
        return None;
    }
    Some(KTypeSpec {
        negated,
        root,
        nodes,
    })
}

fn visit_type_child(child: usize, color: &[u8], stack: &mut Vec<(usize, bool)>) -> bool {
    if color[child] == 1 {
        return false;
    }
    if color[child] == 0 {
        stack.push((child, false));
    }
    true
}

fn is_acyclic_type_dag(nodes: &[KTypeNode], root: usize) -> bool {
    // Iterative 3-color DFS (0 = unvisited, 1 = active, 2 = done) over `root`'s reachable DAG.
    let mut color = vec![0u8; nodes.len()];
    let mut stack: Vec<(usize, bool)> = vec![(root, false)];
    while let Some((idx, finish)) = stack.pop() {
        if finish {
            color[idx] = 2;
            continue;
        }
        if color[idx] == 2 {
            continue;
        }
        color[idx] = 1;
        stack.push((idx, true));
        let ok = match &nodes[idx] {
            KTypeNode::AtomPayload { payload: child, .. }
            | KTypeNode::Array(child)
            | KTypeNode::Not(child) => visit_type_child(*child, &color, &mut stack),
            KTypeNode::Tuple(children)
            | KTypeNode::Union(children)
            | KTypeNode::Inter(children) => children
                .iter()
                .all(|&c| visit_type_child(c, &color, &mut stack)),
            KTypeNode::Record { fields, .. } => fields
                .iter()
                .all(|&(_, c)| visit_type_child(c, &color, &mut stack)),
            KTypeNode::Carrier(_)
            | KTypeNode::BoolLit(_)
            | KTypeNode::IntBound { .. }
            | KTypeNode::IntMod { .. }
            | KTypeNode::IntSet(_)
            | KTypeNode::FloatBound { .. }
            | KTypeNode::AtomTag(_)
            | KTypeNode::AtomBare(_) => true,
        };
        if !ok {
            return false;
        }
    }
    true
}

fn read_u8(b: &[u8], c: &mut usize) -> Option<u8> {
    let v = *b.get(*c)?;
    *c += 1;
    Some(v)
}

fn read_u32(b: &[u8], c: &mut usize) -> Option<u32> {
    let e = c.checked_add(4)?;
    let a: [u8; 4] = b.get(*c..e)?.try_into().ok()?;
    *c = e;
    Some(u32::from_le_bytes(a))
}

fn read_i64(b: &[u8], c: &mut usize) -> Option<i64> {
    let e = c.checked_add(8)?;
    let a: [u8; 8] = b.get(*c..e)?.try_into().ok()?;
    *c = e;
    Some(i64::from_le_bytes(a))
}

fn read_u64(b: &[u8], c: &mut usize) -> Option<u64> {
    let e = c.checked_add(8)?;
    let a: [u8; 8] = b.get(*c..e)?.try_into().ok()?;
    *c = e;
    Some(u64::from_le_bytes(a))
}

fn read_idx(b: &[u8], c: &mut usize, count: usize) -> Option<usize> {
    let idx = read_u32(b, c)? as usize;
    (idx < count).then_some(idx)
}

fn read_idx_list(b: &[u8], c: &mut usize, count: usize) -> Option<Vec<usize>> {
    let len = read_u32(b, c)? as usize;
    if b.len().saturating_sub(*c) < len.checked_mul(4)? {
        return None;
    }
    let mut out = Vec::with_capacity(len);
    for _ in 0..len {
        out.push(read_idx(b, c, count)?);
    }
    Some(out)
}

fn decode_node(b: &[u8], c: &mut usize, count: usize) -> Option<KTypeNode> {
    match read_u8(b, c)? {
        0 => Some(KTypeNode::Carrier(read_u8(b, c)?)),
        1 => Some(KTypeNode::BoolLit(read_u8(b, c)? != 0)),
        2 => {
            let f = read_u8(b, c)?;
            let lo = read_i64(b, c)?;
            let hi = read_i64(b, c)?;
            Some(KTypeNode::IntBound {
                lo: ((f & 1) != 0).then_some(lo),
                hi: ((f & 2) != 0).then_some(hi),
            })
        }
        3 => {
            let modulus = read_i64(b, c)?;
            let rem = read_i64(b, c)?;
            (modulus > 0 && rem >= 0 && rem < modulus).then_some(KTypeNode::IntMod { modulus, rem })
        }
        4 => decode_int_set(b, c),
        5 => {
            let f = read_u8(b, c)?;
            let lo = read_u64(b, c)?;
            let hi = read_u64(b, c)?;
            Some(KTypeNode::FloatBound {
                lo_bits: ((f & 1) != 0).then_some(lo),
                hi_bits: ((f & 2) != 0).then_some(hi),
                may_nan: (f & 4) != 0,
            })
        }
        6 => Some(KTypeNode::AtomTag(read_u32(b, c)?)),
        7 => Some(KTypeNode::AtomBare(read_u32(b, c)?)),
        8 => Some(KTypeNode::AtomPayload {
            tag: read_u32(b, c)?,
            payload: read_idx(b, c, count)?,
        }),
        9 => Some(KTypeNode::Tuple(read_idx_list(b, c, count)?)),
        10 => decode_record(b, c, count),
        11 => Some(KTypeNode::Array(read_idx(b, c, count)?)),
        12 => Some(KTypeNode::Union(read_idx_list(b, c, count)?)),
        13 => Some(KTypeNode::Inter(read_idx_list(b, c, count)?)),
        14 => Some(KTypeNode::Not(read_idx(b, c, count)?)),
        _ => None,
    }
}

fn decode_int_set(b: &[u8], c: &mut usize) -> Option<KTypeNode> {
    let len = read_u32(b, c)? as usize;
    if b.len().saturating_sub(*c) < len.checked_mul(16)? {
        return None;
    }
    let mut ivs: Vec<(i64, i64)> = Vec::with_capacity(len);
    for _ in 0..len {
        let lo = read_i64(b, c)?;
        let hi = read_i64(b, c)?;
        if lo > hi {
            return None;
        }
        if let Some(&(_, prev_hi)) = ivs.last()
            && i128::from(lo) <= i128::from(prev_hi) + 1
        {
            return None;
        }
        ivs.push((lo, hi));
    }
    Some(KTypeNode::IntSet(ivs))
}

fn decode_record(b: &[u8], c: &mut usize, count: usize) -> Option<KTypeNode> {
    let open = read_u8(b, c)? != 0;
    let len = read_u32(b, c)? as usize;
    if b.len().saturating_sub(*c) < len.checked_mul(8)? {
        return None;
    }
    let mut fields = Vec::with_capacity(len);
    let mut seen = std::collections::BTreeSet::new();
    for _ in 0..len {
        let k = read_u32(b, c)?;
        if !seen.insert(k) {
            return None;
        }
        let p = read_idx(b, c, count)?;
        fields.push((k, p));
    }
    Some(KTypeNode::Record { fields, open })
}

pub(crate) fn matches_carrier(families: &FamilyArena, code: u8, val: &Value) -> bool {
    match code {
        0 => matches!(val, Value::Unit),
        1 => matches!(val, Value::Bool(_)),
        2 => matches!(val, Value::Int(_)),
        3 => matches!(val, Value::Rat(_)),
        4 => matches!(val, Value::F64(_)),
        5 => matches!(val, Value::Str(_)),
        6 => {
            matches!(val, Value::Bytes(_))
                || matches!(val, Value::Lazy(fid) if families.pbytes_root(*fid).is_some())
        }
        7 => matches!(val, Value::Lazy(fid) if families.pvec_root(*fid).is_some()),
        8 => is_set_like_value(families, val),
        9 => is_map_like_value(families, val),
        10 => {
            matches!(val, Value::Range(_))
                || matches!(val, Value::Lazy(fid) if matches!(families.get(*fid), Some(LazyFamilyNode::Range(_))))
        }
        11 => matches!(val, Value::IntervalSet(_)),
        12 => matches!(val, Value::Record(_)),
        13 => matches!(val, Value::Tuple(_)),
        14 => matches!(val, Value::Closure(_)),
        15 => matches!(val, Value::Atom { .. }),
        16 => true,
        _ => false,
    }
}

fn is_map_like_value(families: &FamilyArena, val: &Value) -> bool {
    match val {
        Value::Family(_) => true,
        Value::Lazy(fid) => matches!(
            families.get(*fid),
            Some(
                LazyFamilyNode::PMap { .. }
                    | LazyFamilyNode::Concrete { .. }
                    | LazyFamilyNode::Fam { .. }
                    | LazyFamilyNode::Map { .. }
                    | LazyFamilyNode::Reindex { .. }
                    | LazyFamilyNode::Discard { .. }
                    | LazyFamilyNode::Take { .. }
                    | LazyFamilyNode::Drop { .. }
                    | LazyFamilyNode::Slice { .. }
            )
        ),
        _ => false,
    }
}

fn is_set_like_value(families: &FamilyArena, val: &Value) -> bool {
    match val {
        Value::Family(m) => m.iter().all(|(k, v)| k == v),
        Value::Lazy(fid) => match families.get(*fid) {
            Some(LazyFamilyNode::PMap { root }) => families
                .pmaps
                .to_entries(*root)
                .into_iter()
                .all(|(k, v)| k == v),
            Some(LazyFamilyNode::Concrete { entries, .. }) => entries.iter().all(|(k, v)| k == v),
            _ => false,
        },
        _ => false,
    }
}

pub(crate) fn matches_int_bound(val: &Value, lo: Option<i64>, hi: Option<i64>) -> bool {
    let Value::Int(n) = val else {
        return false;
    };
    if let Some(l) = lo
        && *n < Int::from(l)
    {
        return false;
    }
    if let Some(h) = hi
        && *n > Int::from(h)
    {
        return false;
    }
    true
}

pub(crate) fn matches_int_mod(val: &Value, modulus: i64, rem: i64) -> bool {
    let Value::Int(n) = val else {
        return false;
    };
    modulus > 0
        && n.rem_positive(&Int::from(modulus))
            .is_ok_and(|r| r == Int::from(rem))
}

pub(crate) fn matches_int_set(val: &Value, ivs: &[(i64, i64)]) -> bool {
    let Value::Int(n) = val else {
        return false;
    };
    n.to_i64()
        .is_some_and(|x| kernel_intervals_contains(ivs, x))
}

pub(crate) fn matches_float_bound(
    val: &Value,
    lo_bits: Option<u64>,
    hi_bits: Option<u64>,
    may_nan: bool,
) -> bool {
    let Value::F64(f) = val else {
        return false;
    };
    let x = f.get();
    if x.is_nan() {
        return may_nan;
    }
    if let Some(lb) = lo_bits
        && x.total_cmp(&f64::from_bits(lb)) == Ordering::Less
    {
        return false;
    }
    if let Some(hb) = hi_bits
        && x.total_cmp(&f64::from_bits(hb)) == Ordering::Greater
    {
        return false;
    }
    true
}
