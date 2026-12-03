//! Extensional family keypath flattening, cutting, insertion, disjoint union,
//! and `O(log n)` interval classification.

use std::collections::BTreeMap;

use crate::error::KernelError;
use crate::value::Value;

/// Returns `true` when `entries` is non-empty and its keys are a contiguous
/// integer interval `[a..= b]` in `O(log n)` time.
#[must_use]
pub fn is_contiguous_int_interval(entries: &BTreeMap<Value, Value>) -> bool {
    let (Some((Value::Int(first), _)), Some((Value::Int(last), _))) =
        (entries.first_key_value(), entries.last_key_value())
    else {
        return false;
    };
    let span = zed_num::Int::from(i128::try_from(entries.len() - 1).unwrap_or(i128::MAX));
    last.sub(first) == span
}

/// Flattens a nested extensional `BTreeMap` into `(keypath, leaf_value)` pairs.
///
/// An outer key pointing to an empty inner `Family({})` emits an early-ending
/// keypath with `Value::UnboundKey` as its leaf value so `reindex` can decide
/// whether to preserve or drop the empty level.
#[must_use]
pub fn flatten_keypaths(map: &BTreeMap<Value, Value>) -> Vec<(Vec<Value>, Value)> {
    let mut out = Vec::new();
    let mut stack: Vec<(Vec<Value>, &BTreeMap<Value, Value>)> = vec![(Vec::new(), map)];
    while let Some((prefix, cur)) = stack.pop() {
        let mut children = Vec::new();
        for (k, v) in cur {
            let mut next_path = prefix.clone();
            next_path.push(k.clone());
            match v {
                Value::Family(inner) if inner.is_empty() => {
                    children.push((next_path, None));
                }
                Value::Family(inner) => {
                    children.push((next_path, Some(inner)));
                }
                leaf => {
                    out.push((next_path, leaf.clone()));
                }
            }
        }
        for (path, maybe_inner) in children.into_iter().rev() {
            match maybe_inner {
                None => out.push((path, Value::UnboundKey)),
                Some(inner) => stack.push((path, inner)),
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    out
}

/// Cuts a keypath at its first `Value::UnboundKey` component.
///
/// Returns `None` when the first component itself is `UnboundKey` (signaling
/// that the early-ending entry should be dropped, as in a transpose).
#[must_use]
pub fn cut_unbound_keypath(mut raw_key: Value) -> Option<(Vec<Value>, bool)> {
    match raw_key {
        Value::UnboundKey => None,
        Value::KeyPath(ref mut parts) => {
            let parts = std::mem::take(parts);
            let mut kept = Vec::with_capacity(parts.len());
            let mut hit_unbound = false;
            for part in parts {
                if matches!(part, Value::UnboundKey) {
                    hit_unbound = true;
                    break;
                }
                kept.push(part);
            }
            if kept.is_empty() {
                None
            } else {
                Some((kept, hit_unbound))
            }
        }
        single => Some((vec![single], false)),
    }
}

/// Inserts a keypath-value pair into a nested extensional `BTreeMap`,
/// returning [`KernelError::KeyCollision`] if a leaf already occupies that
/// keypath or a proper prefix/extension of it.
pub fn insert_keypath(
    root: &mut BTreeMap<Value, Value>,
    path: &[Value],
    leaf: Value,
) -> Result<(), KernelError> {
    let Some((last, parents)) = path.split_last() else {
        return Ok(());
    };
    let mut cur = root;
    for key in parents {
        let entry = cur
            .entry(key.clone())
            .or_insert_with(|| Value::Family(BTreeMap::new()));
        match entry {
            Value::Family(child) => {
                cur = child;
            }
            _ => {
                return Err(KernelError::KeyCollision {
                    key: Value::KeyPath(path.to_vec()),
                });
            }
        }
    }
    if let Some(existing_slot) = cur.get_mut(last) {
        if let (Value::Family(existing), Value::Family(incoming)) = (existing_slot, &leaf)
            && !(existing.is_empty() && incoming.is_empty())
        {
            if !incoming.is_empty() {
                let lhs = std::mem::take(existing);
                let rhs = leaf.into_family().unwrap_or_default();
                *existing = disjoint_union_maps(lhs, rhs)?;
            }
            return Ok(());
        }
        return Err(KernelError::KeyCollision {
            key: if path.len() == 1 {
                last.clone()
            } else {
                Value::KeyPath(path.to_vec())
            },
        });
    }
    cur.insert(last.clone(), leaf);
    Ok(())
}

/// Computes the disjoint keypath union `a ⊎ b` of two extensional families.
///
/// When both operands hold a key `k` whose values are both `Family`, unions
/// their subtrees iteratively using an explicit work stack; otherwise reports
/// a collision.
pub fn disjoint_union_maps(
    lhs: BTreeMap<Value, Value>,
    rhs: BTreeMap<Value, Value>,
) -> Result<BTreeMap<Value, Value>, KernelError> {
    struct MergeFrame {
        parent_key: Option<Value>,
        lhs: BTreeMap<Value, Value>,
        rhs_iter: std::collections::btree_map::IntoIter<Value, Value>,
    }

    let mut stack = vec![MergeFrame {
        parent_key: None,
        lhs,
        rhs_iter: rhs.into_iter(),
    }];

    loop {
        let Some(frame) = stack.last_mut() else {
            return Ok(BTreeMap::new());
        };
        if let Some((k, rv)) = frame.rhs_iter.next() {
            match frame.lhs.remove(&k) {
                None => {
                    frame.lhs.insert(k, rv);
                }
                Some(lv) => match (lv.into_family(), rv.into_family()) {
                    (Ok(lm), Ok(rm)) => {
                        stack.push(MergeFrame {
                            parent_key: Some(k),
                            lhs: lm,
                            rhs_iter: rm.into_iter(),
                        });
                    }
                    _ => return Err(KernelError::KeyCollision { key: k }),
                },
            }
        } else if let Some(done) = stack.pop() {
            match (done.parent_key, stack.last_mut()) {
                (Some(pk), Some(parent)) => {
                    parent.lhs.insert(pk, Value::Family(done.lhs));
                }
                _ => return Ok(done.lhs),
            }
        }
    }
}
