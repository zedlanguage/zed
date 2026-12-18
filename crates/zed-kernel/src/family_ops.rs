//! Extensional family keypath flattening, cutting, insertion, disjoint union,
//! and `O(log n)` interval classification.

use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::Int;

use crate::analysis::collect_term_children;
use crate::error::{BuiltinAtoms, KernelError};
use crate::family::DiscardDecision;
use crate::term::{Term, TermArena, TermId};
use crate::value::{Value, merge_failure_atoms};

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

/// Flattens a nested extensional `BTreeMap` into `(keypath, leaf_value)` pairs
/// in `O(total_keys + leaf_path_lengths)` using a single push/pop path buffer.
///
/// An outer key pointing to an empty inner `Family({})` emits an early-ending
/// keypath with `Value::UnboundKey` as its leaf value so `reindex` can decide
/// whether to preserve or drop the empty level.
#[must_use]
pub fn flatten_keypaths(map: &BTreeMap<Value, Value>) -> Vec<(Vec<Value>, Value)> {
    let mut out = Vec::new();
    let mut path: Vec<Value> = Vec::new();
    let mut stack: Vec<std::collections::btree_map::Iter<'_, Value, Value>> = vec![map.iter()];
    while let Some(iter) = stack.last_mut() {
        let Some((k, v)) = iter.next() else {
            stack.pop();
            path.pop();
            continue;
        };
        path.push(k.clone());
        match v {
            Value::Family(inner) if inner.is_empty() => {
                out.push((path.clone(), Value::UnboundKey));
                path.pop();
            }
            Value::Family(inner) => {
                stack.push(inner.iter());
            }
            leaf => {
                out.push((path.clone(), leaf.clone()));
                path.pop();
            }
        }
    }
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

pub(crate) fn retain_sorted_set(
    lm: &mut BTreeMap<Value, Value>,
    rm: &BTreeMap<Value, Value>,
    keep_matches: bool,
) {
    use std::cmp::Ordering;
    let mut rit = rm.keys().peekable();
    lm.retain(|k, _| {
        let mut found = false;
        while let Some(&rk) = rit.peek() {
            match rk.cmp(k) {
                Ordering::Less => {
                    rit.next();
                }
                Ordering::Equal => {
                    rit.next();
                    found = true;
                    break;
                }
                Ordering::Greater => break,
            }
        }
        found == keep_matches
    });
}

pub(crate) fn term_observes_keypath(arena: &TermArena, root: TermId) -> bool {
    let mut stack = vec![root];
    let mut children = Vec::new();
    while let Some(id) = stack.pop() {
        let Some(term) = arena.get(id) else {
            continue;
        };
        if matches!(
            term,
            Term::Port(_)
                | Term::Fam { .. }
                | Term::Reindex { .. }
                | Term::Discard { .. }
                | Term::Fix { .. }
                | Term::Lambda { .. }
                | Term::App { .. }
        ) {
            return true;
        }
        children.clear();
        collect_term_children(term, &mut children);
        stack.extend_from_slice(&children);
    }
    false
}

pub(crate) fn decision_to_value(dec: &DiscardDecision, not_found: SymId) -> Value {
    match dec {
        DiscardDecision::Drop => Value::atom(not_found),
        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => v.clone(),
    }
}

pub(crate) fn check_slice_by_key_atoms(
    coll: &Value,
    rest: &[Value],
    atoms: BuiltinAtoms,
) -> Option<Value> {
    let mut found: Vec<Value> = rest.iter().filter(|v| v.is_atom()).cloned().collect();
    if coll.is_atom() {
        found.insert(0, coll.clone());
    }
    (!found.is_empty()).then(|| merge_failure_atoms(found, atoms))
}

pub(crate) fn indexed_seq_kvs(elems: Vec<Value>) -> Vec<(Value, Value)> {
    elems
        .into_iter()
        .enumerate()
        .map(|(i, v)| {
            let k = Value::Int(Int::from(i64::try_from(i).unwrap_or(i64::MAX)));
            (k, v)
        })
        .collect()
}

pub(crate) fn expand_interval_set_elems(ivs: &[(i64, i64)]) -> Vec<Value> {
    let mut out = Vec::new();
    for &(lo, hi) in ivs {
        for x in lo..=hi {
            out.push(Value::Int(Int::from(x)));
        }
    }
    out
}
