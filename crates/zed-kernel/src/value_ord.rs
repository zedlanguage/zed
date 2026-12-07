//! Interning-order-independent canonical total ordering for kernel [`Value`]s.
//!
//! Compares `Value::Atom` tags and `Value::Record` field names by resolved UTF-8
//! string name via [`Interner`] (instead of numeric `SymId` assignment order),
//! iteratively using an explicit work stack so traversal, `first`/`last`, float
//! folds, and port flush order are 100% deterministic across interners.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;

use crate::value::Value;

enum CmpWork<'a> {
    Val(&'a Value, &'a Value),
    Str(&'a str, &'a str),
    Ord(Ordering),
}

pub(crate) const fn value_variant_rank(v: &Value) -> u8 {
    match v {
        Value::Unit => 0,
        Value::Bool(_) => 1,
        Value::Int(_) => 2,
        Value::Rat(_) => 3,
        Value::F64(_) => 4,
        Value::Str(_) => 5,
        Value::Bytes(_) => 6,
        Value::Atom { .. } => 7,
        Value::Tuple(_) => 8,
        Value::Record(_) => 9,
        Value::KeyPath(_) => 10,
        Value::Range(_) => 11,
        Value::IntervalSet(_) => 12,
        Value::Family(_) => 13,
        Value::Closure(_) => 14,
        Value::Lazy(_) => 15,
        Value::UnboundKey => 16,
    }
}

/// Compares two [`Value`]s in canonical total order independent of [`zed_intern::SymId`]
/// interning order (`design/03-02 §2.3`), iteratively without native recursion.
#[must_use]
pub fn canonical_value_cmp(lhs: &Value, rhs: &Value, interner: &Interner) -> Ordering {
    let mut stack: Vec<CmpWork<'_>> = vec![CmpWork::Val(lhs, rhs)];
    while let Some(item) = stack.pop() {
        let ord = match item {
            CmpWork::Ord(o) => o,
            CmpWork::Str(a, b) => a.cmp(b),
            CmpWork::Val(a, b) => cmp_val_step(a, b, interner, &mut stack),
        };
        if ord != Ordering::Equal {
            return ord;
        }
    }
    Ordering::Equal
}

fn cmp_val_step<'a>(
    a: &'a Value,
    b: &'a Value,
    interner: &'a Interner,
    stack: &mut Vec<CmpWork<'a>>,
) -> Ordering {
    let ra = value_variant_rank(a);
    let rb = value_variant_rank(b);
    if ra != rb {
        return ra.cmp(&rb);
    }
    match (a, b) {
        (Value::Unit, Value::Unit) | (Value::UnboundKey, Value::UnboundKey) => Ordering::Equal,
        (Value::Bool(x), Value::Bool(y)) => x.cmp(y),
        (Value::Int(x), Value::Int(y)) => x.cmp(y),
        (Value::Rat(x), Value::Rat(y)) => x.cmp(y),
        (Value::F64(x), Value::F64(y)) => x.cmp(y),
        (Value::Str(x), Value::Str(y)) => x.cmp(y),
        (Value::Bytes(x), Value::Bytes(y)) => x.cmp(y),
        (Value::Range(x), Value::Range(y)) => x.cmp(y),
        (Value::IntervalSet(x), Value::IntervalSet(y)) => x.cmp(y),
        (Value::Lazy(x), Value::Lazy(y)) => x.cmp(y),
        (
            Value::Atom {
                name: nx,
                payload: px,
            },
            Value::Atom {
                name: ny,
                payload: py,
            },
        ) => {
            let name_ord = interner
                .resolve_or_empty(*nx)
                .cmp(interner.resolve_or_empty(*ny));
            if name_ord != Ordering::Equal {
                return name_ord;
            }
            push_slice_cmp(px, py, stack);
            Ordering::Equal
        }
        (Value::Tuple(xs), Value::Tuple(ys)) | (Value::KeyPath(xs), Value::KeyPath(ys)) => {
            push_slice_cmp(xs, ys, stack);
            Ordering::Equal
        }
        (Value::Record(xs), Value::Record(ys)) => {
            push_sym_map_cmp(xs, ys, interner, stack);
            Ordering::Equal
        }
        (Value::Family(xs), Value::Family(ys)) => {
            push_family_cmp(xs, ys, interner, stack);
            Ordering::Equal
        }
        (Value::Closure(x), Value::Closure(y)) => {
            stack.push(CmpWork::Ord(x.body.cmp(&y.body)));
            push_sym_map_cmp(&x.captures, &y.captures, interner, stack);
            stack.push(CmpWork::Ord(x.params.len().cmp(&y.params.len())));
            for (&px, &py) in x.params.iter().zip(y.params.iter()).rev() {
                stack.push(CmpWork::Str(
                    interner.resolve_or_empty(px),
                    interner.resolve_or_empty(py),
                ));
            }
            Ordering::Equal
        }
        _ => Ordering::Equal,
    }
}

fn push_slice_cmp<'a>(xs: &'a [Value], ys: &'a [Value], stack: &mut Vec<CmpWork<'a>>) {
    stack.push(CmpWork::Ord(xs.len().cmp(&ys.len())));
    for (vx, vy) in xs.iter().zip(ys.iter()).rev() {
        stack.push(CmpWork::Val(vx, vy));
    }
}

fn push_sym_map_cmp<'a>(
    xs: &'a BTreeMap<zed_intern::SymId, Value>,
    ys: &'a BTreeMap<zed_intern::SymId, Value>,
    interner: &'a Interner,
    stack: &mut Vec<CmpWork<'a>>,
) {
    let mut sx: Vec<(&'a str, &'a Value)> = xs
        .iter()
        .map(|(&k, v)| (interner.resolve_or_empty(k), v))
        .collect();
    let mut sy: Vec<(&'a str, &'a Value)> = ys
        .iter()
        .map(|(&k, v)| (interner.resolve_or_empty(k), v))
        .collect();
    sx.sort_unstable_by(|a, b| a.0.cmp(b.0));
    sy.sort_unstable_by(|a, b| a.0.cmp(b.0));
    stack.push(CmpWork::Ord(sx.len().cmp(&sy.len())));
    for ((nx, vx), (ny, vy)) in sx.into_iter().zip(sy).rev() {
        stack.push(CmpWork::Val(vx, vy));
        stack.push(CmpWork::Str(nx, ny));
    }
}

fn push_family_cmp<'a>(
    xs: &'a BTreeMap<Value, Value>,
    ys: &'a BTreeMap<Value, Value>,
    interner: &'a Interner,
    stack: &mut Vec<CmpWork<'a>>,
) {
    let mut ex: Vec<(&'a Value, &'a Value)> = xs.iter().collect();
    let mut ey: Vec<(&'a Value, &'a Value)> = ys.iter().collect();
    if map_has_symbol_key(xs) {
        ex.sort_by(|a, b| canonical_value_cmp(a.0, b.0, interner));
    }
    if map_has_symbol_key(ys) {
        ey.sort_by(|a, b| canonical_value_cmp(a.0, b.0, interner));
    }
    stack.push(CmpWork::Ord(ex.len().cmp(&ey.len())));
    for ((kx, vx), (ky, vy)) in ex.into_iter().zip(ey).rev() {
        stack.push(CmpWork::Val(vx, vy));
        stack.push(CmpWork::Val(kx, ky));
    }
}

/// Returns `true` if `val` contains any [`zed_intern::SymId`]-bearing variant
/// whose ordering may differ between interners.
#[must_use]
pub(crate) fn value_has_symbol(val: &Value) -> bool {
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        match cur {
            Value::Atom { .. } | Value::Record(_) | Value::Closure(_) => return true,
            Value::Tuple(items) | Value::KeyPath(items) => stack.extend(items.iter()),
            Value::Family(entries) => {
                for (k, v) in entries {
                    stack.push(k);
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

/// Returns `true` if any key of `entries` contains a symbol whose canonical
/// string order may differ from numeric [`zed_intern::SymId`] order.
#[must_use]
pub(crate) fn map_has_symbol_key(entries: &BTreeMap<Value, Value>) -> bool {
    let Some(last_k) = entries.keys().next_back() else {
        return false;
    };
    if value_variant_rank(last_k) < 7 {
        return false;
    }
    entries.keys().any(value_has_symbol)
}

/// Returns the first `(key, value)` of `entries` in canonical order (`O(1)` when
/// the minimum key precedes `Atom` or no `Interner` is attached).
#[must_use]
pub(crate) fn canonical_first_entry<'a>(
    entries: &'a BTreeMap<Value, Value>,
    interner: Option<&Interner>,
) -> Option<(&'a Value, &'a Value)> {
    let first = entries.iter().next()?;
    let Some(int) = interner else {
        return Some(first);
    };
    if value_variant_rank(first.0) < 7 || !map_has_symbol_key(entries) {
        return Some(first);
    }
    entries
        .iter()
        .min_by(|a, b| canonical_value_cmp(a.0, b.0, int))
}

/// Returns the last `(key, value)` of `entries` in canonical order (`O(1)` when
/// all keys precede `Atom` or no `Interner` is attached).
#[must_use]
pub(crate) fn canonical_last_entry<'a>(
    entries: &'a BTreeMap<Value, Value>,
    interner: Option<&Interner>,
) -> Option<(&'a Value, &'a Value)> {
    let last = entries.iter().next_back()?;
    let Some(int) = interner else {
        return Some(last);
    };
    if value_variant_rank(last.0) < 7 || !map_has_symbol_key(entries) {
        return Some(last);
    }
    entries
        .iter()
        .max_by(|a, b| canonical_value_cmp(a.0, b.0, int))
}

/// Iteratively checks whether `val` contains any nested [`Value::Lazy`] handle.
#[must_use]
pub(crate) fn value_has_lazy(val: &Value) -> bool {
    let mut stack = vec![val];
    while let Some(cur) = stack.pop() {
        match cur {
            Value::Lazy(_) => return true,
            Value::Tuple(xs) | Value::KeyPath(xs) => stack.extend(xs.iter()),
            Value::Atom { payload, .. } => stack.extend(payload.iter()),
            Value::Record(fs) => stack.extend(fs.values()),
            Value::Family(m) => {
                for (k, v) in m {
                    stack.push(k);
                    stack.push(v);
                }
            }
            _ => {}
        }
    }
    false
}

/// Returns `true` if any key or value in `entries` contains a nested [`Value::Lazy`].
#[must_use]
pub(crate) fn map_has_lazy(entries: &BTreeMap<Value, Value>) -> bool {
    entries
        .iter()
        .any(|(k, v)| value_has_lazy(k) || value_has_lazy(v))
}

/// Clones `entries` into a `Vec` ordered strictly by [`canonical_value_cmp`].
#[must_use]
pub(crate) fn canonical_sorted_entries(
    entries: &BTreeMap<Value, Value>,
    interner: &Interner,
) -> Vec<(Value, Value)> {
    let mut out: Vec<(Value, Value)> = entries
        .iter()
        .map(|(k, v)| (k.clone(), v.clone()))
        .collect();
    out.sort_by(|a, b| canonical_value_cmp(&a.0, &b.0, interner));
    out
}

/// Compares two [`crate::port::PortEntry`] records in interning-order-independent canonical order.
#[must_use]
pub(crate) fn cmp_port_entry(
    a: &crate::port::PortEntry,
    b: &crate::port::PortEntry,
    interner: &Interner,
) -> Ordering {
    for (x, y) in a.keypath.iter().zip(b.keypath.iter()) {
        let o = canonical_value_cmp(x, y, interner);
        if o != Ordering::Equal {
            return o;
        }
    }
    let len_o = a.keypath.len().cmp(&b.keypath.len());
    if len_o != Ordering::Equal {
        return len_o;
    }
    let key_o = match (&a.key, &b.key) {
        (None, None) => Ordering::Equal,
        (None, Some(_)) => Ordering::Less,
        (Some(_), None) => Ordering::Greater,
        (Some(ka), Some(kb)) => canonical_value_cmp(ka, kb, interner),
    };
    if key_o != Ordering::Equal {
        return key_o;
    }
    canonical_value_cmp(&a.value, &b.value, interner)
}
