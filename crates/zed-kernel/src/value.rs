//! Semantic values, integer ranges, closures, and surface ordering/equality.
//!
//! `Value` uses `BTreeMap` for records and materialized families so canonical
//! equality, ordering, and hashing are 100% deterministic across runs.
//! Surface comparison (`surface_eq`, `surface_order`, `surface_min`,
//! `surface_max`) implements IEEE 754-2019 semantics for floats (NaN
//! propagation in `min`/`max`, `-0.0 < 0.0`, IEEE `==` where `NaN != NaN` and
//! `-0.0 == 0.0`) iteratively without recursion.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::SymId;
use zed_num::{CanonF64, Int, Rat};

use crate::error::BuiltinAtoms;
use crate::term::TermId;

/// Compact `Copy` handle for a lazy or demand-driven family inside `FamilyArena`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FamilyId(pub u32);

/// Integer interval range (`a ..`, `a ..< b`, or `a ..= b`).
///
/// Represents both finite intervals and unbounded open ranges `a ..` in O(1)
/// space so demand-driven pipelines never materialize infinite domains.
/// Equality, ordering, and hashing compare normalized extensional domains so
/// `(0..<2) == (0..=1)` and all empty ranges compare equal.
#[derive(Clone, Debug)]
pub struct IntRange {
    /// Inclusive lower bound.
    pub start: Int,
    /// Optional upper bound (`None` denotes an open unbounded range `start ..`).
    pub end: Option<Int>,
    /// Whether `end` is inclusive (`..=`) or exclusive (`..<`).
    pub inclusive: bool,
}

impl IntRange {
    /// Canonical extensional key: `None` for any empty range, `Some((start, last))`
    /// where `last == None` denotes an open range `start..` and `Some(hi)` denotes `[start..=hi]`.
    pub(crate) fn extensional_key(&self) -> Option<(&Int, Option<Int>)> {
        if self.end.is_none() {
            return Some((&self.start, None));
        }
        let last = self.last()?;
        Some((&self.start, Some(last)))
    }

    /// Creates an unbounded open integer range `start ..`.
    #[must_use]
    pub const fn open(start: Int) -> Self {
        Self {
            start,
            end: None,
            inclusive: false,
        }
    }

    /// Creates a half-open integer range `start ..< end`.
    #[must_use]
    pub const fn half_open(start: Int, end: Int) -> Self {
        Self {
            start,
            end: Some(end),
            inclusive: false,
        }
    }

    /// Creates a closed integer range `start ..= end`.
    #[must_use]
    pub const fn closed(start: Int, end: Int) -> Self {
        Self {
            start,
            end: Some(end),
            inclusive: true,
        }
    }

    /// Returns `true` if this range has no upper bound.
    #[must_use]
    pub const fn is_unbounded(&self) -> bool {
        self.end.is_none()
    }

    /// Returns `true` if `key` lies inside this integer range.
    #[must_use]
    pub fn contains_int(&self, key: &Int) -> bool {
        if key < &self.start {
            return false;
        }
        match &self.end {
            None => true,
            Some(end) => {
                if self.inclusive {
                    key <= end
                } else {
                    key < end
                }
            }
        }
    }

    /// Returns the finite cardinality of the range, or `None` if unbounded.
    #[must_use]
    pub fn len(&self) -> Option<Int> {
        let end = self.end.as_ref()?;
        let diff = end.sub(&self.start);
        let raw = if self.inclusive {
            diff.add(&Int::one())
        } else {
            diff
        };
        if raw.is_negative() {
            Some(Int::zero())
        } else {
            Some(raw)
        }
    }

    /// Returns `true` if the range is finite and holds no integers.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.len().is_some_and(|n| n.is_zero())
    }

    /// Returns the `index`-th integer in ascending order, or `None` if past the end.
    #[must_use]
    pub fn nth(&self, index: usize) -> Option<Int> {
        let offset = Int::from(i128::try_from(index).ok()?);
        let candidate = self.start.add(&offset);
        if self.contains_int(&candidate) {
            Some(candidate)
        } else {
            None
        }
    }

    /// Returns the last integer in a finite non-empty range, or `None` if empty or unbounded.
    #[must_use]
    pub fn last(&self) -> Option<Int> {
        let end = self.end.as_ref()?;
        let candidate = if self.inclusive {
            end.clone()
        } else {
            end.sub(&Int::one())
        };
        if self.contains_int(&candidate) {
            Some(candidate)
        } else {
            None
        }
    }
}

/// First-class lexical closure capturing only true free variables of `body`.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Closure {
    /// Formal parameter symbols.
    pub params: Vec<SymId>,
    /// Closure body term handle.
    pub body: TermId,
    /// Captured lexical environment (excluding shadowed `params`).
    pub captures: BTreeMap<SymId, Value>,
}

/// Semantic value in the reference kernel.
///
/// Maps (`Family`) and `Record`s use `BTreeMap` so value ordering and equality
/// are 100% deterministic across runs and platforms.
pub enum Value {
    /// Unit value `()`.
    Unit,
    /// Boolean value.
    Bool(bool),
    /// Exact unbounded integer.
    Int(Int),
    /// Exact canonical rational.
    Rat(Rat),
    /// Canonical-NaN IEEE `f64`.
    F64(CanonF64),
    /// UTF-8 string value.
    Str(String),
    /// Raw byte sequence (`Bytes`).
    Bytes(Vec<u8>),
    /// Named atom (used for both data tags and failure values like `#divByZero`).
    Atom {
        /// Interned atom name.
        name: SymId,
        /// Optional payload values.
        payload: Vec<Value>,
    },
    /// Fixed-arity tuple.
    Tuple(Vec<Value>),
    /// Deterministic named-field record.
    Record(BTreeMap<SymId, Value>),
    /// Multi-level keypath value.
    KeyPath(Vec<Value>),
    /// Integer interval or open range (`a ..`, `a ..< b`, `a ..= b`).
    Range(IntRange),
    /// Canonical sorted, disjoint, non-adjacent union of closed `i64` intervals.
    IntervalSet(Vec<(i64, i64)>),
    /// Extensional finite morphism `K -> V`.
    Family(BTreeMap<Value, Value>),
    /// First-class lexical closure.
    Closure(Closure),
    /// Handle to a demand-driven family inside an active evaluation session.
    Lazy(FamilyId),
    /// Internal kernel sentinel for missing keys below an empty level during `reindex`.
    UnboundKey,
}

impl Value {
    /// Constructs a bare atom with no payload.
    #[must_use]
    pub const fn atom(name: SymId) -> Self {
        Self::Atom {
            name,
            payload: Vec::new(),
        }
    }

    /// Returns `true` if this value is an atom.
    #[must_use]
    pub const fn is_atom(&self) -> bool {
        matches!(self, Self::Atom { .. })
    }

    /// Returns `true` if this value is a family-like value (`Family`, `Range`, or `Lazy`).
    #[must_use]
    pub const fn is_family_like(&self) -> bool {
        matches!(self, Self::Family(_) | Self::Range(_) | Self::Lazy(_))
    }
}

/// Result of comparing two values under surface ordering semantics.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SurfaceOrdering {
    /// Left operand is strictly less than right operand.
    Less,
    /// Operands compare equal under surface order.
    Equal,
    /// Left operand is strictly greater than right operand.
    Greater,
    /// A float component was NaN, making `<`/`<=`/`>`/`>=` false while
    /// `min`/`max` select the NaN-bearing operand.
    UnorderedNan {
        /// Whether the left operand holds NaN at the deciding component.
        left_nan: bool,
        /// Whether the right operand holds NaN at the deciding component.
        right_nan: bool,
    },
}

fn contains_closure(root: &Value) -> bool {
    let mut stack = vec![root];
    while let Some(v) = stack.pop() {
        match v {
            Value::Closure(_) => return true,
            Value::Atom { payload, .. } | Value::Tuple(payload) | Value::KeyPath(payload) => {
                stack.extend(payload);
            }
            Value::Record(xs) => stack.extend(xs.values()),
            Value::Family(xs) => stack.extend(xs.iter().flat_map(|(k, v)| [k, v])),
            _ => {}
        }
    }
    false
}

/// Surface equality (`==`) using IEEE 754 semantics on floats (`-0.0 == 0.0`,
/// `NaN != NaN`), canonical key equality on family domains (`{NaN -> 1} ==
/// {NaN -> 1}` is `true`, `{-0.0 -> 1} == {0.0 -> 1}` is `false`), and `None`
/// when comparing closures (rejected per `design/03-02 §2.3`), iteratively.
#[must_use]
pub fn try_surface_eq(lhs: &Value, rhs: &Value) -> Option<bool> {
    let mut equal = true;
    let mut stack: Vec<(&Value, &Value)> = vec![(lhs, rhs)];
    while let Some((a, b)) = stack.pop() {
        match (a, b) {
            (Value::Closure(_), _) | (_, Value::Closure(_)) => return None,
            (Value::Unit, Value::Unit) | (Value::UnboundKey, Value::UnboundKey) => {}
            (Value::Bool(x), Value::Bool(y)) => equal &= x == y,
            (Value::Int(x), Value::Int(y)) => equal &= x == y,
            (Value::Rat(x), Value::Rat(y)) => equal &= x == y,
            (Value::F64(x), Value::F64(y)) => equal &= x.get() == y.get(),
            (Value::Str(x), Value::Str(y)) => equal &= x == y,
            (Value::Bytes(x), Value::Bytes(y)) => equal &= x == y,
            (Value::Range(x), Value::Range(y)) => equal &= x == y,
            (Value::IntervalSet(x), Value::IntervalSet(y)) => equal &= x == y,
            (Value::Lazy(x), Value::Lazy(y)) => equal &= x == y,
            (
                Value::Atom {
                    name: nx,
                    payload: px,
                },
                Value::Atom {
                    name: ny,
                    payload: py,
                },
            ) if nx == ny && px.len() == py.len() => stack.extend(px.iter().zip(py.iter())),
            (Value::Tuple(xs), Value::Tuple(ys)) | (Value::KeyPath(xs), Value::KeyPath(ys))
                if xs.len() == ys.len() =>
            {
                stack.extend(xs.iter().zip(ys.iter()));
            }
            (Value::Record(xs), Value::Record(ys))
                if xs.len() == ys.len() && xs.keys().eq(ys.keys()) =>
            {
                stack.extend(xs.values().zip(ys.values()));
            }
            (Value::Family(xs), Value::Family(ys))
                if xs.len() == ys.len() && xs.keys().eq(ys.keys()) =>
            {
                if xs.keys().any(contains_closure) {
                    return None;
                }
                stack.extend(xs.values().zip(ys.values()));
            }
            _ => {
                if contains_closure(a) || contains_closure(b) {
                    return None;
                }
                equal = false;
            }
        }
    }
    Some(equal)
}

/// Convenience wrapper around [`try_surface_eq`], returning `false` on closure comparisons.
#[must_use]
pub fn surface_eq(lhs: &Value, rhs: &Value) -> bool {
    try_surface_eq(lhs, rhs).unwrap_or(false)
}

/// Surface order for numeric values, strings, booleans, and equal-length tuples.
///
/// For floats, `-0.0` orders strictly below `+0.0` (IEEE 754-2019 `minimum`/
/// `maximum` / `totalOrder` on non-NaNs), while any NaN yields `UnorderedNan`.
/// Returns `None` when the two values have incompatible kinds for ordering.
#[must_use]
pub fn surface_order(lhs: &Value, rhs: &Value) -> Option<SurfaceOrdering> {
    compare_values(lhs, rhs, true)
}

/// IEEE 754 relational order for `<`, `<=`, `>`, `>=` on scalars and tuples.
///
/// Treats `-0.0 == +0.0` consistently both at top level and inside nested
/// tuples, while any NaN yields `UnorderedNan`.
#[must_use]
pub fn ieee_order(lhs: &Value, rhs: &Value) -> Option<SurfaceOrdering> {
    compare_values(lhs, rhs, false)
}

fn cmp_step(ord: Ordering) -> Option<SurfaceOrdering> {
    match ord {
        Ordering::Less => Some(SurfaceOrdering::Less),
        Ordering::Greater => Some(SurfaceOrdering::Greater),
        Ordering::Equal => None,
    }
}

fn compare_values(lhs: &Value, rhs: &Value, signed_zero_distinct: bool) -> Option<SurfaceOrdering> {
    let mut first_ord: Option<SurfaceOrdering> = None;
    let (mut any_left_nan, mut any_right_nan) = (false, false);
    let mut stack: Vec<(&Value, &Value)> = vec![(lhs, rhs)];
    while let Some((a, b)) = stack.pop() {
        let ord = match (a, b) {
            (Value::Int(x), Value::Int(y)) => cmp_step(x.cmp(y)),
            (Value::Rat(x), Value::Rat(y)) => cmp_step(x.cmp(y)),
            (Value::Bool(x), Value::Bool(y)) => cmp_step(x.cmp(y)),
            (Value::Str(x), Value::Str(y)) => cmp_step(x.cmp(y)),
            (Value::Bytes(x), Value::Bytes(y)) => cmp_step(x.cmp(y)),
            (Value::F64(x), Value::F64(y)) => {
                let (x_nan, y_nan) = (x.get().is_nan(), y.get().is_nan());
                if x_nan || y_nan {
                    any_left_nan |= x_nan;
                    any_right_nan |= y_nan;
                    None
                } else {
                    let o = if signed_zero_distinct {
                        x.cmp(y)
                    } else {
                        x.get().partial_cmp(&y.get()).unwrap_or(Ordering::Equal)
                    };
                    cmp_step(o)
                }
            }
            (Value::Tuple(xs), Value::Tuple(ys)) if xs.len() == ys.len() => {
                stack.extend(xs.iter().zip(ys.iter()).rev());
                None
            }
            _ => return None,
        };
        if first_ord.is_none() {
            first_ord = ord;
        }
    }
    if any_left_nan || any_right_nan {
        return Some(SurfaceOrdering::UnorderedNan {
            left_nan: any_left_nan,
            right_nan: any_right_nan,
        });
    }
    Some(first_ord.unwrap_or(SurfaceOrdering::Equal))
}

/// IEEE 754-2019 `minimum` on numbers and lexicographic numeric tuples.
///
/// Propagates NaN in either operand order and orders `-0.0` below `0.0`.
#[must_use]
pub fn surface_min(lhs: &Value, rhs: &Value) -> Option<Value> {
    surface_extremum(lhs, rhs, true)
}

/// IEEE 754-2019 `maximum` on numbers and lexicographic numeric tuples.
///
/// Propagates NaN in either operand order and orders `-0.0` below `0.0`.
#[must_use]
pub fn surface_max(lhs: &Value, rhs: &Value) -> Option<Value> {
    surface_extremum(lhs, rhs, false)
}

fn surface_extremum(lhs: &Value, rhs: &Value, pick_min: bool) -> Option<Value> {
    if !is_min_max_carrier(lhs) || !is_min_max_carrier(rhs) {
        return None;
    }
    match surface_order(lhs, rhs)? {
        SurfaceOrdering::Less => Some(if pick_min { lhs.clone() } else { rhs.clone() }),
        SurfaceOrdering::Greater => Some(if pick_min { rhs.clone() } else { lhs.clone() }),
        SurfaceOrdering::Equal => Some(lhs.clone()),
        SurfaceOrdering::UnorderedNan {
            left_nan,
            right_nan,
        } => {
            if left_nan && !right_nan {
                Some(lhs.clone())
            } else if right_nan && !left_nan {
                Some(rhs.clone())
            } else if matches!(lhs, Value::F64(_)) {
                Some(Value::F64(CanonF64::new(f64::NAN)))
            } else {
                let pick_lhs = (lhs.cmp(rhs) != Ordering::Greater) == pick_min;
                Some(if pick_lhs { lhs.clone() } else { rhs.clone() })
            }
        }
    }
}

fn is_min_max_carrier(val: &Value) -> bool {
    let mut stack = vec![val];
    while let Some(v) = stack.pop() {
        match v {
            Value::Int(_) | Value::Rat(_) | Value::F64(_) => {}
            Value::Tuple(items) => stack.extend(items),
            _ => return false,
        }
    }
    true
}

/// Propagates a single failing operand unchanged (`design/03-02 §2.6`); when
/// `>= 2` operands fail, flattens `#errs` sets, deduplicates, and wraps `>= 2`
/// distinct atoms into `#errs({a -> a, ...})`.
#[must_use]
pub fn merge_failure_atoms(found: Vec<Value>, atoms: BuiltinAtoms) -> Value {
    let mut work = found;
    if work.len() == 1
        && let Some(only) = work.pop()
    {
        return only;
    }
    let mut set: BTreeMap<Value, Value> = BTreeMap::new();
    while let Some(atom) = work.pop() {
        if let Value::Atom { name, payload } = &atom
            && *name == atoms.errs
            && let [Value::Family(inner)] = payload.as_slice()
            && !inner.is_empty()
            && inner
                .iter()
                .all(|(k, v)| k == v && matches!(k, Value::Atom { .. }))
        {
            work.extend(inner.keys().cloned());
            continue;
        }
        set.insert(atom.clone(), atom);
    }
    if set.len() == 1
        && let Some((single, _)) = set.pop_first()
    {
        return single;
    }
    Value::Atom {
        name: atoms.errs,
        payload: vec![Value::Family(set)],
    }
}
