//! Iterative `PartialEq`, `Eq`, `PartialOrd`, `Ord`, and `Hash` for [`Value`]
//! and extensional `PartialEq`/`Ord`/`Hash` for [`IntRange`].

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::hash::{Hash, Hasher};

use zed_intern::SymId;

use crate::value::{IntRange, Value};

impl PartialEq for IntRange {
    fn eq(&self, other: &Self) -> bool {
        self.extensional_key() == other.extensional_key()
    }
}

impl Eq for IntRange {}

impl PartialOrd for IntRange {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for IntRange {
    fn cmp(&self, other: &Self) -> Ordering {
        self.extensional_key().cmp(&other.extensional_key())
    }
}

impl Hash for IntRange {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.extensional_key().hash(state);
    }
}

pub(crate) fn value_discriminant(v: &Value) -> u8 {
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

fn cmp_scalar_fast(a: &Value, b: &Value) -> Option<Ordering> {
    let da = value_discriminant(a);
    let db = value_discriminant(b);
    if da != db {
        return Some(da.cmp(&db));
    }
    Some(match (a, b) {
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
        ) if px.is_empty() && py.is_empty() => nx.cmp(ny),
        _ => return None,
    })
}

impl PartialEq for Value {
    fn eq(&self, other: &Self) -> bool {
        if let Some(ord) = cmp_scalar_fast(self, other) {
            return ord == Ordering::Equal;
        }
        self.cmp(other) == Ordering::Equal
    }
}

impl Eq for Value {}

impl PartialOrd for Value {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

enum CmpWork<'a> {
    Vals(&'a Value, &'a Value),
    Syms(SymId, SymId),
    Usize(usize, usize),
}

impl Ord for Value {
    fn cmp(&self, other: &Self) -> Ordering {
        if let Some(ord) = cmp_scalar_fast(self, other) {
            return ord;
        }
        let mut stack = vec![CmpWork::Vals(self, other)];
        while let Some(item) = stack.pop() {
            let ord = match item {
                CmpWork::Syms(a, b) => a.cmp(&b),
                CmpWork::Usize(a, b) => a.cmp(&b),
                CmpWork::Vals(a, b) => cmp_value_step(a, b, &mut stack),
            };
            if ord != Ordering::Equal {
                return ord;
            }
        }
        Ordering::Equal
    }
}

fn cmp_value_step<'a>(a: &'a Value, b: &'a Value, stack: &mut Vec<CmpWork<'a>>) -> Ordering {
    if let Some(ord) = cmp_scalar_fast(a, b) {
        return ord;
    }
    match (a, b) {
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
            let no = nx.cmp(ny);
            if no != Ordering::Equal {
                return no;
            }
            push_slice_cmp(px, py, stack);
            Ordering::Equal
        }
        (Value::Tuple(xs), Value::Tuple(ys)) | (Value::KeyPath(xs), Value::KeyPath(ys)) => {
            push_slice_cmp(xs, ys, stack);
            Ordering::Equal
        }
        (Value::Record(xs), Value::Record(ys)) => {
            push_sym_map_cmp(xs, ys, stack);
            Ordering::Equal
        }
        (Value::Family(xs), Value::Family(ys)) => {
            stack.push(CmpWork::Usize(xs.len(), ys.len()));
            for ((kx, vx), (ky, vy)) in xs.iter().zip(ys.iter()).rev() {
                stack.push(CmpWork::Vals(vx, vy));
                stack.push(CmpWork::Vals(kx, ky));
            }
            Ordering::Equal
        }
        (Value::Closure(cx), Value::Closure(cy)) => {
            let po = cx.params.cmp(&cy.params);
            if po != Ordering::Equal {
                return po;
            }
            let bo = cx.body.cmp(&cy.body);
            if bo != Ordering::Equal {
                return bo;
            }
            push_sym_map_cmp(&cx.captures, &cy.captures, stack);
            Ordering::Equal
        }
        _ => Ordering::Equal,
    }
}

fn push_slice_cmp<'a>(xs: &'a [Value], ys: &'a [Value], stack: &mut Vec<CmpWork<'a>>) {
    stack.push(CmpWork::Usize(xs.len(), ys.len()));
    for (x, y) in xs.iter().zip(ys.iter()).rev() {
        stack.push(CmpWork::Vals(x, y));
    }
}

fn push_sym_map_cmp<'a>(
    xs: &'a BTreeMap<SymId, Value>,
    ys: &'a BTreeMap<SymId, Value>,
    stack: &mut Vec<CmpWork<'a>>,
) {
    stack.push(CmpWork::Usize(xs.len(), ys.len()));
    for ((kx, vx), (ky, vy)) in xs.iter().zip(ys.iter()).rev() {
        stack.push(CmpWork::Vals(vx, vy));
        stack.push(CmpWork::Syms(*kx, *ky));
    }
}

enum HashItem<'a> {
    Val(&'a Value),
    Sym(SymId),
    Usize(usize),
}

fn hash_scalar_fast<H: Hasher>(v: &Value, state: &mut H) -> bool {
    match v {
        Value::Unit | Value::UnboundKey => value_discriminant(v).hash(state),
        Value::Bool(b) => {
            1u8.hash(state);
            b.hash(state);
        }
        Value::Int(n) => {
            2u8.hash(state);
            n.hash(state);
        }
        Value::Rat(r) => {
            3u8.hash(state);
            r.hash(state);
        }
        Value::F64(f) => {
            4u8.hash(state);
            f.hash(state);
        }
        Value::Str(s) => {
            5u8.hash(state);
            s.hash(state);
        }
        Value::Bytes(b) => {
            6u8.hash(state);
            b.hash(state);
        }
        Value::Atom { name, payload } if payload.is_empty() => {
            7u8.hash(state);
            name.hash(state);
            0usize.hash(state);
        }
        Value::Range(r) => {
            11u8.hash(state);
            r.hash(state);
        }
        Value::IntervalSet(ivs) => {
            12u8.hash(state);
            ivs.hash(state);
        }
        Value::Lazy(id) => {
            15u8.hash(state);
            id.hash(state);
        }
        _ => return false,
    }
    true
}

impl Hash for Value {
    fn hash<H: Hasher>(&self, state: &mut H) {
        if hash_scalar_fast(self, state) {
            return;
        }
        let mut stack = vec![HashItem::Val(self)];
        while let Some(item) = stack.pop() {
            match item {
                HashItem::Sym(s) => s.hash(state),
                HashItem::Usize(n) => n.hash(state),
                HashItem::Val(v) => hash_value_step(v, state, &mut stack),
            }
        }
    }
}

fn hash_value_step<'a, H: Hasher>(v: &'a Value, state: &mut H, stack: &mut Vec<HashItem<'a>>) {
    if hash_scalar_fast(v, state) {
        return;
    }
    value_discriminant(v).hash(state);
    match v {
        Value::Atom { name, payload } => {
            name.hash(state);
            payload.len().hash(state);
            for item in payload.iter().rev() {
                stack.push(HashItem::Val(item));
            }
        }
        Value::Tuple(xs) | Value::KeyPath(xs) => {
            xs.len().hash(state);
            for item in xs.iter().rev() {
                stack.push(HashItem::Val(item));
            }
        }
        Value::Record(fields) => {
            fields.len().hash(state);
            for (k, val) in fields.iter().rev() {
                stack.push(HashItem::Val(val));
                stack.push(HashItem::Sym(*k));
            }
        }
        Value::Family(entries) => {
            entries.len().hash(state);
            for (k, val) in entries.iter().rev() {
                stack.push(HashItem::Val(val));
                stack.push(HashItem::Val(k));
            }
        }
        Value::Closure(cl) => {
            cl.params.hash(state);
            cl.body.hash(state);
            stack.push(HashItem::Usize(cl.captures.len()));
            for (k, val) in cl.captures.iter().rev() {
                stack.push(HashItem::Val(val));
                stack.push(HashItem::Sym(*k));
            }
        }
        _ => {}
    }
}
