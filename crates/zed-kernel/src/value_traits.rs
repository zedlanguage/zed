//! Iterative `Clone` and heap-worklist drop helpers for [`Value`].

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::term::TermId;
use crate::value::{Closure, Value};

fn is_scalar_value(v: &Value) -> bool {
    matches!(
        v,
        Value::Unit
            | Value::Bool(_)
            | Value::Int(_)
            | Value::Rat(_)
            | Value::F64(_)
            | Value::Str(_)
            | Value::Bytes(_)
            | Value::Range(_)
            | Value::Lazy(_)
            | Value::UnboundKey
    )
}

fn clone_scalar(v: &Value) -> Option<Value> {
    Some(match v {
        Value::Unit => Value::Unit,
        Value::Bool(b) => Value::Bool(*b),
        Value::Int(n) => Value::Int(n.clone()),
        Value::Rat(r) => Value::Rat(r.clone()),
        Value::F64(f) => Value::F64(*f),
        Value::Str(s) => Value::Str(s.clone()),
        Value::Bytes(b) => Value::Bytes(b.clone()),
        Value::Range(r) => Value::Range(r.clone()),
        Value::Lazy(id) => Value::Lazy(*id),
        Value::UnboundKey => Value::UnboundKey,
        _ => return None,
    })
}

enum CloneFrame<'a> {
    Atom {
        name: SymId,
        iter: std::slice::Iter<'a, Value>,
        out: Vec<Value>,
    },
    Tuple {
        iter: std::slice::Iter<'a, Value>,
        out: Vec<Value>,
    },
    KeyPath {
        iter: std::slice::Iter<'a, Value>,
        out: Vec<Value>,
    },
    Record {
        iter: std::collections::btree_map::Iter<'a, SymId, Value>,
        cur_key: Option<SymId>,
        out: BTreeMap<SymId, Value>,
    },
    Family {
        iter: std::collections::btree_map::Iter<'a, Value, Value>,
        pending_val: Option<&'a Value>,
        cloned_key: Option<Value>,
        out: Vec<(Value, Value)>,
    },
    Closure {
        params: &'a [SymId],
        body: TermId,
        iter: std::collections::btree_map::Iter<'a, SymId, Value>,
        cur_key: Option<SymId>,
        out: BTreeMap<SymId, Value>,
    },
}

fn enter_clone<'a>(val: &'a Value, stack: &mut Vec<CloneFrame<'a>>) -> Option<Value> {
    if let Some(leaf) = clone_scalar(val) {
        return Some(leaf);
    }
    match val {
        Value::Atom { name, payload } => {
            if payload.is_empty() {
                return Some(Value::atom(*name));
            }
            stack.push(CloneFrame::Atom {
                name: *name,
                iter: payload.iter(),
                out: Vec::with_capacity(payload.len()),
            });
            None
        }
        Value::Tuple(xs) => {
            if xs.is_empty() {
                return Some(Value::Tuple(Vec::new()));
            }
            if xs.iter().all(is_scalar_value) {
                let mut out = Vec::with_capacity(xs.len());
                for x in xs {
                    if let Some(c) = clone_scalar(x) {
                        out.push(c);
                    }
                }
                return Some(Value::Tuple(out));
            }
            stack.push(CloneFrame::Tuple {
                iter: xs.iter(),
                out: Vec::with_capacity(xs.len()),
            });
            None
        }
        Value::KeyPath(xs) => {
            if xs.is_empty() {
                return Some(Value::KeyPath(Vec::new()));
            }
            stack.push(CloneFrame::KeyPath {
                iter: xs.iter(),
                out: Vec::with_capacity(xs.len()),
            });
            None
        }
        other => enter_clone_map(other, stack),
    }
}

fn enter_clone_map<'a>(val: &'a Value, stack: &mut Vec<CloneFrame<'a>>) -> Option<Value> {
    match val {
        Value::Record(fields) => {
            if fields.is_empty() {
                return Some(Value::Record(BTreeMap::new()));
            }
            if fields.values().all(is_scalar_value) {
                return Some(Value::Record(fields.clone()));
            }
            stack.push(CloneFrame::Record {
                iter: fields.iter(),
                cur_key: None,
                out: BTreeMap::new(),
            });
            None
        }
        Value::Family(entries) => {
            if entries.is_empty() {
                return Some(Value::Family(BTreeMap::new()));
            }
            if entries
                .iter()
                .all(|(k, v)| is_scalar_value(k) && is_scalar_value(v))
            {
                return Some(Value::Family(entries.clone()));
            }
            stack.push(CloneFrame::Family {
                iter: entries.iter(),
                pending_val: None,
                cloned_key: None,
                out: Vec::with_capacity(entries.len()),
            });
            None
        }
        Value::Closure(cl) => {
            if cl.captures.is_empty() {
                return Some(Value::Closure(Closure {
                    params: cl.params.clone(),
                    body: cl.body,
                    captures: BTreeMap::new(),
                }));
            }
            stack.push(CloneFrame::Closure {
                params: &cl.params,
                body: cl.body,
                iter: cl.captures.iter(),
                cur_key: None,
                out: BTreeMap::new(),
            });
            None
        }
        _ => None,
    }
}

fn deliver_cloned(stack: &mut [CloneFrame<'_>], val: Value) -> Option<Value> {
    let Some(parent) = stack.last_mut() else {
        return Some(val);
    };
    match parent {
        CloneFrame::Atom { out, .. }
        | CloneFrame::Tuple { out, .. }
        | CloneFrame::KeyPath { out, .. } => out.push(val),
        CloneFrame::Record { cur_key, out, .. } | CloneFrame::Closure { cur_key, out, .. } => {
            if let Some(k) = cur_key.take() {
                out.insert(k, val);
            }
        }
        CloneFrame::Family {
            cloned_key, out, ..
        } => {
            if let Some(k) = cloned_key.take() {
                out.push((k, val));
            } else {
                *cloned_key = Some(val);
            }
        }
    }
    None
}

fn next_clone_child<'a>(frame: &mut CloneFrame<'a>) -> Option<&'a Value> {
    match frame {
        CloneFrame::Atom { iter, .. }
        | CloneFrame::Tuple { iter, .. }
        | CloneFrame::KeyPath { iter, .. } => iter.next(),
        CloneFrame::Record { iter, cur_key, .. } | CloneFrame::Closure { iter, cur_key, .. } => {
            let (k, v) = iter.next()?;
            *cur_key = Some(*k);
            Some(v)
        }
        CloneFrame::Family {
            iter,
            pending_val,
            cloned_key,
            ..
        } => {
            if cloned_key.is_some()
                && let Some(v) = pending_val.take()
            {
                return Some(v);
            }
            let (k, v) = iter.next()?;
            *pending_val = Some(v);
            Some(k)
        }
    }
}

fn finish_clone_frame(frame: CloneFrame<'_>) -> Value {
    match frame {
        CloneFrame::Atom { name, out, .. } => Value::Atom { name, payload: out },
        CloneFrame::Tuple { out, .. } => Value::Tuple(out),
        CloneFrame::KeyPath { out, .. } => Value::KeyPath(out),
        CloneFrame::Record { out, .. } => Value::Record(out),
        CloneFrame::Family { out, .. } => Value::Family(out.into_iter().collect()),
        CloneFrame::Closure {
            params, body, out, ..
        } => Value::Closure(Closure {
            params: params.to_vec(),
            body,
            captures: out,
        }),
    }
}

impl Clone for Value {
    fn clone(&self) -> Self {
        if let Some(leaf) = clone_scalar(self) {
            return leaf;
        }
        let mut stack = Vec::new();
        if let Some(done) = enter_clone(self, &mut stack) {
            return done;
        }
        while !stack.is_empty() {
            let next = stack.last_mut().and_then(next_clone_child);
            if let Some(child) = next {
                if let Some(cloned) = enter_clone(child, &mut stack) {
                    let _ = deliver_cloned(&mut stack, cloned);
                }
            } else if let Some(frame) = stack.pop() {
                let built = finish_clone_frame(frame);
                if let Some(done) = deliver_cloned(&mut stack, built) {
                    return done;
                }
            }
        }
        Value::Unit
    }
}

/// Iteratively dismantles arbitrarily nested [`Value`] containers on the heap
/// so dropping deep compound structures never overflows the OS thread stack.
pub(crate) fn drain_value_children(val: &mut Value, stack: &mut Vec<Value>) {
    match val {
        Value::Atom { payload, .. } | Value::Tuple(payload) | Value::KeyPath(payload) => {
            stack.extend(std::mem::take(payload));
        }
        Value::Record(fields) => {
            stack.extend(std::mem::take(fields).into_values());
        }
        Value::Family(entries) => {
            for (k, v) in std::mem::take(entries) {
                stack.push(k);
                stack.push(v);
            }
        }
        Value::Closure(cl) => {
            stack.extend(std::mem::take(&mut cl.captures).into_values());
        }
        _ => {}
    }
}

impl Value {
    /// Iteratively drops `self` on the heap without OS call-stack recursion.
    pub fn drop_iterative(mut self) {
        let mut stack = Vec::new();
        drain_value_children(&mut self, &mut stack);
        while let Some(mut v) = stack.pop() {
            drain_value_children(&mut v, &mut stack);
        }
    }
}
