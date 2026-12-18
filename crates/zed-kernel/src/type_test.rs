//! Iterative reference-kernel evaluator for canonical dynamic type-test
//! descriptors (`ZEDTY\x01\x00\x00`) dispatched through [`Prim::TestIntervalSet`].

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::coll_prims::take_n;
use crate::error::KernelError;
use crate::family::FamilyArena;
use crate::term::Prim;
use crate::type_test_dec::{
    KTypeNode, KTypeSpec, decode_spec, matches_carrier, matches_float_bound, matches_int_bound,
    matches_int_mod, matches_int_set,
};
use crate::value::Value;

pub use crate::type_test_dec::KERNEL_TYPE_TEST_MAGIC;

/// Dispatches `Prim::TestIntervalSet` to either dynamic `ZEDTY\x01\x00\x00`
/// type-test evaluation or canonical `ZEDIS\x01\x00\x00` interval-set testing.
pub(crate) fn eval_test_or_interval_set(
    families: &FamilyArena,
    args: Vec<Value>,
) -> Result<Value, KernelError> {
    let spec_bytes = match args.first() {
        Some(Value::Bytes(raw)) => Some(raw.clone()),
        Some(Value::Lazy(fid)) => families
            .pbytes_root(*fid)
            .map(|r| families.pbytes.to_vec(r)),
        _ => None,
    };
    if let Some(raw) = spec_bytes
        && raw.len() >= KERNEL_TYPE_TEST_MAGIC.len()
        && &raw[..8] == KERNEL_TYPE_TEST_MAGIC
    {
        let [_, target] = take_n::<2>(args, Prim::TestIntervalSet)?;
        return eval_type_test(families, &raw, &target);
    }
    crate::interval_set::eval_test_interval_set(families, args)
}

/// Evaluates a `ZEDTY\x01\x00\x00` binary descriptor against `target`.
pub fn eval_type_test(
    families: &FamilyArena,
    bytes: &[u8],
    target: &Value,
) -> Result<Value, KernelError> {
    let spec = decode_spec(bytes).ok_or(KernelError::TypeMismatch {
        prim: Prim::TestIntervalSet,
    })?;
    let hit = eval_spec_iter(families, &spec, target);
    Ok(Value::Bool(if spec.negated { !hit } else { hit }))
}

enum KVal<'a> {
    Ref(&'a Value),
    Owned(Value),
}

impl KVal<'_> {
    fn as_val(&self) -> &Value {
        match self {
            Self::Ref(v) => v,
            Self::Owned(v) => v,
        }
    }

    fn shallow_clone(&self) -> Self {
        match self {
            Self::Ref(v) => Self::Ref(v),
            Self::Owned(v) => Self::Owned(v.clone()),
        }
    }
}

enum Task<'a> {
    Eval {
        node: usize,
        val: KVal<'a>,
    },
    Not,
    Any {
        node: usize,
        next_idx: usize,
        val: KVal<'a>,
    },
    All {
        node: usize,
        next_idx: usize,
        val: KVal<'a>,
    },
    TupleElems {
        node: usize,
        next_idx: usize,
        items: Vec<Value>,
    },
    RecordFields {
        node: usize,
        next_idx: usize,
        map: BTreeMap<SymId, Value>,
    },
    ArrayElems {
        elem_node: usize,
        next_idx: usize,
        items: Vec<Value>,
    },
}

fn eval_spec_iter(families: &FamilyArena, spec: &KTypeSpec, root_val: &Value) -> bool {
    let mut stack = vec![Task::Eval {
        node: spec.root,
        val: KVal::Ref(root_val),
    }];
    let mut result = false;

    while let Some(task) = stack.pop() {
        match task {
            Task::Eval { node, val } => {
                if let Some(leaf) = step_eval_node(families, spec, node, val, &mut stack) {
                    result = leaf;
                }
            }
            Task::Not => result = !result,
            other => step_continuation(spec, other, &mut result, &mut stack),
        }
    }
    result
}

fn step_continuation<'a>(
    spec: &KTypeSpec,
    task: Task<'a>,
    result: &mut bool,
    stack: &mut Vec<Task<'a>>,
) {
    match task {
        Task::Any {
            node,
            next_idx,
            val,
        } if !*result => {
            if let KTypeNode::Union(items) = &spec.nodes[node]
                && next_idx < items.len()
            {
                let child = items[next_idx];
                stack.push(Task::Any {
                    node,
                    next_idx: next_idx + 1,
                    val: val.shallow_clone(),
                });
                stack.push(Task::Eval { node: child, val });
            } else {
                *result = false;
            }
        }
        Task::All {
            node,
            next_idx,
            val,
        } if *result => {
            if let KTypeNode::Inter(items) = &spec.nodes[node]
                && next_idx < items.len()
            {
                let child = items[next_idx];
                stack.push(Task::All {
                    node,
                    next_idx: next_idx + 1,
                    val: val.shallow_clone(),
                });
                stack.push(Task::Eval { node: child, val });
            } else {
                *result = true;
            }
        }
        other => step_seq_continuation(spec, other, result, stack),
    }
}

fn step_seq_continuation<'a>(
    spec: &KTypeSpec,
    task: Task<'a>,
    result: &mut bool,
    stack: &mut Vec<Task<'a>>,
) {
    match task {
        Task::TupleElems {
            node,
            next_idx,
            items,
        } if *result => {
            if let KTypeNode::Tuple(elem_nodes) = &spec.nodes[node]
                && next_idx < elem_nodes.len()
            {
                let child = elem_nodes[next_idx];
                let elem_val = items[next_idx].clone();
                stack.push(Task::TupleElems {
                    node,
                    next_idx: next_idx + 1,
                    items,
                });
                stack.push(Task::Eval {
                    node: child,
                    val: KVal::Owned(elem_val),
                });
            }
        }
        Task::RecordFields {
            node,
            next_idx,
            map,
        } if *result => {
            if let KTypeNode::Record { fields, .. } = &spec.nodes[node]
                && next_idx < fields.len()
            {
                let (sym_raw, pred_node) = fields[next_idx];
                let Some(fv) = map.get(&SymId(sym_raw)).cloned() else {
                    *result = false;
                    return;
                };
                stack.push(Task::RecordFields {
                    node,
                    next_idx: next_idx + 1,
                    map,
                });
                stack.push(Task::Eval {
                    node: pred_node,
                    val: KVal::Owned(fv),
                });
            }
        }
        Task::ArrayElems {
            elem_node,
            next_idx,
            items,
        } if *result && next_idx < items.len() => {
            let elem_val = items[next_idx].clone();
            stack.push(Task::ArrayElems {
                elem_node,
                next_idx: next_idx + 1,
                items,
            });
            stack.push(Task::Eval {
                node: elem_node,
                val: KVal::Owned(elem_val),
            });
        }
        _ => {}
    }
}

fn step_eval_node<'a>(
    families: &FamilyArena,
    spec: &KTypeSpec,
    node: usize,
    val: KVal<'a>,
    stack: &mut Vec<Task<'a>>,
) -> Option<bool> {
    let v = val.as_val();
    match &spec.nodes[node] {
        KTypeNode::Carrier(code) => Some(matches_carrier(families, *code, v)),
        KTypeNode::BoolLit(b) => Some(matches!(v, Value::Bool(x) if x == b)),
        KTypeNode::IntBound { lo, hi } => Some(matches_int_bound(v, *lo, *hi)),
        KTypeNode::IntMod { modulus, rem } => Some(matches_int_mod(v, *modulus, *rem)),
        KTypeNode::IntSet(ivs) => Some(matches_int_set(v, ivs)),
        KTypeNode::FloatBound {
            lo_bits,
            hi_bits,
            may_nan,
        } => Some(matches_float_bound(v, *lo_bits, *hi_bits, *may_nan)),
        KTypeNode::AtomTag(sym) => Some(matches!(v, Value::Atom { name, .. } if name.0 == *sym)),
        KTypeNode::AtomBare(sym) => {
            Some(matches!(v, Value::Atom { name, payload } if name.0 == *sym && payload.is_empty()))
        }
        KTypeNode::Not(inner) => {
            stack.push(Task::Not);
            stack.push(Task::Eval { node: *inner, val });
            None
        }
        _ => step_eval_compound(families, spec, node, val, stack),
    }
}

fn step_eval_compound<'a>(
    families: &FamilyArena,
    spec: &KTypeSpec,
    node: usize,
    val: KVal<'a>,
    stack: &mut Vec<Task<'a>>,
) -> Option<bool> {
    let v = val.as_val();
    match &spec.nodes[node] {
        KTypeNode::AtomPayload { tag, payload } => {
            let Value::Atom { name, payload: ps } = v else {
                return Some(false);
            };
            if name.0 != *tag || ps.is_empty() {
                return Some(false);
            }
            let inner = if ps.len() == 1 {
                ps[0].clone()
            } else {
                Value::Tuple(ps.clone())
            };
            stack.push(Task::Eval {
                node: *payload,
                val: KVal::Owned(inner),
            });
            None
        }
        KTypeNode::Tuple(elem_nodes) => {
            let Value::Tuple(items) = v else {
                return Some(false);
            };
            if items.len() != elem_nodes.len() {
                return Some(false);
            }
            if elem_nodes.is_empty() {
                return Some(true);
            }
            let first = items[0].clone();
            stack.push(Task::TupleElems {
                node,
                next_idx: 1,
                items: items.clone(),
            });
            stack.push(Task::Eval {
                node: elem_nodes[0],
                val: KVal::Owned(first),
            });
            None
        }
        KTypeNode::Union(items) => {
            let Some(&first) = items.first() else {
                return Some(false);
            };
            stack.push(Task::Any {
                node,
                next_idx: 1,
                val: val.shallow_clone(),
            });
            stack.push(Task::Eval { node: first, val });
            None
        }
        KTypeNode::Inter(items) => {
            let Some(&first) = items.first() else {
                return Some(true);
            };
            stack.push(Task::All {
                node,
                next_idx: 1,
                val: val.shallow_clone(),
            });
            stack.push(Task::Eval { node: first, val });
            None
        }
        _ => step_eval_record_or_array(families, spec, node, v, stack),
    }
}

fn step_eval_record_or_array<'a>(
    families: &FamilyArena,
    spec: &KTypeSpec,
    node: usize,
    v: &Value,
    stack: &mut Vec<Task<'a>>,
) -> Option<bool> {
    match &spec.nodes[node] {
        KTypeNode::Record { fields, open } => {
            let Value::Record(map) = v else {
                return Some(false);
            };
            if (!*open && map.len() != fields.len()) || map.len() < fields.len() {
                return Some(false);
            }
            if fields.iter().any(|&(k, _)| !map.contains_key(&SymId(k))) {
                return Some(false);
            }
            let Some(&(first_k, first_pred)) = fields.first() else {
                return Some(true);
            };
            let Some(first_v) = map.get(&SymId(first_k)).cloned() else {
                return Some(false);
            };
            stack.push(Task::RecordFields {
                node,
                next_idx: 1,
                map: map.clone(),
            });
            stack.push(Task::Eval {
                node: first_pred,
                val: KVal::Owned(first_v),
            });
            None
        }
        KTypeNode::Array(elem_node) => {
            let Value::Lazy(fid) = v else {
                return Some(false);
            };
            let Some(root) = families.pvec_root(*fid) else {
                return Some(false);
            };
            let items = families.pvecs.to_vec(root);
            let Some(first) = items.first().cloned() else {
                return Some(true);
            };
            stack.push(Task::ArrayElems {
                elem_node: *elem_node,
                next_idx: 1,
                items,
            });
            stack.push(Task::Eval {
                node: *elem_node,
                val: KVal::Owned(first),
            });
            None
        }
        _ => Some(false),
    }
}
