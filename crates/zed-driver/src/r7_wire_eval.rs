//! Layer-4 `zed-kernel` evaluator bridges for `R7-03b/user-grammar` (`ZUG1`)
//! and `R7-03b/persist-store` (`ZST1`), executing the exact same `zed-rt`
//! engines as native Cranelift JIT and standalone AOT ELFs for guaranteed
//! bit-exact 4-way differential parity (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use std::any::Any;
use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_kernel::{BuiltinAtoms, Value};
use zed_num::{CanonF64, Int};
use zed_rt::{
    PersistOpCode, PersistStoreRegistry, RtGrammarMode, RtGrammarOutcome, RtGrammarProgram,
    RtGrammarVal, RtStoreVal, StoreAtomKind, StoreSymTable, decode_zug1, rt_grammar_parse_bytes,
    rt_grammar_parse_text, rt_grammar_parse_text_recovering, rt_grammar_serialize_bytes,
    rt_grammar_serialize_text,
};

/// Evaluates a `ZUG1` user-grammar primitive inside `zed-kernel` (`0` = parse,
/// `1` = serialize, `2` = parse_recover).
pub(crate) fn eval_grammar(
    op: u8,
    blob: &[u8],
    rule_idx: u32,
    args: Vec<Value>,
    atoms: BuiltinAtoms,
) -> Value {
    let Some(prog) = decode_zug1(blob) else {
        return Value::atom(atoms.invalid);
    };
    match op {
        0 => {
            let Some(input) = args.into_iter().next() else {
                return Value::atom(atoms.invalid);
            };
            let outcome = match (prog.mode, &input) {
                (RtGrammarMode::Text, Value::Str(s)) => rt_grammar_parse_text(&prog, rule_idx, s),
                (RtGrammarMode::Binary, Value::Bytes(b)) => {
                    rt_grammar_parse_bytes(&prog, rule_idx, b)
                }
                _ => RtGrammarOutcome::Invalid,
            };
            grammar_outcome_to_kernel(&prog, outcome, atoms.invalid)
        }
        1 => {
            let Some(val) = args.into_iter().next() else {
                return Value::atom(atoms.invalid);
            };
            let Some(gval) = kernel_to_grammar_val(&val, prog.none_sym) else {
                return Value::atom(atoms.invalid);
            };
            let outcome = match prog.mode {
                RtGrammarMode::Text => rt_grammar_serialize_text(&prog, rule_idx, &gval),
                RtGrammarMode::Binary => rt_grammar_serialize_bytes(&prog, rule_idx, &gval),
            };
            grammar_outcome_to_kernel(&prog, outcome, atoms.invalid)
        }
        2 => {
            let mut it = args.into_iter();
            let (Some(text_v), Some(delim_v)) = (it.next(), it.next()) else {
                return Value::atom(atoms.invalid);
            };
            let (Value::Str(text), Value::Str(delim)) = (&text_v, &delim_v) else {
                return Value::atom(atoms.invalid);
            };
            let Some(outcomes) = rt_grammar_parse_text_recovering(&prog, rule_idx, text, delim)
            else {
                return Value::atom(atoms.invalid);
            };
            let elems: Vec<Value> = outcomes
                .into_iter()
                .map(|o| grammar_outcome_to_kernel(&prog, o, atoms.invalid))
                .collect();
            Value::Tuple(elems)
        }
        _ => Value::atom(atoms.invalid),
    }
}

fn grammar_outcome_to_kernel(
    prog: &RtGrammarProgram,
    outcome: RtGrammarOutcome,
    invalid: SymId,
) -> Value {
    match outcome {
        RtGrammarOutcome::Ok(v) => grammar_val_to_kernel_iter(&v, prog.none_sym),
        RtGrammarOutcome::SyntaxError(err) => {
            let mut fields = BTreeMap::new();
            fields.insert(SymId(prog.pos_sym), Value::Int(Int::from(err.pos)));
            fields.insert(SymId(prog.expected_sym), Value::Str(err.expected));
            Value::Atom {
                name: SymId(prog.syntax_error_sym),
                payload: vec![Value::Record(fields)],
            }
        }
        RtGrammarOutcome::Invalid => Value::atom(invalid),
    }
}

enum ToKTask<'a> {
    Enter(&'a RtGrammarVal),
    FinishList(usize),
    FinishRecord(Vec<SymId>),
}

fn grammar_val_to_kernel_iter(root: &RtGrammarVal, none_sym: u32) -> Value {
    let mut work = vec![ToKTask::Enter(root)];
    let mut vals: Vec<Value> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            ToKTask::Enter(v) => match v {
                RtGrammarVal::Str(s) => vals.push(Value::Str(s.clone())),
                RtGrammarVal::Bytes(b) => vals.push(Value::Bytes(b.clone())),
                RtGrammarVal::Int(n) => vals.push(Value::Int(Int::from(*n))),
                RtGrammarVal::F64(f) => vals.push(Value::F64(CanonF64::new(*f))),
                RtGrammarVal::Bool(b) => vals.push(Value::Bool(*b)),
                RtGrammarVal::NoneAtom => vals.push(Value::atom(SymId(none_sym))),
                RtGrammarVal::List(items) => {
                    work.push(ToKTask::FinishList(items.len()));
                    for it in items.iter().rev() {
                        work.push(ToKTask::Enter(it));
                    }
                }
                RtGrammarVal::Record(fields) => {
                    let syms: Vec<SymId> = fields.iter().map(|(k, _)| SymId(*k)).collect();
                    work.push(ToKTask::FinishRecord(syms));
                    for (_, fv) in fields.iter().rev() {
                        work.push(ToKTask::Enter(fv));
                    }
                }
            },
            ToKTask::FinishList(len) => {
                let start = vals.len().saturating_sub(len);
                let items: Vec<Value> = vals.drain(start..).collect();
                vals.push(Value::Tuple(items));
            }
            ToKTask::FinishRecord(syms) => {
                let start = vals.len().saturating_sub(syms.len());
                let items: Vec<Value> = vals.drain(start..).collect();
                let map: BTreeMap<SymId, Value> = syms.into_iter().zip(items).collect();
                vals.push(Value::Record(map));
            }
        }
    }
    vals.pop().unwrap_or(Value::Unit)
}

enum FromKTask<'a> {
    Enter(&'a Value),
    FinishList(usize),
    FinishRecord(Vec<u32>),
}

fn kernel_to_grammar_val(root: &Value, none_sym: u32) -> Option<RtGrammarVal> {
    let mut work = vec![FromKTask::Enter(root)];
    let mut vals: Vec<RtGrammarVal> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            FromKTask::Enter(v) => match v {
                Value::Str(s) => vals.push(RtGrammarVal::Str(s.clone())),
                Value::Bytes(b) => vals.push(RtGrammarVal::Bytes(b.clone())),
                Value::Int(n) => vals.push(RtGrammarVal::Int(n.to_i64()?)),
                Value::F64(f) => vals.push(RtGrammarVal::F64(f.get())),
                Value::Bool(b) => vals.push(RtGrammarVal::Bool(*b)),
                Value::Atom { name, payload } if payload.is_empty() && name.0 == none_sym => {
                    vals.push(RtGrammarVal::NoneAtom);
                }
                Value::Tuple(items) => {
                    work.push(FromKTask::FinishList(items.len()));
                    for it in items.iter().rev() {
                        work.push(FromKTask::Enter(it));
                    }
                }
                Value::Record(fields) => {
                    let syms: Vec<u32> = fields.keys().map(|s| s.0).collect();
                    work.push(FromKTask::FinishRecord(syms));
                    for fv in fields.values().rev() {
                        work.push(FromKTask::Enter(fv));
                    }
                }
                _ => return None,
            },
            FromKTask::FinishList(len) => {
                let start = vals.len().saturating_sub(len);
                let items: Vec<RtGrammarVal> = vals.drain(start..).collect();
                vals.push(RtGrammarVal::List(items));
            }
            FromKTask::FinishRecord(syms) => {
                let start = vals.len().saturating_sub(syms.len());
                let items: Vec<RtGrammarVal> = vals.drain(start..).collect();
                let mut fields: Vec<(u32, RtGrammarVal)> = syms.into_iter().zip(items).collect();
                fields.sort_by_key(|(k, _)| *k);
                vals.push(RtGrammarVal::Record(fields));
            }
        }
    }
    vals.pop()
}

/// Evaluates a persistent WAL/snapshot store operation inside a `zed-kernel`
/// session using the exact same [`PersistStoreRegistry`] engine as `zed-rt`.
pub(crate) fn eval_store(
    state: &mut Option<Box<dyn Any>>,
    op_raw: u8,
    sym_blob: &[u8],
    args: Vec<Value>,
    atoms: BuiltinAtoms,
    _interner: Option<&Interner>,
) -> Value {
    let Some(op) = PersistOpCode::from_u8(op_raw) else {
        return Value::atom(atoms.invalid);
    };
    let Some(syms) = StoreSymTable::decode(sym_blob) else {
        return Value::atom(atoms.invalid);
    };
    let mut rt_args = Vec::with_capacity(args.len());
    for a in &args {
        let Some(v) = kernel_to_store_val(a, atoms.none) else {
            return Value::atom(atoms.invalid);
        };
        rt_args.push(v);
    }
    let reg_any = state.get_or_insert_with(|| Box::new(PersistStoreRegistry::new()));
    let Some(reg) = reg_any.downcast_mut::<PersistStoreRegistry>() else {
        return Value::atom(atoms.invalid);
    };
    let out = reg.execute(op, &syms, &rt_args);
    store_val_to_kernel(&out, &syms, atoms)
}

fn kernel_to_store_val(val: &Value, none_sym: SymId) -> Option<RtStoreVal> {
    match val {
        Value::Int(n) => Some(RtStoreVal::Int(n.to_i64()?)),
        Value::Bool(b) => Some(RtStoreVal::Bool(*b)),
        Value::F64(f) => Some(RtStoreVal::F64(f.get())),
        Value::Str(s) => Some(RtStoreVal::Str(s.clone())),
        Value::Bytes(b) => Some(RtStoreVal::Bytes(b.clone())),
        Value::Atom { name, payload } if payload.is_empty() && *name == none_sym => {
            Some(RtStoreVal::Atom(StoreAtomKind::NoneAtom))
        }
        Value::Record(fields) => {
            let mut out = Vec::with_capacity(fields.len());
            for (&sym, fv) in fields {
                out.push((sym.0, kernel_to_store_scalar(fv, none_sym)?));
            }
            out.sort_by_key(|(k, _)| *k);
            Some(RtStoreVal::Record(out))
        }
        _ => None,
    }
}

fn kernel_to_store_scalar(val: &Value, none_sym: SymId) -> Option<RtStoreVal> {
    match val {
        Value::Int(n) => Some(RtStoreVal::Int(n.to_i64()?)),
        Value::Bool(b) => Some(RtStoreVal::Bool(*b)),
        Value::F64(f) => Some(RtStoreVal::F64(f.get())),
        Value::Str(s) => Some(RtStoreVal::Str(s.clone())),
        Value::Bytes(b) => Some(RtStoreVal::Bytes(b.clone())),
        Value::Atom { name, payload } if payload.is_empty() && *name == none_sym => {
            Some(RtStoreVal::Atom(StoreAtomKind::NoneAtom))
        }
        _ => None,
    }
}

fn store_val_to_kernel(val: &RtStoreVal, syms: &StoreSymTable, atoms: BuiltinAtoms) -> Value {
    match val {
        RtStoreVal::Int(n) => Value::Int(Int::from(*n)),
        RtStoreVal::Bool(b) => Value::Bool(*b),
        RtStoreVal::F64(f) => Value::F64(CanonF64::new(*f)),
        RtStoreVal::Str(s) => Value::Str(s.clone()),
        RtStoreVal::Bytes(b) => Value::Bytes(b.clone()),
        RtStoreVal::Atom(kind) => Value::atom(match kind {
            StoreAtomKind::Ok => SymId(syms.ok_sym),
            StoreAtomKind::NotFound => atoms.not_found,
            StoreAtomKind::Collision => atoms.collision,
            StoreAtomKind::IoError => atoms.io_error,
            StoreAtomKind::ContractMismatch => SymId(syms.contract_mismatch_sym),
            StoreAtomKind::Invalid => atoms.invalid,
            StoreAtomKind::NoneAtom => atoms.none,
        }),
        RtStoreVal::Record(fields) => {
            let mut map = BTreeMap::new();
            for (sym, fv) in fields {
                map.insert(SymId(*sym), store_val_to_kernel(fv, syms, atoms));
            }
            Value::Record(map)
        }
    }
}
