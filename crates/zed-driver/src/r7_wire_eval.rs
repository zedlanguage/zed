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
    interner: Option<&Interner>,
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
    let perm_sym = interner
        .and_then(|i| i.get("permissionDenied"))
        .unwrap_or(SymId(zed_rt::builtin_atom::PERMISSION_DENIED));
    let out = reg.execute(op, &syms, &rt_args);
    store_val_to_kernel(&out, &syms, atoms, perm_sym)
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

enum StoreToKTask<'a> {
    Enter(&'a RtStoreVal),
    FinishRecord(Vec<SymId>),
}

fn store_val_to_kernel(
    root: &RtStoreVal,
    syms: &StoreSymTable,
    atoms: BuiltinAtoms,
    perm_sym: SymId,
) -> Value {
    let mut work = vec![StoreToKTask::Enter(root)];
    let mut vals: Vec<Value> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            StoreToKTask::Enter(val) => match val {
                RtStoreVal::Int(n) => vals.push(Value::Int(Int::from(*n))),
                RtStoreVal::Bool(b) => vals.push(Value::Bool(*b)),
                RtStoreVal::F64(f) => vals.push(Value::F64(CanonF64::new(*f))),
                RtStoreVal::Str(s) => vals.push(Value::Str(s.clone())),
                RtStoreVal::Bytes(b) => vals.push(Value::Bytes(b.clone())),
                RtStoreVal::Atom(kind) => vals.push(Value::atom(match kind {
                    StoreAtomKind::Ok => SymId(syms.ok_sym),
                    StoreAtomKind::NotFound => atoms.not_found,
                    StoreAtomKind::Collision => atoms.collision,
                    StoreAtomKind::IoError => atoms.io_error,
                    StoreAtomKind::PermissionDenied => perm_sym,
                    StoreAtomKind::ContractMismatch => SymId(syms.contract_mismatch_sym),
                    StoreAtomKind::Invalid => atoms.invalid,
                    StoreAtomKind::NoneAtom => atoms.none,
                })),
                RtStoreVal::Record(fields) => {
                    let keys: Vec<SymId> = fields.iter().map(|(s, _)| SymId(*s)).collect();
                    work.push(StoreToKTask::FinishRecord(keys));
                    for (_, fv) in fields.iter().rev() {
                        work.push(StoreToKTask::Enter(fv));
                    }
                }
            },
            StoreToKTask::FinishRecord(keys) => {
                let start = vals.len().saturating_sub(keys.len());
                let map = keys.into_iter().zip(vals.drain(start..)).collect();
                vals.push(Value::Record(map));
            }
        }
    }
    vals.pop().unwrap_or(Value::Unit)
}

#[cfg(test)]
mod tests {
    use super::*;
    use zed_rt::ZUG1_MAGIC;

    fn tiny_text_zug1(none_sym: u32) -> Vec<u8> {
        let mut b = Vec::new();
        b.extend_from_slice(ZUG1_MAGIC);
        b.push(0); // Text mode
        for sym in [10u32, 11, 12, none_sym] {
            b.extend_from_slice(&sym.to_le_bytes());
        }
        b.extend_from_slice(&1u32.to_le_bytes()); // 1 rule
        b.extend_from_slice(&1u16.to_le_bytes());
        b.push(b'T');
        b.push(2); // Token
        b.push(0);
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&0u16.to_le_bytes());
        b.extend_from_slice(&1u32.to_le_bytes()); // 1 expr
        b.push(0); // Literal "ok"
        b.extend_from_slice(&2u16.to_le_bytes());
        b.extend_from_slice(b"ok");
        b.extend_from_slice(&0u32.to_le_bytes());
        b.extend_from_slice(&0u32.to_le_bytes());
        b
    }

    #[test]
    fn eval_grammar_and_store_cover_all_scalars_nested_records_and_invalid_guards() {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        assert_eq!(
            eval_grammar(0, b"bad", 0, vec![], atoms),
            Value::atom(atoms.invalid)
        );
        let blob = tiny_text_zug1(atoms.none.0);
        assert_eq!(
            eval_grammar(0, &blob, 0, vec![], atoms),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(0, &blob, 0, vec![Value::Bytes(vec![1])], atoms),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(1, &blob, 0, vec![], atoms),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(1, &blob, 0, vec![Value::Unit], atoms),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(2, &blob, 0, vec![Value::Str("a".into())], atoms),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(
                2,
                &blob,
                0,
                vec![Value::Bool(true), Value::Str(",".into())],
                atoms
            ),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(
                2,
                &blob,
                99,
                vec![Value::Str("a".into()), Value::Str(",".into())],
                atoms
            ),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_grammar(9, &blob, 0, vec![], atoms),
            Value::atom(atoms.invalid)
        );

        let prog = decode_zug1(&blob);
        assert!(prog.is_some());
        let rec = RtGrammarVal::Record(vec![
            (1, RtGrammarVal::F64(1.5)),
            (2, RtGrammarVal::Bool(true)),
            (3, RtGrammarVal::NoneAtom),
            (4, RtGrammarVal::Bytes(vec![9])),
            (
                5,
                RtGrammarVal::List(vec![RtGrammarVal::Int(7), RtGrammarVal::Str("x".into())]),
            ),
        ]);
        let kv = grammar_val_to_kernel_iter(&rec, atoms.none.0);
        assert_eq!(kernel_to_grammar_val(&kv, atoms.none.0), Some(rec));
        assert!(kernel_to_grammar_val(&Value::Unit, atoms.none.0).is_none());
        let huge = Value::Int(Int::from(1i128 << 100));
        assert!(kernel_to_grammar_val(&huge, atoms.none.0).is_none());
        assert!(kernel_to_store_val(&huge, atoms.none).is_none());
        assert!(kernel_to_store_scalar(&huge, atoms.none).is_none());
        let mut bad_rec = BTreeMap::new();
        bad_rec.insert(SymId(1), Value::Unit);
        assert!(kernel_to_store_val(&Value::Record(bad_rec), atoms.none).is_none());
        if let Some(p) = &prog {
            assert_eq!(
                grammar_outcome_to_kernel(p, RtGrammarOutcome::Invalid, atoms.invalid),
                Value::atom(atoms.invalid)
            );
        }

        let mut st: Option<Box<dyn Any>> = None;
        assert_eq!(
            eval_store(&mut st, 99, &[], vec![], atoms, None),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_store(&mut st, 1, b"bad", vec![], atoms, None),
            Value::atom(atoms.invalid)
        );
        assert_eq!(
            eval_store(&mut st, 1, &[], vec![Value::Unit], atoms, None),
            Value::atom(atoms.invalid)
        );
        let mut wrong_st: Option<Box<dyn Any>> = Some(Box::new(42u32));
        assert_eq!(
            eval_store(&mut wrong_st, 1, &[], vec![], atoms, None),
            Value::atom(atoms.invalid)
        );

        let syms = StoreSymTable::default();
        let mut inner = BTreeMap::new();
        inner.insert(SymId(1), Value::Int(Int::from(3)));
        inner.insert(SymId(2), Value::Bool(false));
        inner.insert(SymId(3), Value::F64(CanonF64::new(2.5)));
        inner.insert(SymId(4), Value::Str("hi".into()));
        inner.insert(SymId(5), Value::Bytes(vec![1, 2]));
        inner.insert(SymId(6), Value::atom(atoms.none));
        let r_val = kernel_to_store_val(&Value::Record(inner), atoms.none);
        assert!(r_val.is_some());
        if let Some(rv) = r_val {
            assert!(matches!(
                store_val_to_kernel(&rv, &syms, atoms, SymId(11)),
                Value::Record(_)
            ));
        }
        assert!(kernel_to_store_val(&Value::Bool(true), atoms.none).is_some());
        assert!(kernel_to_store_val(&Value::F64(CanonF64::new(1.0)), atoms.none).is_some());
        assert!(kernel_to_store_val(&Value::Bytes(vec![7]), atoms.none).is_some());
        assert!(kernel_to_store_val(&Value::atom(atoms.none), atoms.none).is_some());
        assert!(kernel_to_store_scalar(&Value::Unit, atoms.none).is_none());
        for (kind, expect) in [
            (StoreAtomKind::Ok, SymId(syms.ok_sym)),
            (StoreAtomKind::NotFound, atoms.not_found),
            (StoreAtomKind::Collision, atoms.collision),
            (StoreAtomKind::IoError, atoms.io_error),
            (StoreAtomKind::PermissionDenied, SymId(11)),
            (
                StoreAtomKind::ContractMismatch,
                SymId(syms.contract_mismatch_sym),
            ),
            (StoreAtomKind::Invalid, atoms.invalid),
            (StoreAtomKind::NoneAtom, atoms.none),
        ] {
            assert_eq!(
                store_val_to_kernel(&RtStoreVal::Atom(kind), &syms, atoms, SymId(11)),
                Value::atom(expect)
            );
        }
    }
}
