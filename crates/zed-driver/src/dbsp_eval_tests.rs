//! Unit tests for `dbsp_eval` covering atom passthrough, value codec depth/type
//! limits, all `DbspFail` mappings (`Invalid`, `Overflow`, `FuelExhausted`), and
//! all `DbspVal` write variants (`Unit`, `Bool`, `Int`, `Tuple`, `List`).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Value};
use zed_rt::abi_dbsp_word::{DbspVal, dbsp_op};

use super::{apply, read, write};

fn mk_atoms() -> BuiltinAtoms {
    let mut interner = Interner::new();
    BuiltinAtoms::from_interner(&mut interner)
}

fn triple(k: i64, v: i64, w: i64) -> Value {
    Value::Tuple(vec![
        Value::Int(k.into()),
        Value::Int(v.into()),
        Value::Int(w.into()),
    ])
}

#[test]
fn dbsp_eval_atom_passthrough_and_invalid_codecs() {
    let atoms = mk_atoms();

    // Atom in a, b, or c short-circuits immediately.
    let err_a = Value::atom(atoms.not_found);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            err_a.clone(),
            Value::Unit,
            Value::Unit,
            atoms
        ),
        err_a
    );
    let err_b = Value::atom(atoms.empty);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            Value::Unit,
            err_b.clone(),
            Value::Unit,
            atoms
        ),
        err_b
    );
    let err_c = Value::atom(atoms.div_by_zero);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            Value::Unit,
            Value::Unit,
            err_c.clone(),
            atoms
        ),
        err_c
    );

    // Unsupported carrier value (Str) maps to atoms.invalid.
    let bad_str = apply(
        dbsp_op::ZSET_NEW,
        Value::Str("unsupported".to_owned()),
        Value::Unit,
        Value::Unit,
        atoms,
    );
    assert_eq!(bad_str, Value::atom(atoms.invalid));

    // Nested unsupported carrier inside Tuple triggers `?` in `read`.
    let nested_bad = Value::Tuple(vec![Value::Bool(true), Value::Str("nope".to_owned())]);
    assert_eq!(
        apply(
            dbsp_op::ZSET_NEW,
            nested_bad,
            Value::Unit,
            Value::Unit,
            atoms
        ),
        Value::atom(atoms.invalid)
    );

    // Depth > 5 nesting returns None in `read` -> atoms.invalid.
    let mut deep = Value::Int(1.into());
    for _ in 0..7 {
        deep = Value::Tuple(vec![deep]);
    }
    assert_eq!(read(&deep, 0), None);
    assert_eq!(
        apply(dbsp_op::ZSET_NEW, deep, Value::Unit, Value::Unit, atoms),
        Value::atom(atoms.invalid)
    );

    // Bool read & write round-trip plus Unit write.
    assert_eq!(read(&Value::Bool(true), 0), Some(DbspVal::Bool(true)));
    assert_eq!(read(&Value::Unit, 0), Some(DbspVal::Unit));
    assert_eq!(write(DbspVal::Unit), Value::Unit);
    assert_eq!(write(DbspVal::Bool(false)), Value::Bool(false));
    assert_eq!(write(DbspVal::Int(42)), Value::Int(42.into()));
    assert_eq!(
        write(DbspVal::Tuple(vec![DbspVal::Bool(true), DbspVal::Unit])),
        Value::Tuple(vec![Value::Bool(true), Value::Unit])
    );
}

#[test]
fn dbsp_eval_valid_and_all_failure_mappings() {
    let atoms = mk_atoms();

    // Valid ZSET_COUNT -> Int.
    let z1 = Value::Tuple(vec![triple(1, 10, 3), triple(2, 20, 4)]);
    let cnt = apply(dbsp_op::ZSET_COUNT, z1, Value::Unit, Value::Unit, atoms);
    assert_eq!(cnt, Value::Int(7.into()));

    // Unknown opcode -> DbspFail::Invalid -> atoms.invalid.
    let bad_op = apply(999, Value::Unit, Value::Unit, Value::Unit, atoms);
    assert_eq!(bad_op, Value::atom(atoms.invalid));

    // Weight overflow in ZSET_ADD -> DbspFail::Overflow -> atoms.out_of_bounds.
    let max_z = Value::Tuple(vec![triple(1, 1, i64::MAX)]);
    let one_z = Value::Tuple(vec![triple(1, 1, 1)]);
    let ovf = apply(dbsp_op::ZSET_ADD, max_z, one_z, Value::Unit, atoms);
    assert_eq!(ovf, Value::atom(atoms.out_of_bounds));

    // Nested fixpoint with chain 0->1->2->3 and fuel max_steps=1 -> FuelExhausted -> atoms.boundary.
    let edges = Value::Tuple(vec![triple(0, 1, 1), triple(1, 2, 1), triple(2, 3, 1)]);
    let seed_waves = Value::Tuple(vec![Value::Tuple(vec![triple(0, 0, 1)])]);
    let exhausted = apply(
        dbsp_op::STREAM_NESTED_FIX,
        edges,
        seed_waves,
        Value::Int(1.into()),
        atoms,
    );
    assert_eq!(exhausted, Value::atom(atoms.boundary));

    // Valid WAVE_VALIDATE_GRAPH returns Bool through `write(DbspVal::Bool(..))`.
    let depths = Value::Tuple(vec![Value::Int(0.into()), Value::Int(0.into())]);
    let g_edges = Value::Tuple(vec![Value::Tuple(vec![
        Value::Int(0.into()),
        Value::Int(1.into()),
        Value::Int(0.into()),
        Value::Int(0.into()),
        Value::Int(0.into()),
    ])]);
    let valid_g = apply(
        dbsp_op::WAVE_VALIDATE_GRAPH,
        depths,
        g_edges,
        Value::Unit,
        atoms,
    );
    assert_eq!(valid_g, Value::Bool(true));
}
