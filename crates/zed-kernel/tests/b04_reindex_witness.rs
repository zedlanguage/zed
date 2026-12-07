//! Regression tests ensuring `Term::Reindex` never skips `new_key` evaluation
//! solely because `ReindexWitness::Identity` is attached.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, Prim, ReindexWitness, Term, TermArena, Value, eval};
use zed_num::Int;

fn vint(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn reindex_with_identity_witness_still_evaluates_non_var_new_key() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let mut arena = TermArena::new();

    let mut src_map = BTreeMap::new();
    src_map.insert(vint(0), vint(10));
    src_map.insert(vint(1), vint(20));
    let source = arena.alloc(Term::Lit(Value::Family(src_map)));
    let k_var = arena.alloc(Term::Var(k));
    let one = arena.alloc(Term::Lit(vint(1)));
    let k_plus_1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, one],
    });

    let shifted = arena.alloc(Term::Reindex {
        source,
        key_var: k,
        val_var: None,
        new_key: k_plus_1,
        new_val: None,
        witness: ReindexWitness::Identity,
    });
    let mut want_shifted = BTreeMap::new();
    want_shifted.insert(vint(1), vint(10));
    want_shifted.insert(vint(2), vint(20));
    assert_eq!(
        eval(&arena, shifted, &mut BTreeMap::new(), atoms),
        Ok(Value::Family(want_shifted))
    );

    // Negative control: true identity `new_key: Var(k)` preserves keys `0` and `1`.
    let id_reindex = arena.alloc(Term::Reindex {
        source,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: None,
        witness: ReindexWitness::Identity,
    });
    let mut want_id = BTreeMap::new();
    want_id.insert(vint(0), vint(10));
    want_id.insert(vint(1), vint(20));
    assert_eq!(
        eval(&arena, id_reindex, &mut BTreeMap::new(), atoms),
        Ok(Value::Family(want_id))
    );
}
