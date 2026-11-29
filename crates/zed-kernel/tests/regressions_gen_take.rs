//! Regression tests for `Gen` guard-atom bubbling across derived family
//! consumers and `Take`/`Slice` referential transparency on out-of-range keys.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, GuardPos, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn gen_guard_atom_bubbles_through_all_derived_consumers() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let s = interner.intern("s");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let x = interner.intern("x");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let neg1 = int_lit(&mut arena, -1);
    let s_var = arena.alloc(Term::Var(s));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let x_var = arena.alloc(Term::Var(x));
    let err_inv = arena.alloc(Term::Lit(Value::atom(atoms.invalid)));
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let id_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: x_var,
    });
    let g_atom = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: err_inv,
        guard_pos: GuardPos::Before,
    });

    let v_plus1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_var, one],
    });
    let ten = int_lit(&mut arena, 10);
    let k_plus10 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, ten],
    });
    let g_map = arena.alloc(Term::Reindex {
        source: g_atom,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(v_plus1),
        witness: ReindexWitness::Identity,
    });
    let g_where = arena.alloc(Term::Discard {
        source: g_atom,
        key_var: k,
        val_var: v,
        pred: b_true,
        mode: DiscardMode::Shallow,
    });
    let g_reidx = arena.alloc(Term::Reindex {
        source: g_atom,
        key_var: k,
        val_var: None,
        new_key: k_plus10,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let g_take2 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![g_atom, two],
    });
    let g_slice = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![g_atom, zero, two],
    });
    let g_count = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![g_atom],
    });
    let g_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![g_atom],
    });
    let g_ord = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![g_atom],
    });
    let g_group = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![g_atom, id_lam],
    });
    let other_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let g_union = arena.alloc(Term::Prim {
        prim: Prim::Union,
        args: vec![g_atom, other_fam],
    });
    let g_drop1 = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![g_atom, one],
    });
    let in_g = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, g_atom],
    });
    let in_g_drop1 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, g_drop1],
    });
    for term in [
        g_atom, g_map, g_where, g_reidx, g_take2, g_slice, g_count, g_last, g_ord, g_group,
        g_union, in_g, in_g_drop1,
    ] {
        assert_eq!(
            eval(&arena, term, &mut env, atoms),
            Ok(Value::atom(atoms.invalid))
        );
    }

    // Demand honesty & referential transparency: frame -1 stays 0 even after key 0 triggers guard!
    let g_take1 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![g_atom, one],
    });
    let mut expect_init = BTreeMap::new();
    expect_init.insert(Value::Int(Int::from(-1)), Value::Int(Int::from(0)));
    assert_eq!(
        eval(&arena, g_take1, &mut env, atoms),
        Ok(Value::Family(expect_init))
    );
    let g_sym = interner.intern("g");
    let g_var = arena.alloc(Term::Var(g_sym));
    let g_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![g_var, zero],
    });
    let g_at_neg1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![g_var, neg1],
    });
    let g_cnt_again = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![g_var],
    });
    let body = arena.alloc(Term::Tuple(vec![g_at0, g_at_neg1, g_cnt_again]));
    let check_ref = arena.alloc(Term::Let {
        name: g_sym,
        value: g_atom,
        body,
    });
    assert_eq!(
        eval(&arena, check_ref, &mut env, atoms),
        Ok(Value::Tuple(vec![
            Value::atom(atoms.invalid),
            Value::Int(Int::from(0)),
            Value::atom(atoms.invalid),
        ]))
    );
}

#[test]
fn take_and_slice_out_of_range_lookups_are_referentially_transparent() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let two = int_lit(&mut arena, 2);
    let three = int_lit(&mut arena, 3);
    let five = int_lit(&mut arena, 5);
    let ten = int_lit(&mut arena, 10);
    let k99 = int_lit(&mut arena, 99);
    let f_var = arena.alloc(Term::Var(f));
    let r0_10 = arena.alloc(Term::Range {
        start: zero,
        end: Some(ten),
        inclusive: false,
    });
    let mut sparse_map = BTreeMap::new();
    sparse_map.insert(Value::Int(Int::from(10)), Value::Int(Int::from(1)));
    sparse_map.insert(Value::Int(Int::from(20)), Value::Int(Int::from(2)));
    sparse_map.insert(Value::Int(Int::from(30)), Value::Int(Int::from(3)));
    let sparse = arena.alloc(Term::Lit(Value::Family(sparse_map)));

    let interval_take = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r0_10, three],
    });
    let interval_slice = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r0_10, two, five],
    });
    let sparse_take = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![sparse, two],
    });
    let one = int_lit(&mut arena, 1);
    let sparse_slice = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![sparse, one, three],
    });

    for (fam_term, expected_atom) in [
        (interval_take, atoms.out_of_bounds),
        (interval_slice, atoms.out_of_bounds),
        (sparse_take, atoms.not_found),
        (sparse_slice, atoms.not_found),
    ] {
        let first = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![f_var, k99],
        });
        let second = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![f_var, k99],
        });
        let pair = arena.alloc(Term::Tuple(vec![first, second]));
        let expr = arena.alloc(Term::Let {
            name: f,
            value: fam_term,
            body: pair,
        });
        let want = Value::atom(expected_atom);
        assert_eq!(
            eval(&arena, expr, &mut env, atoms),
            Ok(Value::Tuple(vec![want.clone(), want]))
        );
    }
}
