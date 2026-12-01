//! Deep edge-case tests for lazy demand caching, top-down discard subtrees,
//! captures, `Gen` boundary lookups, and family primitive error/stream paths.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, GuardPos, KernelError, Prim, ReindexWitness, Term, TermArena,
    TermId, Value, eval,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn discard_top_down_demand_cache_captures_and_gen_lookups() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let c = interner.intern("c");
    let s = interner.intern("s");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let five = int_lit(&mut arena, 5);
    let eight = int_lit(&mut arena, 8);
    let nine = int_lit(&mut arena, 9);
    let ten = int_lit(&mut arena, 10);
    let neg2 = int_lit(&mut arena, -2);
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let c_var = arena.alloc(Term::Var(c));
    let s_var = arena.alloc(Term::Var(s));
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let str_bad = arena.alloc(Term::Lit(Value::Str("bad".to_string())));
    let err_inv = arena.alloc(Term::Lit(Value::atom(atoms.invalid)));
    let boundary = arena.alloc(Term::Lit(Value::atom(atoms.boundary)));

    // Discard demand lookup, cache reuse in At and cursor, missing key, and atom preservation.
    let r05 = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let v_mod2 = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_var, two],
    });
    let is_even = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v_mod2, zero],
    });
    let k_eq1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, one],
    });
    let pred_with_atom = arena.alloc(Term::If {
        cond: k_eq1,
        then_br: err_inv,
        else_br: is_even,
    });
    let disc = arena.alloc(Term::Discard {
        source: r05,
        key_var: k,
        val_var: v,
        pred: pred_with_atom,
        mode: DiscardMode::Shallow,
    });
    let d_sym = interner.intern("d");
    let d_var = arena.alloc(Term::Var(d_sym));
    let d_at0_a = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, zero],
    });
    let d_at0_b = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, zero],
    });
    let d_at1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, one],
    });
    let three = int_lit(&mut arena, 3);
    let d_at3 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, three],
    });
    let d_at10 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![d_var, ten],
    });
    let d_has10 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![ten, d_var],
    });
    let d_vals = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![d_var],
    });
    let tup_disc = arena.alloc(Term::Tuple(vec![
        d_at0_a, d_at0_b, d_at1, d_at3, d_at10, d_has10, d_vals,
    ]));
    let let_disc = arena.alloc(Term::Let {
        name: d_sym,
        value: disc,
        body: tup_disc,
    });
    let res_disc = eval(&arena, let_disc, &mut env, atoms).unwrap();
    assert!(matches!(res_disc, Value::Tuple(_)));
    if let Value::Tuple(parts) = &res_disc {
        assert_eq!(parts[0], Value::Int(Int::from(0)));
        assert_eq!(parts[1], Value::Int(Int::from(0)));
        assert_eq!(parts[2], Value::atom(atoms.invalid));
        assert_eq!(parts[3], Value::atom(atoms.not_found));
        assert_eq!(parts[4], Value::atom(atoms.not_found));
        assert_eq!(parts[5], Value::Bool(false));
    }

    // TopDown discard over 3-level nested family hitting recurse, leaf, boundary, atom, drop, error.
    let mut lvl3 = BTreeMap::new();
    lvl3.insert(Value::Str("keep".into()), Value::Int(Int::from(7)));
    lvl3.insert(Value::Str("drop".into()), Value::Int(Int::from(8)));
    lvl3.insert(Value::Str("bound".into()), Value::Int(Int::from(9)));
    lvl3.insert(Value::Str("atom".into()), Value::Int(Int::from(10)));
    let mut lvl2 = BTreeMap::new();
    lvl2.insert(Value::Str("sub".into()), Value::Family(lvl3));
    lvl2.insert(Value::Str("leaf".into()), Value::Int(Int::from(1)));
    let mut lvl1 = BTreeMap::new();
    lvl1.insert(Value::Str("root".into()), Value::Family(lvl2));
    let nested_lit = arena.alloc(Term::Lit(Value::Family(lvl1)));
    let is_v8 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v_var, eight],
    });
    let is_v9 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v_var, nine],
    });
    let is_v10 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v_var, ten],
    });
    let td_inner3 = arena.alloc(Term::If {
        cond: is_v10,
        then_br: err_inv,
        else_br: b_true,
    });
    let td_inner2 = arena.alloc(Term::If {
        cond: is_v9,
        then_br: boundary,
        else_br: td_inner3,
    });
    let td_pred = arena.alloc(Term::If {
        cond: is_v8,
        then_br: b_false,
        else_br: td_inner2,
    });
    let td_disc = arena.alloc(Term::Discard {
        source: nested_lit,
        key_var: k,
        val_var: v,
        pred: td_pred,
        mode: DiscardMode::TopDown,
    });
    let expected_lvl3 = BTreeMap::from([
        (Value::Str("keep".into()), Value::Int(Int::from(7))),
        (Value::Str("bound".into()), Value::Str("bound".into())),
        (Value::Str("atom".into()), Value::atom(atoms.invalid)),
    ]);
    let expected_lvl2 = BTreeMap::from([
        (Value::Str("sub".into()), Value::Family(expected_lvl3)),
        (Value::Str("leaf".into()), Value::Int(Int::from(1))),
    ]);
    let expected_lvl1 = BTreeMap::from([(Value::Str("root".into()), Value::Family(expected_lvl2))]);
    assert_eq!(
        eval(&arena, td_disc, &mut env, atoms).unwrap(),
        Value::Family(expected_lvl1)
    );

    let is_v1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![v_var, one],
    });
    let td_bad_pred = arena.alloc(Term::If {
        cond: is_v1,
        then_br: ten,
        else_br: b_true,
    });
    let td_bad = arena.alloc(Term::Discard {
        source: nested_lit,
        key_var: k,
        val_var: v,
        pred: td_bad_pred,
        mode: DiscardMode::TopDown,
    });
    assert_eq!(
        eval(&arena, td_bad, &mut env, atoms),
        Err(KernelError::InvalidSelector)
    );

    // Captured outer binding inside Map + cache reuse + Reindex cache reuse + misses.
    let v_plus_c = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_var, c_var],
    });
    let k_plus_c = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, c_var],
    });
    let map_cap = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(v_plus_c),
        witness: ReindexWitness::Identity,
    });
    let reidx_shift = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: None,
        new_key: k_plus_c,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let m_sym = interner.intern("m");
    let m_var = arena.alloc(Term::Var(m_sym));
    let rx_sym = interner.intern("rx");
    let rx_var = arena.alloc(Term::Var(rx_sym));
    let open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let tk2 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![r05, two],
    });
    let dr_short = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![tk2, five],
    });
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let q0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![m_var, zero],
    });
    let q1 = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![m_var],
    });
    let q2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![rx_var, ten],
    });
    let q2_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![rx_var],
    });
    let q3 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![rx_var, five],
    });
    let q4 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![ten, open],
    });
    let q5 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![r05, ten],
    });
    let q6 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![empty_fam, zero],
    });
    let q7 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tk2, ten],
    });
    let q8 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dr_short, zero],
    });
    let q9 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, dr_short],
    });
    let eq_lazy = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![m_var, m_var],
    });
    let rec_mat = arena.alloc(Term::Record(vec![(c, tk2)]));
    let drop_open = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![open, two],
    });
    let check_all = arena.alloc(Term::Tuple(vec![
        q0, q1, q2, q2_first, q3, q4, q5, q6, q7, q8, q9, eq_lazy, rec_mat, drop_open,
    ]));
    let l1 = arena.alloc(Term::Let {
        name: rx_sym,
        value: reidx_shift,
        body: check_all,
    });
    let l2 = arena.alloc(Term::Let {
        name: m_sym,
        value: map_cap,
        body: l1,
    });
    let l3 = arena.alloc(Term::Let {
        name: c,
        value: ten,
        body: l2,
    });
    let res_q = eval(&arena, l3, &mut env, atoms).unwrap();
    assert!(matches!(res_q, Value::Tuple(_)));
    if let Value::Tuple(out) = &res_q {
        assert_eq!(out[0], Value::Int(Int::from(10)));
        assert_eq!(out[2], Value::Int(Int::from(0)));
        assert_eq!(out[3], Value::Int(Int::from(0)));
        assert_eq!(out[4], Value::atom(atoms.not_found));
        assert_eq!(out[5], Value::Bool(true));
        assert_eq!(out[6], Value::atom(atoms.out_of_bounds));
        assert_eq!(out[7], Value::atom(atoms.not_found));
        assert_eq!(out[8], Value::atom(atoms.out_of_bounds));
        assert_eq!(out[9], Value::atom(atoms.not_found));
        assert_eq!(out[10], Value::Bool(false));
        assert_eq!(out[11], Value::Bool(true));
        assert!(matches!(out[12], Value::Record(_)));
        assert!(matches!(out[13], Value::Range(_)));
    }

    // Gen lookups: non-int, < -1, huge int, past finished, guard atom, non-bool guard.
    let s_inc = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![s_var, one],
    });
    let s_lt2 = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![s_var, two],
    });
    let gen_fin = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_inc,
        guard: s_lt2,
        guard_pos: GuardPos::Before,
    });
    let gen_atom = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: err_inv,
        guard_pos: GuardPos::Before,
    });
    let gen_bad_guard = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: ten,
        guard_pos: GuardPos::Before,
    });
    let huge_int = arena.alloc(Term::Lit(Value::Int(
        Int::from(1_000_000_000_000i64).mul(&Int::from(1_000_000_000_000i64)),
    )));
    let dr_atom = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![gen_atom, one],
    });
    for (term, expected) in [
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![gen_fin, str_bad],
            }),
            Value::atom(atoms.out_of_bounds),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![gen_fin, neg2],
            }),
            Value::atom(atoms.out_of_bounds),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![gen_fin, huge_int],
            }),
            Value::atom(atoms.out_of_bounds),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![gen_fin, ten],
            }),
            Value::atom(atoms.out_of_bounds),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![neg2, gen_fin],
            }),
            Value::Bool(false),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![ten, gen_fin],
            }),
            Value::Bool(false),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![gen_atom, zero],
            }),
            Value::atom(atoms.invalid),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![dr_atom, zero],
            }),
            Value::atom(atoms.invalid),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![zero, dr_atom],
            }),
            Value::atom(atoms.invalid),
        ),
        (
            arena.alloc(Term::Prim {
                prim: Prim::First,
                args: vec![gen_bad_guard],
            }),
            Value::Int(Int::from(0)),
        ),
    ] {
        assert_eq!(eval(&arena, term, &mut env, atoms), Ok(expected));
    }
    let bad_gen_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_bad_guard, zero],
    });
    assert_eq!(
        eval(&arena, bad_gen_at0, &mut env, atoms),
        Err(KernelError::InvalidCondition { context: "gen" })
    );
    let gen_has_huge = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![huge_int, gen_fin],
    });
    assert_eq!(
        eval(&arena, gen_has_huge, &mut env, atoms),
        Ok(Value::Bool(false))
    );
}
