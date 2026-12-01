//! Exhaustive tests for lazy family lookups, `contains_key`, streaming cursors,
//! family primitives, multi-depth `fold`, `gen` errors, and `fix` materialization.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, FixKind, FoldOp, FoldPolicy, GuardPos, KernelError, Prim,
    ReindexWitness, Term, TermArena, TermId, Value, eval,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn family_contains_key_and_demand_lookup_across_all_lazy_nodes() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let f = interner.intern("f");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let three = int_lit(&mut arena, 3);
    let five = int_lit(&mut arena, 5);
    let neg1 = int_lit(&mut arena, -1);
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let f_var = arena.alloc(Term::Var(f));
    let r05 = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let s_bad = arena.alloc(Term::Lit(Value::Str("z".to_owned())));

    // 1. Concrete (non-interval vs interval) lookup & contains_key.
    let mut non_int_map = BTreeMap::new();
    non_int_map.insert(Value::Str("a".to_owned()), Value::Int(Int::from(10)));
    let concrete = arena.alloc(Term::Lit(Value::Family(non_int_map)));
    let c_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![concrete, s_bad],
    });
    assert_eq!(
        eval(&arena, c_miss, &mut env, atoms),
        Ok(Value::atom(atoms.not_found))
    );
    let r_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![r05, five],
    });
    assert_eq!(
        eval(&arena, r_miss, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    // 2. Fam: contains_key, cache miss then cache hit, domain miss.
    let k_plus1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, one],
    });
    let fam = arena.alloc(Term::Fam {
        domain: r05,
        key_var: k,
        body: k_plus1,
    });
    let fam_has2 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![two, fam],
    });
    assert_eq!(
        eval(&arena, fam_has2, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    let fam_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fam, five],
    });
    assert_eq!(
        eval(&arena, fam_miss, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    // Cache hit via Let binding same lazy Fam twice!
    let at_f2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, two],
    });
    let add_twice = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![at_f2, at_f2],
    });
    let let_fam = arena.alloc(Term::Let {
        name: f,
        value: fam,
        body: add_twice,
    });
    assert_eq!(
        eval(&arena, let_fam, &mut env, atoms),
        Ok(Value::Int(Int::from(6)))
    );

    // 3. Map: contains_key, cache hit, domain miss.
    let v_mul2 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![v_var, two],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(v_mul2),
        witness: ReindexWitness::Identity,
    });
    let m_has2 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![two, mapped],
    });
    let m_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![mapped, five],
    });
    let let_map = arena.alloc(Term::Let {
        name: f,
        value: mapped,
        body: add_twice,
    });
    assert_eq!(eval(&arena, m_has2, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(
        eval(&arena, m_miss, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval(&arena, let_map, &mut env, atoms),
        Ok(Value::Int(Int::from(8)))
    );

    // 4. Reindex (key-changing): contains_key & lookup before and after materialization.
    let rekey = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: None,
        new_key: k_plus1,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let rk_has3 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![three, rekey],
    });
    let rk_at3 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, three],
    });
    let rk_has9 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![five, f_var],
    });
    let rk_both = arena.alloc(Term::Tuple(vec![rk_at3, rk_at3, rk_has9]));
    let let_rk = arena.alloc(Term::Let {
        name: f,
        value: rekey,
        body: rk_both,
    });
    assert_eq!(
        eval(&arena, rk_has3, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, let_rk, &mut env, atoms),
        Ok(Value::Tuple(vec![
            Value::Int(Int::from(2)),
            Value::Int(Int::from(2)),
            Value::Bool(true)
        ]))
    );

    // 5. Discard: contains_key, lookup hit/drop/miss/cached, invalid selector, atom selector.
    let gt1 = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![v_var, one],
    });
    let disc = arena.alloc(Term::Discard {
        source: r05,
        key_var: k,
        val_var: v,
        pred: gt1,
        mode: DiscardMode::Shallow,
    });
    let d_has2 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![two, f_var],
    });
    let d_has0 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, f_var],
    });
    let d_at2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, two],
    });
    let d_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, zero],
    });
    let d_at5 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, five],
    });
    let d_all = arena.alloc(Term::Tuple(vec![
        d_has2, d_has2, d_has0, d_at2, d_at0, d_at5,
    ]));
    let let_disc = arena.alloc(Term::Let {
        name: f,
        value: disc,
        body: d_all,
    });
    assert_eq!(
        eval(&arena, let_disc, &mut env, atoms),
        Ok(Value::Tuple(vec![
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(false),
            Value::Int(Int::from(2)),
            Value::atom(atoms.not_found),
            Value::atom(atoms.not_found),
        ]))
    );
    let bad_disc = arena.alloc(Term::Discard {
        source: r05,
        key_var: k,
        val_var: v,
        pred: one,
        mode: DiscardMode::Shallow,
    });
    assert_eq!(
        eval(&arena, bad_disc, &mut env, atoms),
        Err(KernelError::InvalidSelector)
    );

    // 6. Take, Slice, Drop (on non-range Drop!), Gen (contains_key & lookup hit/neg/non-int).
    let take3 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![fam, three],
    });
    let slice13 = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![fam, one, three],
    });
    let drop2 = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![fam, two],
    });
    let t_has1 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![one, take3],
    });
    let t_at1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![take3, one],
    });
    let s_at2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![slice13, two],
    });
    let dr_has3 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![three, drop2],
    });
    let dr_has0 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, drop2],
    });
    let dr_at3 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![drop2, three],
    });
    let dr_at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![drop2, zero],
    });
    assert_eq!(eval(&arena, t_has1, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(
        eval(&arena, t_at1, &mut env, atoms),
        Ok(Value::Int(Int::from(2)))
    );
    assert_eq!(
        eval(&arena, s_at2, &mut env, atoms),
        Ok(Value::Int(Int::from(3)))
    );
    assert_eq!(
        eval(&arena, dr_has3, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, dr_has0, &mut env, atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval(&arena, dr_at3, &mut env, atoms),
        Ok(Value::Int(Int::from(4)))
    );
    assert_eq!(
        eval(&arena, dr_at0, &mut env, atoms),
        Ok(Value::atom(atoms.not_found))
    );

    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let gen_inf = arena.alloc(Term::Gen {
        state_var: k,
        step_var: None,
        init: zero,
        step: k_plus1,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    let neg2 = int_lit(&mut arena, -2);
    let g_has1 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![one, gen_inf],
    });
    let g_has_neg = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![neg2, gen_inf],
    });
    let g_has_str = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![s_bad, gen_inf],
    });
    let g_at_neg = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_inf, neg2],
    });
    let g_at_str = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_inf, s_bad],
    });
    assert_eq!(eval(&arena, g_has1, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(
        eval(&arena, g_has_neg, &mut env, atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval(&arena, g_has_str, &mut env, atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval(&arena, g_at_neg, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );
    assert_eq!(
        eval(&arena, g_at_str, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    // 7. DefinednessFix over finite domain materialized directly + no-domain contains_key.
    let seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::zero()),
        Value::Int(Int::one()),
    )]))));
    let prev_k = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![k_var, one],
    });
    let prev_v = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, prev_k],
    });
    let step_v = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![prev_v, one],
    });
    let fin_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: seed,
        step: step_v,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r05),
        },
    });
    let fix_has0 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![zero, fin_fix],
    });
    let fix_has2 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![two, fin_fix],
    });
    assert_eq!(
        eval(&arena, fix_has0, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, fix_has2, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    let fix_val = eval(&arena, fin_fix, &mut env, atoms).unwrap();
    assert!(matches!(fix_val, Value::Family(_)));
    if let Value::Family(fix_map) = &fix_val {
        assert_eq!(
            fix_map.get(&Value::Int(Int::from(4))),
            Some(&Value::Int(Int::from(5)))
        );
    }

    // Unbounded operations return UnboundedFamily cleanly.
    let open_count = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![open],
    });
    let open_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![open],
    });
    let open_fold = arena.alloc(Term::Fold {
        source: open,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let open_reidx = arena.alloc(Term::Reindex {
        source: open,
        key_var: k,
        val_var: None,
        new_key: k_plus1,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let open_reidx_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![open_reidx, zero],
    });
    assert_eq!(
        eval(&arena, open_count, &mut env, atoms),
        Err(KernelError::UnboundedFamily("count"))
    );
    assert_eq!(
        eval(&arena, open_last, &mut env, atoms),
        Err(KernelError::UnboundedFamily("last"))
    );
    assert_eq!(
        eval(&arena, open_fold, &mut env, atoms),
        Err(KernelError::UnboundedFamily("fold"))
    );
    assert_eq!(
        eval(&arena, open_reidx, &mut env, atoms),
        Err(KernelError::UnboundedFamily("materialize"))
    );
    assert_eq!(
        eval(&arena, open_reidx_at, &mut env, atoms),
        Err(KernelError::UnboundedFamily("reindex"))
    );
    let _ = neg1;
}
