//! G1-G4 algebraic law verification and finite-model tests (including
//! negative controls) against the reference kernel evaluator.

use std::collections::BTreeMap;

use zed_hash::SplitMix64;
use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, FoldOp, FoldPolicy, KernelError, Prim, ReindexWitness, Term,
    TermArena, TermId, Value, eval,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

fn int_family(pairs: &[(i64, i64)]) -> Value {
    let mut map = BTreeMap::new();
    for &(k, v) in pairs {
        map.insert(Value::Int(Int::from(k)), Value::Int(Int::from(v)));
    }
    Value::Family(map)
}

fn unwrap_family(val: Value) -> BTreeMap<Value, Value> {
    match val.into_family() {
        Ok(m) => m,
        Err(other) => {
            assert!(
                matches!(other, Value::Family(_)),
                "expected family, got {other:?}"
            );
            BTreeMap::new()
        }
    }
}

#[test]
fn g1_reindex_composition_functor_empty_levels_and_collision() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut rng = SplitMix64::new(101);

    // Randomized finite models for reindex(reindex(F, kg, vg), kf, vf) == composed.
    for _ in 0..32 {
        let mut pairs = Vec::new();
        let len = (rng.next_u64() % 6) as i64;
        for i in 0..len {
            let val = ((rng.next_u64() % 17) as i64) - 8;
            pairs.push((i, val));
        }
        let mut arena = TermArena::new();
        let src = arena.alloc(Term::Lit(int_family(&pairs)));
        let k_var = arena.alloc(Term::Var(k));
        let v_var = arena.alloc(Term::Var(v));
        let c1 = int_lit(&mut arena, 10);
        let c2 = int_lit(&mut arena, 2);
        let c3 = int_lit(&mut arena, 3);
        let c5 = int_lit(&mut arena, 5);

        let kg = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![k_var, c1],
        });
        let vg = arena.alloc(Term::Prim {
            prim: Prim::Mul,
            args: vec![v_var, c2],
        });
        let stage1 = arena.alloc(Term::Reindex {
            source: src,
            key_var: k,
            val_var: Some(v),
            new_key: kg,
            new_val: Some(vg),
            witness: ReindexWitness::Residue,
        });

        let kf = arena.alloc(Term::Prim {
            prim: Prim::Mul,
            args: vec![k_var, c3],
        });
        let vf = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![v_var, c5],
        });
        let lhs = arena.alloc(Term::Reindex {
            source: stage1,
            key_var: k,
            val_var: Some(v),
            new_key: kf,
            new_val: Some(vf),
            witness: ReindexWitness::Residue,
        });

        let comp_k = arena.alloc(Term::Prim {
            prim: Prim::Mul,
            args: vec![kg, c3],
        });
        let comp_v = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![vg, c5],
        });
        let rhs = arena.alloc(Term::Reindex {
            source: src,
            key_var: k,
            val_var: Some(v),
            new_key: comp_k,
            new_val: Some(comp_v),
            witness: ReindexWitness::Residue,
        });

        let id_reindex = arena.alloc(Term::Reindex {
            source: src,
            key_var: k,
            val_var: None,
            new_key: k_var,
            new_val: None,
            witness: ReindexWitness::Identity,
        });

        let mut env = BTreeMap::new();
        assert_eq!(
            eval(&arena, lhs, &mut env, atoms),
            eval(&arena, rhs, &mut env, atoms)
        );
        assert_eq!(
            eval(&arena, id_reindex, &mut env, atoms),
            Ok(int_family(&pairs))
        );
    }

    // Empty inner level preservation vs transpose drop (`UnboundKey`).
    let mut arena = TermArena::new();
    let mut west = BTreeMap::new();
    west.insert(Value::Int(Int::from(1)), Value::Int(Int::from(5)));
    let mut nested = BTreeMap::new();
    nested.insert(Value::Str("west".to_owned()), Value::Family(west));
    nested.insert(
        Value::Str("east".to_owned()),
        Value::Family(BTreeMap::new()),
    );
    let nested_term = arena.alloc(Term::Lit(Value::Family(nested.clone())));
    let k_var = arena.alloc(Term::Var(k));
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let k0 = arena.alloc(Term::Prim {
        prim: Prim::PathGet,
        args: vec![k_var, zero],
    });
    let k1 = arena.alloc(Term::Prim {
        prim: Prim::PathGet,
        args: vec![k_var, one],
    });

    let keep_path = arena.alloc(Term::KeyPath(vec![k0, k1]));
    let preserved = arena.alloc(Term::Reindex {
        source: nested_term,
        key_var: k,
        val_var: None,
        new_key: keep_path,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, preserved, &mut env, atoms),
        Ok(Value::Family(nested))
    );

    let swapped_path = arena.alloc(Term::KeyPath(vec![k1, k0]));
    let transposed = arena.alloc(Term::Reindex {
        source: nested_term,
        key_var: k,
        val_var: None,
        new_key: swapped_path,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let tr_map = unwrap_family(eval(&arena, transposed, &mut env, atoms).unwrap());
    assert_eq!(tr_map.len(), 1);
    assert!(tr_map.contains_key(&Value::Int(Int::from(1))));

    // Dynamic collision check never trusts the witness.
    let src2 = arena.alloc(Term::Lit(int_family(&[(0, 1), (1, 2)])));
    let const_key = int_lit(&mut arena, 0);
    let fake_witness = interner.intern("bogusBijection");
    let colliding = arena.alloc(Term::Reindex {
        source: src2,
        key_var: k,
        val_var: None,
        new_key: const_key,
        new_val: None,
        witness: ReindexWitness::Catalog(fake_witness),
    });
    assert!(matches!(
        eval(&arena, colliding, &mut env, atoms),
        Err(KernelError::KeyCollision { .. })
    ));
}

#[test]
fn g2_discard_reindex_commutation_and_top_down_boundary() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let src = arena.alloc(Term::Lit(int_family(&[(0, -2), (1, 1), (2, 3), (3, 5)])));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let two = int_lit(&mut arena, 2);
    let four = int_lit(&mut arena, 4);

    let doubled = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![v_var, two],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: src,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(doubled),
        witness: ReindexWitness::Identity,
    });
    let gt4 = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![v_var, four],
    });
    let lhs = arena.alloc(Term::Discard {
        source: mapped,
        key_var: k,
        val_var: v,
        pred: gt4,
        mode: DiscardMode::Shallow,
    });

    let composed_pred = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![doubled, four],
    });
    let filtered = arena.alloc(Term::Discard {
        source: src,
        key_var: k,
        val_var: v,
        pred: composed_pred,
        mode: DiscardMode::Shallow,
    });
    let rhs = arena.alloc(Term::Reindex {
        source: filtered,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(doubled),
        witness: ReindexWitness::Identity,
    });

    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, lhs, &mut env, atoms),
        eval(&arena, rhs, &mut env, atoms)
    );
    assert_eq!(
        eval(&arena, lhs, &mut env, atoms),
        Ok(int_family(&[(2, 6), (3, 10)]))
    );

    // TopDown discard preserves emptied inner level and honors `#boundary`.
    let mut inner_a = BTreeMap::new();
    inner_a.insert(Value::Int(Int::from(1)), Value::Int(Int::from(10)));
    let mut nested = BTreeMap::new();
    nested.insert(Value::Str("a".to_owned()), Value::Family(inner_a));
    nested.insert(Value::Str("b".to_owned()), Value::Int(Int::from(99)));
    let nested_t = arena.alloc(Term::Lit(Value::Family(nested)));
    let str_a = arena.alloc(Term::Lit(Value::Str("a".to_owned())));
    let str_b = arena.alloc(Term::Lit(Value::Str("b".to_owned())));
    let is_a = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, str_a],
    });
    let is_b = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, str_b],
    });
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let b_bound = arena.alloc(Term::Lit(Value::atom(atoms.boundary)));
    let sel_inner = arena.alloc(Term::If {
        cond: is_b,
        then_br: b_bound,
        else_br: b_false,
    });
    let sel = arena.alloc(Term::If {
        cond: is_a,
        then_br: b_true,
        else_br: sel_inner,
    });
    let td = arena.alloc(Term::Discard {
        source: nested_t,
        key_var: k,
        val_var: v,
        pred: sel,
        mode: DiscardMode::TopDown,
    });
    let td_map = unwrap_family(eval(&arena, td, &mut env, atoms).unwrap());
    assert_eq!(
        td_map.get(&Value::Str("a".to_owned())),
        Some(&Value::Family(BTreeMap::new()))
    );
    assert_eq!(
        td_map.get(&Value::Str("b".to_owned())),
        Some(&Value::Str("b".to_owned()))
    );
}

#[test]
fn g3_g4_fold_map_fusion_and_reduce_by_key() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let src = arena.alloc(Term::Lit(int_family(&[
        (0, 1),
        (1, 2),
        (2, 3),
        (3, 4),
        (4, 5),
    ])));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let three = int_lit(&mut arena, 3);
    let times3 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![v_var, three],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: src,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(times3),
        witness: ReindexWitness::Identity,
    });
    let fold_mapped = arena.alloc(Term::Fold {
        source: mapped,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![src, k_var],
    });
    let mul3 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![at, three],
    });
    let fam_fused = arena.alloc(Term::Fam {
        domain: src,
        key_var: k,
        body: mul3,
    });
    let fold_fused = arena.alloc(Term::Fold {
        source: fam_fused,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, fold_mapped, &mut env, atoms),
        Ok(Value::Int(Int::from(45)))
    );
    assert_eq!(
        eval(&arena, fold_mapped, &mut env, atoms),
        eval(&arena, fold_fused, &mut env, atoms)
    );

    let two = int_lit(&mut arena, 2);
    let mod2_body = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_var, two],
    });
    let mod2_fn = arena.alloc(Term::Lambda {
        params: vec![v],
        body: mod2_body,
    });
    let grouped = arena.alloc(Term::Prim {
        prim: Prim::Group,
        args: vec![src, mod2_fn],
    });
    let rbk = arena.alloc(Term::Fold {
        source: grouped,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 2,
        policy: FoldPolicy::Default,
    });
    let rbk_map = unwrap_family(eval(&arena, rbk, &mut env, atoms).unwrap());
    assert_eq!(
        rbk_map.get(&Value::Int(Int::from(0))),
        Some(&Value::Int(Int::from(6)))
    );
    assert_eq!(
        rbk_map.get(&Value::Int(Int::from(1))),
        Some(&Value::Int(Int::from(9)))
    );

    let mut empty_nested = BTreeMap::new();
    empty_nested.insert(Value::Str("a".to_owned()), Value::Family(BTreeMap::new()));
    let empty_t = arena.alloc(Term::Lit(Value::Family(empty_nested)));
    let fold_empty = arena.alloc(Term::Fold {
        source: empty_t,
        op: FoldOp::Prim(Prim::Max),
        identity: None,
        depth: 2,
        policy: FoldPolicy::Default,
    });
    let fe_map = unwrap_family(eval(&arena, fold_empty, &mut env, atoms).unwrap());
    assert_eq!(
        fe_map.get(&Value::Str("a".to_owned())),
        Some(&Value::atom(atoms.empty))
    );
}
