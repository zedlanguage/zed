//! Error-propagation and region-coverage tests for reductions, generation
//! guards/fuel, fixpoint schedules/ports, and family primitives.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};

use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, Commutes, CompensatedSum, EvalConfig, FixKind, FixSchedule,
    FoldOp, FoldPolicy, GuardPos, KernelError, MemoryPorts, PortOp, Prim, ReindexWitness, Term,
    TermArena, TermId, Value, eval, eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn reduce_error_propagation_and_compensated_infinity() {
    let mut tree = CanonicalTreeFold::new();
    let i1 = Value::Int(Int::from(1));
    let mut ok_comb = |a: Value, _b: Value| Ok(a);
    let mut err_comb = |_a: Value, _b: Value| Err(KernelError::TypeMismatch { prim: Prim::Add });

    // Error during `push` equal-height combine.
    tree.push(i1.clone(), &mut ok_comb).unwrap();
    assert_eq!(
        tree.push(i1.clone(), &mut err_comb),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // Error during `current_prefix` and `finish` across multiple power-of-two blocks.
    let mut tree2 = CanonicalTreeFold::new();
    tree2.push(i1.clone(), &mut ok_comb).unwrap();
    tree2.push(i1.clone(), &mut ok_comb).unwrap();
    tree2.push(i1, &mut ok_comb).unwrap();
    assert_eq!(
        tree2.current_prefix(&mut err_comb),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(
        tree2.finish(&mut err_comb),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // Empty and non-finite CompensatedSum.
    assert_eq!(CompensatedSum::new().finish(), None);
    let mut inf_sum = CompensatedSum::new();
    inf_sum.push(f64::INFINITY);
    inf_sum.push(1.0);
    assert_eq!(inf_sum.finish(), Some(CanonF64::new(f64::INFINITY)));
}

#[test]
fn gen_fix_and_family_prim_error_and_fuel_propagation() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let s = interner.intern("s");
    let f = interner.intern("f");
    let k = interner.intern("k");
    let p_dk = interner.intern("p_dk");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let s_var = arena.alloc(Term::Var(s));
    let k_var = arena.alloc(Term::Var(k));
    let bad_add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![one, b_true],
    });

    // Gen fuel exhaustion, step error, Before/After guard error.
    let gen_inf = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    let mut ports = MemoryPorts::new();
    let cfg_low = EvalConfig {
        fuel: Some(5),
        fix_schedule: FixSchedule::Pull,
    };
    assert_eq!(
        eval_with_ports(&arena, gen_inf, &mut env, &mut ports, atoms, cfg_low),
        Err(KernelError::OutOfFuel)
    );

    let gen_bad_step = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: bad_add,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    assert_eq!(
        eval(&arena, gen_bad_step, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    let gen_after_bad_guard = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: bad_add,
        guard_pos: GuardPos::After,
    });
    assert_eq!(
        eval(&arena, gen_after_bad_guard, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    let gen_after_non_bool = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step: s_var,
        guard: two,
        guard_pos: GuardPos::After,
    });
    assert_eq!(
        eval(&arena, gen_after_non_bool, &mut env, atoms),
        Err(KernelError::InvalidCondition { context: "gen" })
    );

    // Lattice Fix step error, Definedness Fix fuel & schedule errors, #distinctKeys commit error.
    let join_lam = arena.alloc(Term::Lambda {
        params: vec![s, k],
        body: s_var,
    });
    let lat_err = arena.alloc(Term::Fix {
        self_var: s,
        init: zero,
        step: bad_add,
        kind: FixKind::Lattice { join: join_lam },
    });
    assert_eq!(
        eval(&arena, lat_err, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let r02 = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let fix_bad = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: bad_add,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_fix_bad = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_bad, zero],
    });
    for sched in [FixSchedule::Rounds, FixSchedule::Chaotic { seed: 7 }] {
        let cfg = EvalConfig {
            fuel: None,
            fix_schedule: sched,
        };
        assert_eq!(
            eval_with_ports(&arena, at_fix_bad, &mut env, &mut ports, atoms, cfg),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
    }
    let cfg_tiny = EvalConfig {
        fuel: Some(3),
        fix_schedule: FixSchedule::Pull,
    };
    assert_eq!(
        eval_with_ports(&arena, at_fix_bad, &mut env, &mut ports, atoms, cfg_tiny),
        Err(KernelError::OutOfFuel)
    );

    // Two distinct fix keys pushing the SAME key to a `#distinctKeys` port triggers commit error.
    let mut dk_ports = MemoryPorts::new();
    dk_ports.add_output(p_dk, Commutes::DistinctKeys, None);
    let push_same_k = arena.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(zero),
        value: k_var,
    }));
    let f_var = arena.alloc(Term::Var(f));
    let k_eq0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, zero],
    });
    let prev_k = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![k_var, one],
    });
    let read_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, prev_k],
    });
    let step_else = arena.alloc(Term::Let {
        name: s,
        value: read_prev,
        body: push_same_k,
    });
    let dk_step = arena.alloc(Term::If {
        cond: k_eq0,
        then_br: push_same_k,
        else_br: step_else,
    });
    let fix_dk = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: dk_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let at_dk1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_dk, one],
    });
    assert!(matches!(
        eval_with_ports(
            &arena,
            at_dk1,
            &mut env,
            &mut dk_ports,
            atoms,
            EvalConfig::default()
        ),
        Err(KernelError::DisallowedPortInPureRegion { .. })
    ));

    // Family prims propagating entry errors + huge index errors on Drop/Slice.
    let bad_map = arena.alloc(Term::Reindex {
        source: r02,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: Some(bad_add),
        witness: ReindexWitness::Identity,
    });
    // S2-14: `count` queries the domain of a `Map` without forcing its entry bodies.
    let count_bad_map = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![bad_map],
    });
    assert_eq!(
        eval(&arena, count_bad_map, &mut env, atoms),
        Ok(Value::Int(Int::from(2)))
    );
    let bad_discard = arena.alloc(Term::Discard {
        source: r02,
        key_var: k,
        val_var: k,
        pred: bad_add,
        mode: zed_kernel::DiscardMode::Shallow,
    });
    for t in [
        arena.alloc(Term::Prim {
            prim: Prim::Count,
            args: vec![bad_discard],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::Union,
            args: vec![bad_map, r02],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::Union,
            args: vec![r02, bad_map],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::First,
            args: vec![bad_map],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::Last,
            args: vec![bad_map],
        }),
    ] {
        assert_eq!(
            eval(&arena, t, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
    }

    let huge = arena.alloc(Term::Lit(Value::Int(
        Int::from(1_000_000_000_000i64).mul(&Int::from(1_000_000_000_000i64)),
    )));
    let drop_huge = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![r02, huge],
    });
    let slice_huge_lo = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r02, huge, two],
    });
    let slice_huge_hi = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![r02, zero, huge],
    });
    assert_eq!(
        eval(&arena, drop_huge, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Drop })
    );
    assert_eq!(
        eval(&arena, slice_huge_lo, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Slice })
    );
    assert_eq!(
        eval(&arena, slice_huge_hi, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Slice })
    );
}

#[test]
fn concrete_interval_map_no_val_fresh_reindex_and_empty_closure_fold() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let five = int_lit(&mut arena, 5);
    let ten = int_lit(&mut arena, 10);
    let k_var = arena.alloc(Term::Var(k));
    let r05 = arena.alloc(Term::Range {
        start: zero,
        end: Some(five),
        inclusive: false,
    });
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));

    let mut int_interval = BTreeMap::new();
    int_interval.insert(Value::Int(Int::from(0)), Value::Int(Int::from(10)));
    int_interval.insert(Value::Int(Int::from(1)), Value::Int(Int::from(20)));
    let conc_int = arena.alloc(Term::Lit(Value::Family(int_interval)));
    let conc_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![conc_int, five],
    });
    assert_eq!(
        eval(&arena, conc_miss, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    let map_no_vv = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: None,
        new_key: k_var,
        new_val: Some(k_var),
        witness: ReindexWitness::Identity,
    });
    let at_map_no_vv = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![map_no_vv, zero],
    });
    assert_eq!(
        eval(&arena, at_map_no_vv, &mut env, atoms),
        Ok(Value::Int(Int::from(0)))
    );

    let k_plus1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, one],
    });
    let fresh_rx = arena.alloc(Term::Reindex {
        source: r05,
        key_var: k,
        val_var: None,
        new_key: k_plus1,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let at_fresh_miss = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fresh_rx, ten],
    });
    assert_eq!(
        eval(&arena, at_fresh_miss, &mut env, atoms),
        Ok(Value::atom(atoms.not_found))
    );

    let empty_fold_lam = arena.alloc(Term::Lambda {
        params: vec![k, v],
        body: k_var,
    });
    let fold_empty_cl = arena.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Func {
            func: empty_fold_lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_empty_cl, &mut env, atoms),
        Ok(Value::atom(atoms.empty))
    );
}
