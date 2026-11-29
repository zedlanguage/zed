//! Regression tests for Catalan and nested generator DP convergence across
//! `Pull`/`Rounds`/`Chaotic`, tuple IEEE comparisons, numeric-tuple `Min`/`Max`
//! carrier validation, and iterative disjoint union.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};

use zed_kernel::family::disjoint_union_maps;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, FixKind, FixSchedule, FoldOp, FoldPolicy, GuardPos, KernelError,
    MemoryPorts, Prim, Term, TermArena, TermId, Value, eval, eval_prim_scalar, eval_with_ports,
    fold_values_prim, surface_max, surface_min,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn catalan_and_nested_generator_dp_converge_identically_across_schedules() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let c = interner.intern("c");
    let n = interner.intern("n");
    let i = interner.intern("i");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let six = int_lit(&mut arena, 6);
    let c_var = arena.alloc(Term::Var(c));
    let n_var = arena.alloc(Term::Var(n));
    let i_var = arena.alloc(Term::Var(i));
    let a_var = arena.alloc(Term::Var(a));
    let b_var = arena.alloc(Term::Var(b));

    let mut seed = BTreeMap::new();
    seed.insert(Value::Int(Int::from(0)), Value::Int(Int::from(1)));
    let seed_t = arena.alloc(Term::Lit(Value::Family(seed)));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(six),
        inclusive: true,
    });
    let sub_dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(n_var),
        inclusive: false,
    });
    let ci = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![c_var, i_var],
    });
    let n_minus_1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n_var, one],
    });
    let j = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n_minus_1, i_var],
    });
    let cj = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![c_var, j],
    });
    let prod = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![ci, cj],
    });
    let terms = arena.alloc(Term::Fam {
        domain: sub_dom,
        key_var: i,
        body: prod,
    });
    let sum_step = arena.alloc(Term::Prim {
        prim: Prim::Sum,
        args: vec![terms],
    });
    let catalan = arena.alloc(Term::Fix {
        self_var: c,
        init: seed_t,
        step: sum_step,
        kind: FixKind::Definedness {
            key_var: n,
            domain: Some(dom),
        },
    });

    // Also test closure CanonicalTree fold & After-guard Gen inside DefinednessFix.
    let add_ab = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_var, b_var],
    });
    let add_lam = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: add_ab,
    });
    let tree_step = arena.alloc(Term::Fold {
        source: terms,
        op: FoldOp::Func {
            func: add_lam,
            consumes_atoms: false,
        },
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::CanonicalTree,
    });
    let catalan_tree = arena.alloc(Term::Fix {
        self_var: c,
        init: seed_t,
        step: tree_step,
        kind: FixKind::Definedness {
            key_var: n,
            domain: Some(dom),
        },
    });

    let mut expected = BTreeMap::new();
    for (idx, val) in [1, 1, 2, 5, 14, 42, 132].iter().enumerate() {
        expected.insert(
            Value::Int(Int::from(idx as i64)),
            Value::Int(Int::from(*val)),
        );
    }
    let expected_val = Value::Family(expected);

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 99 },
    ] {
        let mut env = BTreeMap::new();
        let mut ports = MemoryPorts::new();
        let cfg = EvalConfig {
            fuel: None,
            fix_schedule: sched,
        };
        assert_eq!(
            eval_with_ports(&arena, catalan, &mut env, &mut ports, atoms, cfg),
            Ok(expected_val.clone())
        );
        assert_eq!(
            eval_with_ports(&arena, catalan_tree, &mut env, &mut ports, atoms, cfg),
            Ok(expected_val.clone())
        );
    }

    // After-guard Gen inside DefinednessFix suspends atomically without leaking frames.
    let prev_c = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![c_var, n_minus_1],
    });
    let g_step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_var, one],
    });
    let g_guard = arena.alloc(Term::Prim {
        prim: Prim::Ge,
        args: vec![a_var, prev_c],
    });
    let g_after = arena.alloc(Term::Gen {
        state_var: a,
        step_var: None,
        init: zero,
        step: g_step,
        guard: g_guard,
        guard_pos: GuardPos::After,
    });
    let g_last = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![g_after],
    });
    let three = int_lit(&mut arena, 3);
    let dom3 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: true,
    });
    let fix_gen = arena.alloc(Term::Fix {
        self_var: c,
        init: seed_t,
        step: g_last,
        kind: FixKind::Definedness {
            key_var: n,
            domain: Some(dom3),
        },
    });
    let at3 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_gen, three],
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, at3, &mut env, atoms),
        Ok(Value::Int(Int::from(1)))
    );
}

#[test]
fn tuple_ieee_comparisons_min_max_carrier_validation_and_deep_union() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let nz = Value::F64(CanonF64::new(-0.0));
    let pz = Value::F64(CanonF64::new(0.0));
    let t_nz = Value::Tuple(vec![nz.clone()]);
    let t_pz = Value::Tuple(vec![pz.clone()]);
    let t_nz5 = Value::Tuple(vec![nz.clone(), Value::Int(Int::from(5))]);
    let t_pz1 = Value::Tuple(vec![pz.clone(), Value::Int(Int::from(1))]);
    let t_nz1 = Value::Tuple(vec![nz, Value::Int(Int::from(1))]);
    let t_pz5 = Value::Tuple(vec![pz, Value::Int(Int::from(5))]);

    // IEEE -0.0 == +0.0 consistency across ==, <, <=, >, >= inside tuples.
    assert_eq!(
        eval_prim_scalar(Prim::Eq, &[t_nz.clone(), t_pz.clone()], atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Lt, &[t_nz.clone(), t_pz.clone()], atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Le, &[t_nz.clone(), t_pz.clone()], atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Gt, &[t_nz.clone(), t_pz.clone()], atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Ge, &[t_nz.clone(), t_pz.clone()], atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Lt, &[t_nz5, t_pz1], atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Lt, &[t_nz1, t_pz5], atoms),
        Ok(Value::Bool(true))
    );
    // surface_min / surface_max retain IEEE 754-2019 -0.0 < +0.0 tie-break.
    assert_eq!(surface_min(&t_nz, &t_pz), Some(t_nz.clone()));
    assert_eq!(surface_max(&t_nz, &t_pz), Some(t_pz));

    // Min/Max & relational atom propagation strictly reject non-numeric / non-orderable tuples.
    let err = Value::atom(atoms.div_by_zero);
    let bad_tup = Value::Tuple(vec![Value::Bool(true), Value::Str("bad".to_owned())]);
    let unit_tup = Value::Tuple(vec![Value::Unit]);
    let nested_num = Value::Tuple(vec![
        Value::Int(Int::from(1)),
        Value::Tuple(vec![
            Value::F64(CanonF64::new(2.5)),
            Value::Int(Int::from(3)),
        ]),
    ]);
    assert_eq!(
        eval_prim_scalar(Prim::Min, &[err.clone(), bad_tup.clone()], atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Min })
    );
    assert_eq!(
        eval_prim_scalar(Prim::Max, &[bad_tup.clone(), err.clone()], atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Max })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Min,
            vec![err.clone(), bad_tup],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Min })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Min,
            vec![
                Value::Tuple(vec![
                    Value::Int(Int::from(1)),
                    Value::F64(CanonF64::new(2.0))
                ]),
                Value::Tuple(vec![
                    Value::F64(CanonF64::new(1.0)),
                    Value::Int(Int::from(2))
                ]),
            ],
            None,
            FoldPolicy::Default,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Min })
    );
    assert_eq!(
        eval_prim_scalar(Prim::Lt, &[err.clone(), unit_tup], atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Lt })
    );
    assert_eq!(
        eval_prim_scalar(Prim::Min, &[err.clone(), nested_num], atoms),
        Ok(err)
    );

    // Iterative disjoint_union_maps handles deep 4,000-level nesting without stack overflow.
    let mut left = BTreeMap::new();
    left.insert(Value::Int(Int::from(1)), Value::Int(Int::from(10)));
    let mut right = BTreeMap::new();
    right.insert(Value::Int(Int::from(2)), Value::Int(Int::from(20)));
    for _ in 0..4_000 {
        let mut nl = BTreeMap::new();
        nl.insert(Value::Int(Int::from(0)), Value::Family(left));
        left = nl;
        let mut nr = BTreeMap::new();
        nr.insert(Value::Int(Int::from(0)), Value::Family(right));
        right = nr;
    }
    let merged = disjoint_union_maps(left, right).unwrap();
    assert_eq!(merged.len(), 1);
}
