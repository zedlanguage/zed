//! Deep adversarial soundness, determinism, crafted-ZIR panic resistance, and
//! `gen_eval` coverage closure tests for `zed-kernel`.

use std::collections::BTreeMap;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, CompensatedSum, EvalConfig, ExactSum, FamilyArena, FixKind, FixSchedule,
    GuardPos, IntRange, KernelError, MemoryPorts, ParBoolOp, Prim, SurfaceOrdering, Term,
    TermArena, TermId, Value, eval, eval_prim_scalar, eval_with_ports, ieee_order, interval_set,
    surface_eq, surface_max, surface_min, surface_order, try_surface_eq, type_test,
};

fn make_atoms() -> (Interner, BuiltinAtoms) {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    (interner, atoms)
}

#[test]
fn gen_eval_guard_before_error_and_after_step_error() {
    let (mut interner, atoms) = make_atoms();
    let s = interner.intern("s");
    let missing = interner.intern("unbound_var_in_gen");

    // 1. GuardPos::Before where the guard expression errors (UnboundVar) -> hits gen_eval L94 Err branch.
    let mut arena = TermArena::new();
    let init = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let step = arena.alloc(Term::Var(s));
    let bad_guard = arena.alloc(Term::Var(missing));
    let gen_before = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init,
        step,
        guard: bad_guard,
        guard_pos: GuardPos::Before,
    });
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let root_before = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_before, zero],
    });
    let mut env = BTreeMap::new();
    let err = eval(&arena, root_before, &mut env, atoms).expect_err("expected guard error");
    assert_eq!(err, KernelError::UnboundVar(missing));

    // 2. GuardPos::After where the step expression errors (UnboundVar) -> hits gen_eval L112 Err branch.
    let mut arena2 = TermArena::new();
    let init2 = arena2.alloc(Term::Lit(Value::Int(Int::from(0))));
    let bad_step = arena2.alloc(Term::Var(missing));
    let ok_guard = arena2.alloc(Term::Lit(Value::Bool(true)));
    let gen_after = arena2.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: init2,
        step: bad_step,
        guard: ok_guard,
        guard_pos: GuardPos::After,
    });
    let zero2 = arena2.alloc(Term::Lit(Value::Int(Int::from(0))));
    let root_after = arena2.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_after, zero2],
    });
    let mut env2 = BTreeMap::new();
    let err2 = eval(&arena2, root_after, &mut env2, atoms).expect_err("expected step error");
    assert_eq!(err2, KernelError::UnboundVar(missing));
}

#[test]
fn gen_eval_nested_fix_undefined_dep_propagates_cleanly() {
    let (mut interner, atoms) = make_atoms();
    let f_var = interner.intern("f");
    let k_var = interner.intern("k");
    let g_var = interner.intern("g");
    let gk_var = interner.intern("gk");
    let s_var = interner.intern("s");

    // Outer definedness fix `f` on 0..2:
    //   f[0] = 42
    //   f[1] = (inner fix g on 0..1 where g[0] = (gen s = 0 step f[0] until true)[0])[0]
    // When evaluating f[1] first, `f` is active, inner `g` sets fix_discovery = g,
    // and inside `gen`'s step expression `f[0]` triggers `EvalOutcome::UndefinedDep { fix_id: f, key: 0 }`,
    // exercising `gen_eval.rs` L191 (`EvalOutcome::UndefinedDep => Err(EvalBreak::UndefinedDep)`).
    let mut arena = TermArena::new();
    let dom_outer = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(0),
        Int::from(2),
    ))));
    let dom_inner = arena.alloc(Term::Lit(Value::Range(IntRange::half_open(
        Int::from(0),
        Int::from(1),
    ))));
    let lit0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let lit1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let lit42 = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    let lit_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let empty_fam = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));

    let f_ref = arena.alloc(Term::Var(f_var));
    let read_f0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_ref, lit0],
    });
    let gen_term = arena.alloc(Term::Gen {
        state_var: s_var,
        step_var: None,
        init: lit0,
        step: read_f0,
        guard: lit_true,
        guard_pos: GuardPos::After,
    });
    let read_gen0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_term, lit0],
    });
    let inner_fix = arena.alloc(Term::Fix {
        self_var: g_var,
        init: empty_fam,
        step: read_gen0,
        kind: FixKind::Definedness {
            key_var: gk_var,
            domain: Some(dom_inner),
        },
    });
    let read_inner0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_fix, lit0],
    });
    let k_ref = arena.alloc(Term::Var(k_var));
    let k_is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_ref, lit0],
    });
    let outer_step = arena.alloc(Term::If {
        cond: k_is_0,
        then_br: lit42,
        else_br: read_inner0,
    });
    let outer_fix = arena.alloc(Term::Fix {
        self_var: f_var,
        init: empty_fam,
        step: outer_step,
        kind: FixKind::Definedness {
            key_var: k_var,
            domain: Some(dom_outer),
        },
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_fix, lit1],
    });

    for schedule in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 7 },
    ] {
        let mut env = BTreeMap::new();
        let mut ports = MemoryPorts::new();
        let cfg = EvalConfig {
            fuel: Some(100_000),
            fix_schedule: schedule,
        };
        let out = eval_with_ports(&arena, root, &mut env, &mut ports, atoms, cfg)
            .expect("nested fix + gen should resolve f[0] then f[1]");
        assert_eq!(out, Value::Int(Int::from(42)));
    }
}

#[test]
fn euclidean_div_mod_and_i64_min_arbitrary_precision_soundness() {
    let (_, atoms) = make_atoms();
    let i = |n: i64| Value::Int(Int::from(n));

    // Euclidean division & modulo: -7 = (-3)*3 + 2, remainder always in [0, d).
    assert_eq!(
        eval_prim_scalar(Prim::Div, &[i(-7), i(3)], atoms),
        Ok(i(-3))
    );
    assert_eq!(eval_prim_scalar(Prim::Mod, &[i(-7), i(3)], atoms), Ok(i(2)));
    // Div by 0 returns #divByZero; negative divisors follow Euclidean semantics;
    // Mod requires strictly positive divisor (divisor <= 0 returns #divByZero).
    assert_eq!(
        eval_prim_scalar(Prim::Div, &[i(7), i(0)], atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Div, &[i(7), i(-3)], atoms),
        Ok(i(-2))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Div, &[i(-7), i(-3)], atoms),
        Ok(i(3))
    );
    for bad_mod in [0, -1, -3, i64::MIN] {
        assert_eq!(
            eval_prim_scalar(Prim::Mod, &[i(7), i(bad_mod)], atoms),
            Ok(Value::atom(atoms.div_by_zero))
        );
    }

    // i64::MIN negation and abs must promote cleanly without overflow/panic.
    let neg_min = eval_prim_scalar(Prim::Neg, &[i(i64::MIN)], atoms).expect("neg i64::MIN");
    let abs_min = eval_prim_scalar(Prim::Abs, &[i(i64::MIN)], atoms).expect("abs i64::MIN");
    let expected_pos = Value::Int(Int::from(i128::from(i64::MAX) + 1));
    assert_eq!(neg_min, expected_pos);
    assert_eq!(abs_min, expected_pos);

    // Exact Rat division by zero returns #divByZero.
    let r_one = Value::Rat(Rat::from_int(Int::from(1)));
    let r_zero = Value::Rat(Rat::from_int(Int::from(0)));
    assert_eq!(
        eval_prim_scalar(Prim::FDiv, &[r_one, r_zero], atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
}

#[test]
fn ieee754_nan_signed_zero_inf_and_exact_sum_invariants() {
    let pos_zero = Value::F64(CanonF64::new(0.0));
    let neg_zero = Value::F64(CanonF64::new(-0.0));
    let nan_a = Value::F64(CanonF64::new(f64::from_bits(0x7ff8_0000_0000_0001)));
    let nan_b = Value::F64(CanonF64::new(f64::from_bits(0xfff8_0000_0000_0123)));

    // Canonical equality & totalOrder: all NaNs canonicalize equal; -0.0 < +0.0.
    assert_eq!(nan_a, nan_b);
    assert!(neg_zero < pos_zero);

    // Surface IEEE equality: -0.0 == 0.0, NaN != NaN.
    assert!(surface_eq(&neg_zero, &pos_zero));
    assert!(!surface_eq(&nan_a, &nan_b));
    assert_eq!(
        ieee_order(&neg_zero, &pos_zero),
        Some(SurfaceOrdering::Equal)
    );
    assert_eq!(
        surface_order(&neg_zero, &pos_zero),
        Some(SurfaceOrdering::Less)
    );
    assert_eq!(surface_min(&neg_zero, &pos_zero), Some(neg_zero.clone()));
    assert_eq!(surface_max(&neg_zero, &pos_zero), Some(pos_zero.clone()));
    assert_eq!(surface_min(&nan_a, &pos_zero), Some(nan_a.clone()));
    assert_eq!(surface_max(&pos_zero, &nan_a), Some(nan_a.clone()));

    // Closures reject surface equality (returns None).
    let clo = Value::Closure(zed_kernel::Closure {
        params: vec![SymId(1)],
        body: TermId(0),
        captures: BTreeMap::new(),
    });
    assert_eq!(try_surface_eq(&clo, &clo), None);

    // ExactSum & CompensatedSum: empty identity is -0.0; +Inf + -Inf = canonical NaN;
    // large + tiny - large cancels without catastrophic loss in ExactSum.
    let empty_exact = ExactSum::new().finish();
    assert_eq!(empty_exact.get().to_bits(), (-0.0_f64).to_bits());

    let mut exact = ExactSum::new();
    exact.push(1e100);
    exact.push(1.0);
    exact.push(-1e100);
    assert_eq!(exact.finish(), CanonF64::new(1.0));

    let mut inf_cancel = ExactSum::new();
    inf_cancel.push(f64::INFINITY);
    inf_cancel.push(f64::NEG_INFINITY);
    assert!(inf_cancel.finish().get().is_nan());

    let mut comp = CompensatedSum::new();
    comp.push(f64::INFINITY);
    comp.push(f64::NEG_INFINITY);
    assert!(comp.finish().is_some_and(|v| v.get().is_nan()));
}

#[test]
fn parallel_bool_determinism_and_failure_atom_merging() {
    let (_, atoms) = make_atoms();
    let mut arena = TermArena::new();
    let t_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let t_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let t_div0 = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let t_oob = arena.alloc(Term::Lit(Value::atom(atoms.out_of_bounds)));

    // Short-circuit ParBool::Or with true absorbs trailing failure atom.
    let par_or_sc = arena.alloc(Term::ParBool {
        op: ParBoolOp::Or,
        full_scan: false,
        operands: vec![t_true, t_div0],
    });
    assert_eq!(
        eval(&arena, par_or_sc, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );

    // Full-scan ParBool::And deterministically reports the leftmost failure atom.
    let par_and_full = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t_div0, t_oob],
    });
    let res1 = eval(&arena, par_and_full, &mut BTreeMap::new(), atoms).expect("par_and_full");
    assert_eq!(res1, Value::atom(atoms.div_by_zero));
    let par_and_rev = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: true,
        operands: vec![t_oob, t_div0],
    });
    let res2 = eval(&arena, par_and_rev, &mut BTreeMap::new(), atoms).expect("par_and_rev");
    assert_eq!(res2, Value::atom(atoms.out_of_bounds));

    // Binary Prim::And merges distinct failure atoms into order-invariant #errs.
    let m1 = eval_prim_scalar(
        Prim::And,
        &[
            Value::atom(atoms.div_by_zero),
            Value::atom(atoms.out_of_bounds),
        ],
        atoms,
    )
    .expect("and merge 1");
    let m2 = eval_prim_scalar(
        Prim::And,
        &[
            Value::atom(atoms.out_of_bounds),
            Value::atom(atoms.div_by_zero),
        ],
        atoms,
    )
    .expect("and merge 2");
    assert_eq!(m1, m2);
    assert!(matches!(m1, Value::Atom { name, .. } if name == atoms.errs));

    // Short-circuit ParBool::And with false returns false deterministically.
    let par_and_sc = arena.alloc(Term::ParBool {
        op: ParBoolOp::And,
        full_scan: false,
        operands: vec![t_false, t_div0],
    });
    assert_eq!(
        eval(&arena, par_and_sc, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(false))
    );
}

#[test]
fn crafted_zir_malformed_descriptors_and_fuel_exhaustion_never_panic() {
    let (_, atoms) = make_atoms();
    let fams = FamilyArena::new();

    // Invalid TermId returns Err(KernelError::InvalidTerm), never panics.
    let arena = TermArena::new();
    let err = eval(&arena, TermId(999_999), &mut BTreeMap::new(), atoms)
        .expect_err("invalid TermId must error");
    assert_eq!(err, KernelError::InvalidTerm(TermId(999_999)));

    // Malformed ZEDIS interval-set binary descriptors return None (no panic).
    assert_eq!(interval_set::decode_spec_bytes(b""), None);
    assert_eq!(
        interval_set::decode_spec_bytes(b"BADMAGIC\x00\x00\x00\x00\x00\x00\x00\x00"),
        None
    );
    let mut adjacent = Vec::new();
    adjacent.extend_from_slice(interval_set::KERNEL_INTERVAL_SET_MAGIC);
    adjacent.extend_from_slice(&[0, 0, 0, 0]);
    adjacent.extend_from_slice(&2u32.to_le_bytes());
    adjacent.extend_from_slice(&1i64.to_le_bytes());
    adjacent.extend_from_slice(&5i64.to_le_bytes());
    adjacent.extend_from_slice(&6i64.to_le_bytes());
    adjacent.extend_from_slice(&10i64.to_le_bytes());
    assert_eq!(interval_set::decode_spec_bytes(&adjacent), None);

    // Malformed ZEDTY type-test binary descriptors: cyclic DAG (node 0 = Not(0)) must be rejected.
    let mut cyclic = Vec::new();
    cyclic.extend_from_slice(type_test::KERNEL_TYPE_TEST_MAGIC);
    cyclic.push(0); // flags
    cyclic.extend_from_slice(&0u32.to_le_bytes()); // root = 0
    cyclic.extend_from_slice(&1u32.to_le_bytes()); // count = 1
    cyclic.push(14); // Not
    cyclic.extend_from_slice(&0u32.to_le_bytes()); // child = 0 (self-cycle)
    assert!(type_test::eval_type_test(&fams, &cyclic, &Value::Unit).is_err());

    // Extreme interval set: [i64::MIN, i64::MAX] cardinality = 2^64 (exact u128, no overflow).
    let full = [(i64::MIN, i64::MAX)];
    assert_eq!(
        interval_set::kernel_intervals_total_len(&full),
        Int::from(1u128 << 64)
    );
    assert_eq!(
        interval_set::kernel_intervals_diff(&full, &[(i64::MIN, i64::MAX)]),
        Vec::<(i64, i64)>::new()
    );

    // Deep trampoline evaluation (20,000 nested Lets) runs iteratively with zero stack overflow,
    // and tight fuel budget fails deterministically with OutOfFuel.
    let mut deep_arena = TermArena::new();
    let x = SymId(10);
    let mut cur = deep_arena.alloc(Term::Var(x));
    let lit1 = deep_arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    for _ in 0..20_000 {
        cur = deep_arena.alloc(Term::Let {
            name: x,
            value: lit1,
            body: cur,
        });
    }
    let mut ports = MemoryPorts::new();
    let ok = eval_with_ports(
        &deep_arena,
        cur,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig {
            fuel: Some(200_000),
            fix_schedule: FixSchedule::Pull,
        },
    )
    .expect("20k deep Let chain must not overflow stack");
    assert_eq!(ok, Value::Int(Int::from(1)));

    let oom = eval_with_ports(
        &deep_arena,
        cur,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig {
            fuel: Some(100),
            fix_schedule: FixSchedule::Pull,
        },
    )
    .expect_err("tight fuel must return OutOfFuel");
    assert_eq!(oom, KernelError::OutOfFuel);
}
