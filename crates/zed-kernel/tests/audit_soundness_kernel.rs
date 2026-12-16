//! Adversarial soundness, determinism, and coverage-closing tests for `zed-kernel`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FixKind, FixSchedule, FuncFuelEntry, FuncFuelTable,
    GuardPos, KernelError, MemoryPorts, Prim, Term, TermArena, Value, eval,
};
use zed_num::{CanonF64, Int};

#[test]
fn numeric_bigint_div_i64_min_neg_one_mod_pow_and_nan_canonicalization() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    let min_val = arena.alloc(Term::Lit(Value::Int(Int::from(i64::MIN))));
    let neg_one = arena.alloc(Term::Lit(Value::Int(Int::from(-1))));
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let div_term = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![min_val, neg_one],
    });
    let expected = Value::Int(Int::from(i128::from(i64::MAX) + 1));
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, div_term, &mut env, atoms),
        Ok(expected),
        "i64::MIN / -1 must produce exact BigInt 2^63 without overflow"
    );

    let div_zero = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![two, zero],
    });
    assert_eq!(
        eval(&arena, div_zero, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );

    let mod_neg = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![two, neg_one],
    });
    assert_eq!(
        eval(&arena, mod_neg, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );

    let nan_a = Value::F64(CanonF64::new(f64::from_bits(0x7ff8_0000_0000_0001)));
    let nan_b = Value::F64(CanonF64::new(f64::from_bits(0xfff8_0000_0000_1234)));
    assert_eq!(
        nan_a, nan_b,
        "all NaN payloads must canonicalize identically"
    );
}

#[test]
fn apply_closure_with_fuel_seq_sort_boundary_exhausted_and_trace() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let f = interner.intern("f");
    let fuel_err = interner.intern("fuelExhausted");

    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let two_flag = arena.alloc(Term::Lit(Value::Int(Int::from(4))));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let rng = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let vx = arena.alloc(Term::Var(x));
    let key_body = arena.alloc(Term::Prim {
        prim: Prim::Neg,
        args: vec![vx],
    });
    let key_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: key_body,
    });
    let sorted = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![rng, two_flag, key_lam],
    });
    let first_sorted = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![sorted],
    });

    // 1. SeqSort with fueled key function and value_trace exercises apply_closure_with_fuel
    //    PushBoundary + trace_var_bind + exit_fuel_boundary.
    let mut table = FuncFuelTable::new();
    table.fn_bodies.insert(
        key_body,
        FuncFuelEntry {
            scc_id: 7,
            limit: 4,
            exhaust_atom: fuel_err,
        },
    );
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_fuel(table)
    .with_value_trace(64);
    assert_eq!(sess.eval(first_sorted), Ok(Value::Int(Int::from(3))));

    // 2. Re-entry exhaustion inside SeqSort's apply_closure_with_fuel (same SCC, limit 0).
    let vf = arena.alloc(Term::Var(f));
    let inner_body = arena.alloc(Term::Prim {
        prim: Prim::Neg,
        args: vec![vx],
    });
    let inner_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: inner_body,
    });
    let outer_body = arena.alloc(Term::Prim {
        prim: Prim::SeqSort,
        args: vec![rng, two_flag, inner_lam],
    });
    let outer_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: outer_body,
    });
    let call_outer = arena.alloc(Term::App {
        callee: vf,
        args: vec![zero],
    });
    let root = arena.alloc(Term::Let {
        name: f,
        value: outer_lam,
        body: call_outer,
    });
    let mut table2 = FuncFuelTable::new();
    table2.fn_bodies.insert(
        outer_body,
        FuncFuelEntry {
            scc_id: 1,
            limit: 0,
            exhaust_atom: fuel_err,
        },
    );
    table2.fn_bodies.insert(
        inner_body,
        FuncFuelEntry {
            scc_id: 1,
            limit: 0,
            exhaust_atom: fuel_err,
        },
    );
    let mut ports2 = MemoryPorts::new();
    let mut sess2 = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
    )
    .with_interner(&interner)
    .with_func_fuel(table2)
    .with_value_trace(64);
    assert_eq!(sess2.eval(root), Ok(Value::atom(fuel_err)));
}

#[test]
fn definedness_fix_gen_step_undefined_dep_and_cycle_and_trace() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let k = interner.intern("k");
    let x = interner.intern("x");

    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let ten = arena.alloc(Term::Lit(Value::Int(Int::from(10))));
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let r02 = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let vf = arena.alloc(Term::Var(f));
    let vk = arena.alloc(Term::Var(k));
    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));

    // Generator whose `step` reads f[0] twice (exercises `UndefinedDep` in `gen_eval.rs`
    // and duplicate-dep dedup in `fix.rs::register_deferred`).
    let read_f0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![vf, zero],
    });
    let read_f0_dup = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![read_f0, read_f0],
    });
    let gen_step_dep = arena.alloc(Term::Gen {
        state_var: x,
        step_var: None,
        init: zero,
        step: read_f0_dup,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    let gen_at1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gen_step_dep, one],
    });
    let is_zero = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![vk, zero],
    });
    let step_body = arena.alloc(Term::If {
        cond: is_zero,
        then_br: ten,
        else_br: gen_at1,
    });

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 42 },
    ] {
        let fx = arena.alloc(Term::Fix {
            self_var: f,
            init: empty,
            step: step_body,
            kind: FixKind::Definedness {
                key_var: k,
                domain: Some(r02),
            },
        });
        let q = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![fx, one],
        });
        let mut ports = MemoryPorts::new();
        let cfg = EvalConfig {
            fix_schedule: sched,
            ..EvalConfig::default()
        };
        let mut sess = EvalSession::new(&arena, BTreeMap::new(), &mut ports, atoms, cfg)
            .with_interner(&interner)
            .with_value_trace(64);
        assert_eq!(sess.eval(q), Ok(Value::Int(Int::from(20))));
    }

    // Mutual undefined cycle (k=0 -> f[1], k=1 -> f[0]) must fail closed with UndefinedCycle.
    let read_f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![vf, one],
    });
    let cyc_step = arena.alloc(Term::If {
        cond: is_zero,
        then_br: read_f1,
        else_br: read_f0,
    });
    let cyc_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: cyc_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r02),
        },
    });
    let cyc_q = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![cyc_fix, zero],
    });
    let mut env = BTreeMap::new();
    assert!(matches!(
        eval(&arena, cyc_q, &mut env, atoms),
        Err(KernelError::UndefinedCycle { .. })
    ));
}
