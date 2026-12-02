//! Slice 02 audit regressions: `S2-01` active-fix guards & `S2-02` transactional rollback.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, FixKind, FixSchedule, FoldOp, FoldPolicy, KernelError, MemoryPorts,
    PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval, eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn s2_01_active_fix_views_folds_cycles_and_dynamic_branches() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena = TermArena::new();

    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let four = int_lit(&mut arena, 4);
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(four),
        inclusive: false,
    });
    let f_var = arena.alloc(Term::Var(f));
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let v_plus_1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![v_var, one],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: f_var,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(v_plus_1),
        witness: ReindexWitness::Identity,
    });

    // 1) Self-read via `.map` -> UndefinedCycle (never stack overflow).
    let step_map = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![mapped, k_var],
    });
    // 2) Self-read via `self >< (+)` -> UndefinedCycle.
    let step_fold = arena.alloc(Term::Fold {
        source: f_var,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(zero),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    // 3) Self-read via `count(self)` and `self == self` -> UndefinedCycle.
    let step_count = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![f_var],
    });
    let step_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![f_var, f_var],
    });

    for step in [step_map, step_fold, step_count, step_eq] {
        let fix_t = arena.alloc(Term::Fix {
            self_var: f,
            init: empty,
            step,
            kind: FixKind::Definedness {
                key_var: k,
                domain: Some(dom),
            },
        });
        let ask0 = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![fix_t, zero],
        });
        for sched in [
            FixSchedule::Pull,
            FixSchedule::Rounds,
            FixSchedule::Chaotic { seed: 9 },
        ] {
            let mut ports = MemoryPorts::new();
            let err = eval_with_ports(
                &arena,
                ask0,
                &mut BTreeMap::new(),
                &mut ports,
                atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: sched,
                },
            )
            .unwrap_err();
            assert!(
                matches!(err, KernelError::UndefinedCycle { .. }),
                "expected UndefinedCycle for {sched:?}, got {err:?}"
            );
        }
    }

    // 4) Unbounded active fix streamed via fold returns UnboundedFamily("fix").
    let unb_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: step_fold,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let ask_unb = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![unb_fix, zero],
    });
    assert_eq!(
        eval(&arena, ask_unb, &mut BTreeMap::new(), atoms),
        Err(KernelError::UnboundedFamily("fold"))
    );
    let step_first = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![f_var],
    });
    let unb_first_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: step_first,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let ask_unb_first = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![unb_first_fix, zero],
    });
    assert_eq!(
        eval(&arena, ask_unb_first, &mut BTreeMap::new(), atoms),
        Err(KernelError::UnboundedFamily("fix"))
    );

    // 5) Non-cyclic chain through `.map` view over active fix + dynamic `if` with false-branch cycle.
    let k_sub_1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![k_var, one],
    });
    let prev_via_map = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![mapped, k_sub_1],
    });
    let is_k0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, zero],
    });
    let chain_step = arena.alloc(Term::If {
        cond: is_k0,
        then_br: zero,
        else_br: prev_via_map,
    });
    let big = int_lit(&mut arena, 400);
    let big_dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(big),
        inclusive: true,
    });
    let chain_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: chain_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(big_dom),
        },
    });
    let ask_big = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![chain_fix, big],
    });
    assert_eq!(
        eval(&arena, ask_big, &mut BTreeMap::new(), atoms),
        Ok(Value::Int(Int::from(400)))
    );

    // Dynamic branch: k == 0 -> 0; k == 1 -> if f[0] == 0 { 10 } else { f[1] } (no false cycle!).
    let ten = int_lit(&mut arena, 10);
    let read0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, zero],
    });
    let read1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, one],
    });
    let cond0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![read0, zero],
    });
    let dyn_br = arena.alloc(Term::If {
        cond: cond0,
        then_br: ten,
        else_br: read1,
    });
    let dyn_step = arena.alloc(Term::If {
        cond: is_k0,
        then_br: zero,
        else_br: dyn_br,
    });
    let dyn_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step: dyn_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let ask1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dyn_fix, one],
    });
    assert_eq!(
        eval(&arena, ask1, &mut BTreeMap::new(), atoms),
        Ok(Value::Int(Int::from(10)))
    );
}

#[test]
fn s2_02_rollback_undoes_memoized_caches_and_preserves_port_pushes() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let g = interner.intern("g");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let log_port = interner.intern("log");
    let ack = interner.intern("_ack");
    let tmp1 = interner.intern("_t1");
    let tmp2 = interner.intern("_t2");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let four = int_lit(&mut arena, 4);
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(four),
        inclusive: false,
    });

    // Shared lazy `g = fam(0..<4, k -> { log.push(k); k * 10 })` read BEFORE `f[k - 1]`.
    let push_k = arena.alloc(Term::Port(PortOp::Push {
        port: log_port,
        key: None,
        value: k_var,
    }));
    let ten = int_lit(&mut arena, 10);
    let k10 = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![k_var, ten],
    });
    let g_body = arena.alloc(Term::Let {
        name: ack,
        value: push_k,
        body: k10,
    });
    let g_fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: g_body,
    });

    // Outer `fix f`: seed {0 -> 0}; step reads `g[k]` FIRST, then `f[k - 1]`.
    let mut seed = BTreeMap::new();
    seed.insert(Value::Int(Int::from(0)), Value::Int(Int::from(0)));
    let seed_t = arena.alloc(Term::Lit(Value::Family(seed)));
    let f_var = arena.alloc(Term::Var(f));
    let g_var = arena.alloc(Term::Var(g));
    let read_gk = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![g_var, k_var],
    });
    let k_m1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![k_var, one],
    });
    let read_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_var, k_m1],
    });
    let tmp1_var = arena.alloc(Term::Var(tmp1));
    let add_vals = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![tmp1_var, read_prev],
    });
    let step = arena.alloc(Term::Let {
        name: tmp1,
        value: read_gk,
        body: add_vals,
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: f,
        init: seed_t,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let tmp2_var = arena.alloc(Term::Var(tmp2));
    let at_two = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tmp2_var, two],
    });
    let at_one = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tmp2_var, one],
    });
    let pair_21 = arena.alloc(Term::Tuple(vec![at_two, at_one]));
    let let_fix_21 = arena.alloc(Term::Let {
        name: tmp2,
        value: fix_t,
        body: pair_21,
    });
    let ask_2_then_1 = arena.alloc(Term::Let {
        name: g,
        value: g_fam,
        body: let_fix_21,
    });
    let pair_12 = arena.alloc(Term::Tuple(vec![at_one, at_two]));
    let let_fix_12 = arena.alloc(Term::Let {
        name: tmp2,
        value: fix_t,
        body: pair_12,
    });
    let ask_1_then_2 = arena.alloc(Term::Let {
        name: g,
        value: g_fam,
        body: let_fix_12,
    });
    let _ = v_var;

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 13 },
    ] {
        let mut ports_a = MemoryPorts::new();
        ports_a.add_log(log_port);
        let val_a = eval_with_ports(
            &arena,
            ask_2_then_1,
            &mut BTreeMap::new(),
            &mut ports_a,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .unwrap();
        assert_eq!(
            val_a,
            Value::Tuple(vec![Value::Int(Int::from(30)), Value::Int(Int::from(10))])
        );
        // Key 2's speculative cache of `g[2]` MUST be rolled back so retry re-emits log(2)!
        assert_eq!(
            ports_a.canonical_values(log_port),
            vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]
        );

        let mut ports_b = MemoryPorts::new();
        ports_b.add_log(log_port);
        let val_b = eval_with_ports(
            &arena,
            ask_1_then_2,
            &mut BTreeMap::new(),
            &mut ports_b,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .unwrap();
        assert_eq!(
            val_b,
            Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(30))])
        );
        assert_eq!(
            ports_b.canonical_values(log_port),
            vec![Value::Int(Int::from(1)), Value::Int(Int::from(2))]
        );
    }
}

#[test]
fn nested_definedness_fix_undef_dep_rolls_back_journaled_caches_preserving_ports() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let outer = interner.intern("outer");
    let inner = interner.intern("inner");
    let h = interner.intern("h");
    let k = interner.intern("k");
    let j = interner.intern("j");
    let log_port = interner.intern("log");
    let ack = interner.intern("_ack");
    let t0 = interner.intern("_t0");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let five = int_lit(&mut arena, 5);
    let hundred = int_lit(&mut arena, 100);
    let k_var = arena.alloc(Term::Var(k));
    let j_var = arena.alloc(Term::Var(j));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: true,
    });

    // Shared `h = fam(0..=1, k -> { log <- k; k + 100 })`.
    let push_k = arena.alloc(Term::Port(PortOp::Push {
        port: log_port,
        key: None,
        value: k_var,
    }));
    let k_plus_100 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![k_var, hundred],
    });
    let h_body = arena.alloc(Term::Let {
        name: ack,
        value: push_k,
        body: k_plus_100,
    });
    let h_fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: h_body,
    });

    // Inner definedness fix over `j in 0..=1`:
    //   j == 0 => h[0]  (journals `h.defined[0] = 100` and buffers `log <- 0`)
    //   j == 1 => let _t0 = inner[0] in _t0 + outer[1]
    // Outer definedness fix over `k in 0..=1`:
    //   k == 0 => inner[1]  (hits `UndefinedDep(outer, 1)` after `inner[0]` finishes)
    //   k == 1 => 5
    let empty_seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let outer_var = arena.alloc(Term::Var(outer));
    let inner_var = arena.alloc(Term::Var(inner));
    let h_var = arena.alloc(Term::Var(h));
    let t0_var = arena.alloc(Term::Var(t0));

    let h_at_0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![h_var, zero],
    });
    let inner_at_0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_var, zero],
    });
    let outer_at_1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_var, one],
    });
    let sum_t0_o1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t0_var, outer_at_1],
    });
    let inner_1_body = arena.alloc(Term::Let {
        name: t0,
        value: inner_at_0,
        body: sum_t0_o1,
    });
    let j_is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![j_var, zero],
    });
    let inner_step = arena.alloc(Term::If {
        cond: j_is_0,
        then_br: h_at_0,
        else_br: inner_1_body,
    });
    let fix_inner = arena.alloc(Term::Fix {
        self_var: inner,
        init: empty_seed,
        step: inner_step,
        kind: FixKind::Definedness {
            key_var: j,
            domain: Some(dom),
        },
    });
    let ask_inner_1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_inner, one],
    });
    let k_is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_var, zero],
    });
    let outer_step = arena.alloc(Term::If {
        cond: k_is_0,
        then_br: ask_inner_1,
        else_br: five,
    });
    let fix_outer = arena.alloc(Term::Fix {
        self_var: outer,
        init: empty_seed,
        step: outer_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let ask_outer_0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_outer, zero],
    });
    let root = arena.alloc(Term::Let {
        name: h,
        value: h_fam,
        body: ask_outer_0,
    });

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 7 },
    ] {
        let mut ports = MemoryPorts::new();
        ports.add_log(log_port);
        let val = eval_with_ports(
            &arena,
            root,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .expect("nested fix must converge");
        assert_eq!(val, Value::Int(Int::from(105)));
        assert_eq!(
            ports.canonical_values(log_port),
            vec![Value::Int(Int::from(0))],
            "schedule {sched:?} lost port push on inner UndefinedDep retry"
        );
    }
}
