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
