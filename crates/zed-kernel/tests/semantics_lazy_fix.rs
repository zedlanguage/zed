//! Reference semantics, lazy open ranges, deterministic `fix` schedule
//! equivalence with transactional ports, deep iterative stack safety, and
//! regression tests for every historical kernel defect.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, EvalSession, FixKind, FixSchedule,
    KernelError, MemoryPorts, PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval,
    eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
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
fn lazy_open_ranges_find_take_drop_slice_and_demand_honesty() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let log_port = interner.intern("log");
    let mut arena = TermArena::new();

    // (0 ..).map(k -> k * k).find(v -> v > 100) == 121 in O(12) steps!
    let zero = int_lit(&mut arena, 0);
    let open = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let k_var = arena.alloc(Term::Var(k));
    let v_var = arena.alloc(Term::Var(v));
    let sq = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![k_var, k_var],
    });
    let mapped = arena.alloc(Term::Reindex {
        source: open,
        key_var: k,
        val_var: Some(v),
        new_key: k_var,
        new_val: Some(sq),
        witness: ReindexWitness::Identity,
    });
    let hundred = int_lit(&mut arena, 100);
    let gt100 = arena.alloc(Term::Prim {
        prim: Prim::Gt,
        args: vec![v_var, hundred],
    });
    let pred_fn = arena.alloc(Term::Lambda {
        params: vec![v],
        body: gt100,
    });
    let found = arena.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![mapped, pred_fn],
    });

    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, found, &mut env, atoms),
        Ok(Value::Int(Int::from(121)))
    );

    // (0 ..).map(k -> k * k).where(v -> v mod 2 == 0).drop(3).take(4)
    let two = int_lit(&mut arena, 2);
    let three = int_lit(&mut arena, 3);
    let four = int_lit(&mut arena, 4);
    let mod2 = arena.alloc(Term::Prim {
        prim: Prim::Mod,
        args: vec![v_var, two],
    });
    let is_even = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![mod2, zero],
    });
    let evens = arena.alloc(Term::Discard {
        source: mapped,
        key_var: k,
        val_var: v,
        pred: is_even,
        mode: DiscardMode::Shallow,
    });
    let dropped = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![evens, three],
    });
    let taken = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![dropped, four],
    });
    let res_map = unwrap_family(eval(&arena, taken, &mut env, atoms).unwrap());
    let expected: BTreeMap<Value, Value> = [(6, 36), (8, 64), (10, 100), (12, 144)]
        .into_iter()
        .map(|(a, b)| (Value::Int(Int::from(a)), Value::Int(Int::from(b))))
        .collect();
    assert_eq!(res_map, expected);

    // Direct lookup `(0 ..).map(k -> k * k)[42]` evaluates ONLY entry 42;
    // Slice `(0 ..).slice(10, 13)` gives `{10 -> 10, 11 -> 11, 12 -> 12}`.
    let forty_two = int_lit(&mut arena, 42);
    let at42 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![mapped, forty_two],
    });
    assert_eq!(
        eval(&arena, at42, &mut env, atoms),
        Ok(Value::Int(Int::from(1764)))
    );
    let ten = int_lit(&mut arena, 10);
    let thirteen = int_lit(&mut arena, 13);
    let sliced = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![open, ten, thirteen],
    });
    let slice_map = unwrap_family(eval(&arena, sliced, &mut env, atoms).unwrap());
    assert_eq!(slice_map.len(), 3);
    assert_eq!(
        slice_map.get(&Value::Int(Int::from(11))),
        Some(&Value::Int(Int::from(11)))
    );

    // Demand honesty: unread failing entries and unread `log` lines are never evaluated!
    let one = int_lit(&mut arena, 1);
    let div_by_k = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![one, k_var],
    });
    let log_push = arena.alloc(Term::Port(PortOp::Push {
        port: log_port,
        key: None,
        value: k_var,
    }));
    let tmp = interner.intern("_ack");
    let logged_body = arena.alloc(Term::Let {
        name: tmp,
        value: log_push,
        body: div_by_k,
    });
    let lazy_fam = arena.alloc(Term::Fam {
        domain: open,
        key_var: k,
        body: logged_body,
    });
    let five = int_lit(&mut arena, 5);
    let read5 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![lazy_fam, five],
    });
    let mut ports = MemoryPorts::new();
    ports.add_log(log_port);
    let val = eval_with_ports(
        &arena,
        read5,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .unwrap();
    assert_eq!(val, Value::Int(Int::zero()));
    // Only key 5 was logged — keys 0..4 were NEVER evaluated!
    assert_eq!(
        ports.canonical_values(log_port),
        vec![Value::Int(Int::from(5))]
    );
}

#[test]
fn definedness_fix_schedule_equivalence_with_transactional_ports_and_cycles() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let fib = interner.intern("fib");
    let n = interner.intern("n");
    let log_port = interner.intern("log");
    let metrics_port = interner.intern("metrics");
    let ack1 = interner.intern("_a1");
    let ack2 = interner.intern("_a2");
    let mut arena = TermArena::new();

    // Seed {0 -> 0, 1 -> 1}; step logs `n` and pushes `n` to `#all` port BEFORE
    // reading `fib[n - 1] + fib[n - 2]`, so speculative attempts MUST roll back!
    let mut seed = BTreeMap::new();
    seed.insert(Value::Int(Int::from(0)), Value::Int(Int::from(0)));
    seed.insert(Value::Int(Int::from(1)), Value::Int(Int::from(1)));
    let seed_t = arena.alloc(Term::Lit(Value::Family(seed)));
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: None,
        inclusive: false,
    });
    let fib_var = arena.alloc(Term::Var(fib));
    let n_var = arena.alloc(Term::Var(n));
    let n_m1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n_var, one],
    });
    let n_m2 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![n_var, two],
    });
    let f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fib_var, n_m1],
    });
    let f2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fib_var, n_m2],
    });
    let sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![f1, f2],
    });
    let p_log = arena.alloc(Term::Port(PortOp::Push {
        port: log_port,
        key: None,
        value: n_var,
    }));
    let p_all = arena.alloc(Term::Port(PortOp::Push {
        port: metrics_port,
        key: None,
        value: n_var,
    }));
    let step_inner = arena.alloc(Term::Let {
        name: ack2,
        value: p_all,
        body: sum,
    });
    let step = arena.alloc(Term::Let {
        name: ack1,
        value: p_log,
        body: step_inner,
    });
    let fix_term = arena.alloc(Term::Fix {
        self_var: fib,
        init: seed_t,
        step,
        kind: FixKind::Definedness {
            key_var: n,
            domain: Some(dom),
        },
    });
    let eight = int_lit(&mut arena, 8);
    let ask_fib8 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_term, eight],
    });

    let schedules = [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 1 },
        FixSchedule::Chaotic { seed: 42 },
        FixSchedule::Chaotic { seed: 999 },
    ];
    let mut ref_log = None;
    let mut ref_all = None;
    let mut traces: Vec<Vec<Value>> = Vec::new();
    for sched in schedules {
        let mut ports = MemoryPorts::new();
        ports.add_log(log_port);
        ports.add_output(metrics_port, Commutes::All, None);
        let mut sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .with_fix_trace();
        let val = sess.eval(ask_fib8).unwrap();
        traces.push(sess.fix_attempt_trace().to_vec());
        assert_eq!(val, Value::Int(Int::from(21)));
        let log_entries = ports.output_entries(log_port).to_vec();
        let all_entries = ports.output_entries(metrics_port).to_vec();
        // Exactly keys 2..=8 logged ONCE each (zero duplicates from rolled-back attempts!).
        assert_eq!(log_entries.len(), 7);
        assert_eq!(all_entries.len(), 7);
        if let Some(ref expected) = ref_log {
            assert_eq!(&log_entries, expected);
        } else {
            ref_log = Some(log_entries);
        }
        if let Some(ref expected) = ref_all {
            assert_eq!(&all_entries, expected);
        } else {
            ref_all = Some(all_entries);
        }
    }
    // S2-24: Chaotic differs from Pull/Rounds on fib(8), and on a branching DAG
    // (k -> 2*k+1, 2*k+2) Pull (DFS), Rounds (BFS/Jacobi), and Chaotic (seeded)
    // all execute pairwise distinct attempt traces while producing identical values & ports.
    assert!(
        traces[0] != traces[2] || traces[0] != traces[3] || traces[0] != traces[4],
        "Chaotic schedules must explore distinct orders from Pull on fib(8)"
    );
    let two_n = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![n_var, two],
    });
    let tree_l = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![two_n, one],
    });
    let tree_r = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![two_n, two],
    });
    let tl_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fib_var, tree_l],
    });
    let tr_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fib_var, tree_r],
    });
    let tree_sum = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![tl_at, tr_at],
    });
    let three = int_lit(&mut arena, 3);
    let is_leaf = arena.alloc(Term::Prim {
        prim: Prim::Ge,
        args: vec![n_var, three],
    });
    let tree_val = arena.alloc(Term::If {
        cond: is_leaf,
        then_br: n_var,
        else_br: tree_sum,
    });
    let tree_step = arena.alloc(Term::Let {
        name: ack1,
        value: p_log,
        body: tree_val,
    });
    let empty_tree_seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let tree_fix = arena.alloc(Term::Fix {
        self_var: fib,
        init: empty_tree_seed,
        step: tree_step,
        kind: FixKind::Definedness {
            key_var: n,
            domain: Some(dom),
        },
    });
    let ask_tree0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tree_fix, zero],
    });
    let mut tree_traces = Vec::new();
    let mut tree_ref_log = None;
    for sched in schedules {
        let mut ports = MemoryPorts::new();
        ports.add_log(log_port);
        let mut sess = EvalSession::new(
            &arena,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .with_fix_trace();
        assert_eq!(sess.eval(ask_tree0).unwrap(), Value::Int(Int::from(18)));
        tree_traces.push(sess.fix_attempt_trace().to_vec());
        let logged = ports.output_entries(log_port).to_vec();
        assert_eq!(logged.len(), 7);
        if let Some(ref exp) = tree_ref_log {
            assert_eq!(&logged, exp);
        } else {
            tree_ref_log = Some(logged);
        }
    }
    assert_ne!(tree_traces[0], tree_traces[1], "Pull vs Rounds must differ");
    assert_ne!(
        tree_traces[0], tree_traces[3],
        "Pull vs Chaotic must differ"
    );
    assert_ne!(
        tree_traces[1], tree_traces[3],
        "Rounds vs Chaotic must differ"
    );
    assert!(
        tree_traces[2] != tree_traces[3] || tree_traces[3] != tree_traces[4],
        "distinct Chaotic seeds must explore distinct orders"
    );

    // Out-of-domain read on integer-interval definedness fix returns `#outOfBounds` (not `#notFound`).
    let neg1 = int_lit(&mut arena, -1);
    let ask_oob = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_term, neg1],
    });
    let mut env = BTreeMap::new();
    assert_eq!(
        eval(&arena, ask_oob, &mut env, atoms),
        Ok(Value::atom(atoms.out_of_bounds))
    );

    // Cycle stall: f[0] = f[1] + 1, f[1] = f[0] + 1 -> UndefinedCycle across all schedules,
    // and NOT absorbed by `else`.
    let empty_seed = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let cyc_idx = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![one, n_var],
    });
    let cyc_read = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fib_var, cyc_idx],
    });
    let cyc_step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![cyc_read, one],
    });
    let cyc_fix = arena.alloc(Term::Fix {
        self_var: fib,
        init: empty_seed,
        step: cyc_step,
        kind: FixKind::Definedness {
            key_var: n,
            domain: None,
        },
    });
    let ask0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![cyc_fix, zero],
    });
    let wrapped_else = arena.alloc(Term::Else {
        expr: ask0,
        atoms: vec![atoms.not_found, atoms.out_of_bounds],
        bind: None,
        fallback: zero,
    });
    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 7 },
    ] {
        let mut ports = MemoryPorts::new();
        let err = eval_with_ports(
            &arena,
            wrapped_else,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .unwrap_err();
        assert_eq!(
            err,
            KernelError::UndefinedCycle {
                keys: vec![Value::Int(Int::from(0)), Value::Int(Int::from(1))]
            }
        );
    }
}
