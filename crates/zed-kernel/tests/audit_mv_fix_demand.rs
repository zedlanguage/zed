//! Multi-vendor cross-review regressions for `zed-kernel`:
//! `A2-01`, `C2-01`, `A2-02`, `A2-03`/`C2-13`, `A2-04`, `A2-06`/`C2-02`,
//! `A2-15`, `A2-16`, `A2-21`.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, FixKind, FixSchedule, GuardPos, IntRange,
    KernelError, KeyPath, MemoryPorts, PortEntry, PortOp, Prim, PureRegionKind, ReindexWitness,
    Term, TermArena, Value, eval, eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> zed_kernel::TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn a2_01_bounded_port_capacity_in_fix_all_schedules() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let k = interner.intern("k");
    let p = interner.intern("p");
    let mut arena = TermArena::new();

    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let z0 = int_lit(&mut arena, 0);
    let z1 = int_lit(&mut arena, 1);
    let z2 = int_lit(&mut arena, 2);
    let z3 = int_lit(&mut arena, 3);
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z3),
        inclusive: false,
    });
    let fv = arena.alloc(Term::Var(f));
    let kv = arena.alloc(Term::Var(k));
    let is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, z0],
    });
    let is_1 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, z1],
    });
    let push0 = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: None,
        value: z0,
    }));
    let push1 = arena.alloc(Term::Port(PortOp::Push {
        port: p,
        key: None,
        value: z1,
    }));
    let f0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, z0],
    });
    let f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, z1],
    });
    let pair = arena.alloc(Term::Tuple(vec![f0, f1]));
    let br1 = arena.alloc(Term::If {
        cond: is_1,
        then_br: push1,
        else_br: pair,
    });
    let step = arena.alloc(Term::If {
        cond: is_0,
        then_br: push0,
        else_br: br1,
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: f,
        init: empty,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_t, z2],
    });

    let expected_val = Value::Tuple(vec![Value::atom(atoms.ok), Value::atom(atoms.full)]);
    let expected_entries = vec![PortEntry {
        keypath: vec![Value::Int(Int::from(0))],
        key: None,
        value: Value::Int(Int::from(0)),
    }];

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 7 },
        FixSchedule::Chaotic { seed: 42 },
    ] {
        let mut ports = MemoryPorts::new();
        ports.add_output(p, Commutes::All, Some(1));
        let mut env = BTreeMap::new();
        let val = eval_with_ports(
            &arena,
            root,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .unwrap();
        assert_eq!(val, expected_val, "schedule={sched:?}");
        assert_eq!(
            ports.output_entries(p),
            expected_entries.as_slice(),
            "schedule={sched:?}"
        );
    }
}

#[test]
fn c2_01_compound_pending_and_nested_definedness_fix() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let g = interner.intern("g");
    let k = interner.intern("k");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let go = interner.intern("go");
    let p_sym = interner.intern("p");

    // Reproducer A: tail-recursive closure with `(a, 0) in done` inside DefinednessFix.
    let mut arena = TermArena::new();
    let z0 = int_lit(&mut arena, 0);
    let z1 = int_lit(&mut arena, 1);
    let z2 = int_lit(&mut arena, 2);
    let z10 = int_lit(&mut arena, 10);
    let mut done_map = BTreeMap::new();
    done_map.insert(
        Value::Tuple(vec![Value::Int(Int::from(0)), Value::Int(Int::from(0))]),
        Value::Unit,
    );
    let done_lit = arena.alloc(Term::Lit(Value::Family(done_map)));
    let av = arena.alloc(Term::Var(a));
    let bv = arena.alloc(Term::Var(b));
    let gov = arena.alloc(Term::Var(go));
    let pair_a0 = arena.alloc(Term::Tuple(vec![av, z0]));
    let in_done = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![pair_a0, done_lit],
    });
    let a_m1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![av, z1],
    });
    let b_p1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![bv, z1],
    });
    let rec_call = arena.alloc(Term::App {
        callee: gov,
        args: vec![a_m1, b_p1],
    });
    let go_body = arena.alloc(Term::If {
        cond: in_done,
        then_br: bv,
        else_br: rec_call,
    });
    let go_lam = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: go_body,
    });
    // Use definedness fix for `go` too? Better: self-passing Y-style via `fix go_f` or closure
    // using an inner definedness fix! Here use `fix f` with seed `{0 -> 3}` and `go(go, a, b)`.
    let self_go = interner.intern("self_go");
    let sgv = arena.alloc(Term::Var(self_go));
    let rec_self = arena.alloc(Term::App {
        callee: sgv,
        args: vec![sgv, a_m1, b_p1],
    });
    let go_self_body = arena.alloc(Term::If {
        cond: in_done,
        then_br: bv,
        else_br: rec_self,
    });
    let go_self_lam = arena.alloc(Term::Lambda {
        params: vec![self_go, a, b],
        body: go_self_body,
    });
    let _ = go_lam;

    let mut seed_map = BTreeMap::new();
    seed_map.insert(Value::Int(Int::from(0)), Value::Int(Int::from(3)));
    let seed = arena.alloc(Term::Lit(Value::Family(seed_map)));
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let fv = arena.alloc(Term::Var(f));
    let f0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, z0],
    });
    let step_call = arena.alloc(Term::App {
        callee: gov,
        args: vec![gov, f0, z10],
    });
    let fix_a = arena.alloc(Term::Fix {
        self_var: f,
        init: seed,
        step: step_call,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let q_f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_a, z1],
    });
    let root_a = arena.alloc(Term::Let {
        name: go,
        value: go_self_lam,
        body: q_f1,
    });

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 19 },
    ] {
        for fuel in [Some(500), None] {
            let mut ports = MemoryPorts::new();
            let mut env = BTreeMap::new();
            let val = eval_with_ports(
                &arena,
                root_a,
                &mut env,
                &mut ports,
                atoms,
                EvalConfig {
                    fuel,
                    fix_schedule: sched,
                },
            )
            .unwrap();
            assert_eq!(
                val,
                Value::Int(Int::from(13)),
                "sched={sched:?} fuel={fuel:?}"
            );
        }
    }

    // Reproducer B: nested `DefinednessFix` `g[(a, b)]` invoked with `(f[0], 10)` from outer `fix f`.
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let pv = arena.alloc(Term::Var(p_sym));
    let gv = arena.alloc(Term::Var(g));
    let pa = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![pv, z0],
    });
    let pb = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![pv, z1],
    });
    let pa_zero = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![pa, z0],
    });
    let pa_m1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![pa, z1],
    });
    let pb_p1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![pb, z1],
    });
    let next_p = arena.alloc(Term::Tuple(vec![pa_m1, pb_p1]));
    let g_rec = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gv, next_p],
    });
    let g_step = arena.alloc(Term::If {
        cond: pa_zero,
        then_br: pb,
        else_br: g_rec,
    });
    let inner_fix = arena.alloc(Term::Fix {
        self_var: g,
        init: empty_m,
        step: g_step,
        kind: FixKind::Definedness {
            key_var: p_sym,
            domain: None,
        },
    });
    let outer_pair = arena.alloc(Term::Tuple(vec![f0, z10]));
    let outer_step = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_fix, outer_pair],
    });
    let fix_b = arena.alloc(Term::Fix {
        self_var: f,
        init: seed,
        step: outer_step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let root_b = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_b, z1],
    });

    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 31 },
    ] {
        let mut ports = MemoryPorts::new();
        let mut env = BTreeMap::new();
        let val = eval_with_ports(
            &arena,
            root_b,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig {
                fuel: Some(2_000),
                fix_schedule: sched,
            },
        )
        .unwrap();
        assert_eq!(val, Value::Int(Int::from(13)), "nested fix sched={sched:?}");
    }
}

#[test]
fn a2_02_shared_memoized_producer_keypath_schedule_invariance() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let g = interner.intern("g");
    let j = interner.intern("j");
    let k = interner.intern("k");
    let under = interner.intern("_");
    let log_p = interner.intern("log");
    let mut arena = TermArena::new();

    let z0 = int_lit(&mut arena, 0);
    let z1 = int_lit(&mut arena, 1);
    let z2 = int_lit(&mut arena, 2);
    let z3 = int_lit(&mut arena, 3);
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let dom1 = arena.alloc(Term::Range {
        start: z0,
        end: Some(z1),
        inclusive: false,
    });
    let dom3 = arena.alloc(Term::Range {
        start: z0,
        end: Some(z3),
        inclusive: false,
    });
    let jv = arena.alloc(Term::Var(j));
    let push_j = arena.alloc(Term::Port(PortOp::Push {
        port: log_p,
        key: None,
        value: jv,
    }));
    let g_body = arena.alloc(Term::Let {
        name: under,
        value: push_j,
        body: jv,
    });
    let g_fam = arena.alloc(Term::Fam {
        domain: dom1,
        key_var: j,
        body: g_body,
    });
    let gv = arena.alloc(Term::Var(g));
    let fv = arena.alloc(Term::Var(f));
    let kv = arena.alloc(Term::Var(k));
    let is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, z0],
    });
    let f1 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, z1],
    });
    let f2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, z2],
    });
    let sum12 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![f1, f2],
    });
    let g0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gv, z0],
    });
    let step = arena.alloc(Term::If {
        cond: is_0,
        then_br: sum12,
        else_br: g0,
    });
    let fix_t = arena.alloc(Term::Fix {
        self_var: f,
        init: empty_m,
        step,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(dom3),
        },
    });
    let f0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_t, z0],
    });
    let root = arena.alloc(Term::Let {
        name: g,
        value: g_fam,
        body: f0,
    });

    // Producer `g` was defined at root scope, so its logged entry has keypath `[0]`,
    // never consumer key `[1, 0]` or `[2, 0]`.
    let expected_entries = vec![PortEntry {
        keypath: vec![Value::Int(Int::from(0))],
        key: None,
        value: Value::Int(Int::from(0)),
    }];
    for sched in [
        FixSchedule::Pull,
        FixSchedule::Rounds,
        FixSchedule::Chaotic { seed: 3 },
        FixSchedule::Chaotic { seed: 11 },
    ] {
        let mut ports = MemoryPorts::new();
        ports.add_log(log_p);
        let mut env = BTreeMap::new();
        let val = eval_with_ports(
            &arena,
            root,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig {
                fuel: None,
                fix_schedule: sched,
            },
        )
        .unwrap();
        assert_eq!(val, Value::Int(Int::from(0)), "sched={sched:?}");
        assert_eq!(
            ports.output_entries(log_p),
            expected_entries.as_slice(),
            "sched={sched:?}"
        );
    }
}

#[test]
fn a2_03_c2_13_take_slice_demand_and_empty_slice() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let f = interner.intern("f");
    let k = interner.intern("k");
    let mut arena = TermArena::new();

    let z0 = int_lit(&mut arena, 0);
    let z2 = int_lit(&mut arena, 2);
    let z7 = int_lit(&mut arena, 7);
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fv = arena.alloc(Term::Var(f));
    let kv = arena.alloc(Term::Var(k));
    let self_read = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, kv],
    });
    let bad_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: empty_m,
        step: self_read,
        kind: FixKind::Definedness {
            key_var: k,
            domain: None,
        },
    });
    let bad_lookup = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![bad_fix, z0],
    });
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let is_0 = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![kv, z0],
    });
    let body = arena.alloc(Term::If {
        cond: is_0,
        then_br: z7,
        else_br: bad_lookup,
    });
    let fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body,
    });
    let tk2 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![fam, z2],
    });
    let at0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tk2, z0],
    });
    let has0 = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![z0, tk2],
    });
    // Empty slice `Slice(fam, 2, 2)` must never open or force `fam` (even cyclic `bad_lookup`).
    let all_bad = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: bad_lookup,
    });
    let empty_sl = arena.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![all_bad, z2, z2],
    });
    let root = arena.alloc(Term::Tuple(vec![at0, has0, empty_sl]));
    let mut env = BTreeMap::new();
    let res = eval(&arena, root, &mut env, atoms).unwrap();
    assert_eq!(
        res,
        Value::Tuple(vec![
            Value::Int(Int::from(7)),
            Value::Bool(true),
            Value::Family(BTreeMap::new()),
        ])
    );
}

#[test]
fn a2_04_lattice_join_pure_region_and_invoked_closure_eager_push() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let a = interner.intern("a");
    let b = interner.intern("b");
    let k = interner.intern("k");
    let h = interner.intern("h");
    let out_p = interner.intern("out_none");
    let mut arena = TermArena::new();

    let z0 = int_lit(&mut arena, 0);
    let z2 = int_lit(&mut arena, 2);
    let xv = arena.alloc(Term::Var(x));
    let av = arena.alloc(Term::Var(a));
    let bv = arena.alloc(Term::Var(b));
    let push_a = arena.alloc(Term::Port(PortOp::Push {
        port: out_p,
        key: None,
        value: av,
    }));
    let join_body = arena.alloc(Term::Let {
        name: interner.intern("_"),
        value: push_a,
        body: bv,
    });
    let join_fn = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: join_body,
    });
    let fix_lat = arena.alloc(Term::Fix {
        self_var: x,
        init: z0,
        step: xv,
        kind: FixKind::Lattice { join: join_fn },
    });
    let mut ports = MemoryPorts::new();
    ports.add_output(out_p, Commutes::None, None);
    let err = eval_with_ports(
        &arena,
        fix_lat,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    )
    .unwrap_err();
    assert_eq!(
        err,
        KernelError::DisallowedPortInPureRegion {
            port: out_p,
            commutes: Commutes::None,
            region: PureRegionKind::Fix,
        }
    );

    // Invoked captured closure inside `fam` pushing to a `#keypath` port eagerly runs!
    let log_kp = interner.intern("kp_port");
    let kv = arena.alloc(Term::Var(k));
    let push_v = arena.alloc(Term::Port(PortOp::Push {
        port: log_kp,
        key: None,
        value: av,
    }));
    let helper_lam = arena.alloc(Term::Lambda {
        params: vec![a],
        body: push_v,
    });
    let hv = arena.alloc(Term::Var(h));
    let call_h = arena.alloc(Term::App {
        callee: hv,
        args: vec![kv],
    });
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let fam_call = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body: call_h,
    });
    // Wrap in `let _unused = fam_call in 99` so only eager materialization executes `push_v`!
    let z99 = int_lit(&mut arena, 99);
    let let_fam = arena.alloc(Term::Let {
        name: interner.intern("_unused"),
        value: fam_call,
        body: z99,
    });
    let root_eager = arena.alloc(Term::Let {
        name: h,
        value: helper_lam,
        body: let_fam,
    });
    let mut ports2 = MemoryPorts::new();
    ports2.add_output(log_kp, Commutes::Keypath, None);
    let v = eval_with_ports(
        &arena,
        root_eager,
        &mut BTreeMap::new(),
        &mut ports2,
        atoms,
        EvalConfig::default(),
    )
    .unwrap();
    assert_eq!(v, Value::Int(Int::from(99)));
    assert_eq!(
        ports2.canonical_values(log_kp),
        vec![Value::Int(Int::from(0)), Value::Int(Int::from(1))]
    );
}

#[test]
fn a2_06_c2_02_deep_tuple_and_chained_lazy_views_stack_safe() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // 20,000-deep nested `Tuple` constructed via `TermArena`, evaluated, cloned, compared, and iteratively dropped.
    let depth = 20_000usize;
    let mut arena = TermArena::new();
    let mut cur = arena.alloc(Term::Lit(Value::Unit));
    for _ in 0..depth {
        cur = arena.alloc(Term::Tuple(vec![cur]));
    }
    let res = eval(&arena, cur, &mut BTreeMap::new(), atoms).unwrap();
    let cloned = res.clone();
    assert_eq!(res, cloned);
    res.drop_iterative();
    cloned.drop_iterative();

    // 20,000 chained lazy `Map` views built inside `Gen` and indexed/materialized without stack overflow.
    let st = interner.intern("st");
    let t = interner.intern("t");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let mut arena2 = TermArena::new();
    let z0 = int_lit(&mut arena2, 0);
    let z1 = int_lit(&mut arena2, 1);
    let lim = int_lit(&mut arena2, depth as i64);
    let dom1 = arena2.alloc(Term::Range {
        start: z0,
        end: Some(z1),
        inclusive: false,
    });
    let stv = arena2.alloc(Term::Var(st));
    let tv = arena2.alloc(Term::Var(t));
    let vv = arena2.alloc(Term::Var(v));
    let kv = arena2.alloc(Term::Var(k));
    let v_p1 = arena2.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vv, z1],
    });
    let step = arena2.alloc(Term::Reindex {
        source: stv,
        key_var: k,
        val_var: Some(v),
        new_key: kv,
        new_val: Some(v_p1),
        witness: ReindexWitness::Identity,
    });
    let guard = arena2.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![tv, lim],
    });
    let gen_t = arena2.alloc(Term::Gen {
        state_var: st,
        step_var: Some(t),
        init: dom1,
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let last_view = arena2.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![gen_t],
    });
    let at0 = arena2.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![last_view, z0],
    });
    let got = eval(&arena2, at0, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(got, Value::Int(Int::from(depth as i64)));
}

#[test]
fn a2_15_a2_16_a2_21_range_eq_discard_miss_fuel_unwind_and_gen_i64_max() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    // A2-15(1): extensional `IntRange` equality, ordering, hashing, and KeyPath::digest.
    let r_half = IntRange::half_open(Int::from(0), Int::from(2));
    let r_closed = IntRange::closed(Int::from(0), Int::from(1));
    assert_eq!(r_half, r_closed);
    assert_eq!(
        KeyPath::from_value(&Value::Range(r_half.clone())).digest(&interner),
        KeyPath::from_value(&Value::Range(r_closed.clone())).digest(&interner)
    );
    let emp1 = IntRange::half_open(Int::from(5), Int::from(2));
    let emp2 = IntRange::closed(Int::from(9), Int::from(1));
    assert_eq!(emp1, emp2);
    assert_eq!(
        KeyPath::from_value(&Value::Range(emp1)).digest(&interner),
        KeyPath::from_value(&Value::Range(emp2)).digest(&interner)
    );

    // A2-15(2): `Discard` over an interval domain reports `#notFound` both before & after materialization.
    let k = interner.intern("k");
    let v = interner.intern("v");
    let d_sym = interner.intern("d");
    let mut arena = TermArena::new();
    let z0 = int_lit(&mut arena, 0);
    let z2 = int_lit(&mut arena, 2);
    let z9 = int_lit(&mut arena, 9);
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let disc = arena.alloc(Term::Discard {
        source: dom,
        key_var: k,
        val_var: v,
        pred: b_true,
        mode: DiscardMode::Shallow,
    });
    let dv = arena.alloc(Term::Var(d_sym));
    let miss_before = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dv, z9],
    });
    let force_mat = arena.alloc(Term::Prim {
        prim: Prim::OrderedValues,
        args: vec![dv],
    });
    let miss_after = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dv, z9],
    });
    let tup = arena.alloc(Term::Tuple(vec![miss_before, force_mat, miss_after]));
    let root_d = arena.alloc(Term::Let {
        name: d_sym,
        value: disc,
        body: tup,
    });
    let res_d = eval(&arena, root_d, &mut BTreeMap::new(), atoms).unwrap();
    assert_eq!(
        res_d,
        Value::Tuple(vec![
            Value::atom(atoms.not_found),
            Value::Family(BTreeMap::from([
                (Value::Int(Int::from(0)), Value::Int(Int::from(0))),
                (Value::Int(Int::from(1)), Value::Int(Int::from(1))),
            ])),
            Value::atom(atoms.not_found),
        ])
    );

    // A2-16: `OutOfFuel` inside `Let` unwinds and restores caller `env`.
    let x = interner.intern("x");
    let y = interner.intern("y");
    let mut env = BTreeMap::new();
    env.insert(x, Value::Int(Int::from(77)));
    let x_var = arena.alloc(Term::Var(x));
    let body_chain = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![x_var, z2],
    });
    let let_y = arena.alloc(Term::Let {
        name: y,
        value: z9,
        body: body_chain,
    });
    let let_x = arena.alloc(Term::Let {
        name: x,
        value: z0,
        body: let_y,
    });
    let mut ports = MemoryPorts::new();
    let err = eval_with_ports(
        &arena,
        let_x,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig {
            fuel: Some(3),
            fix_schedule: FixSchedule::Pull,
        },
    )
    .unwrap_err();
    assert_eq!(err, KernelError::OutOfFuel);
    assert_eq!(env.get(&x), Some(&Value::Int(Int::from(77))));
    assert!(!env.contains_key(&y));

    // A2-21: `At(g, i64::MAX)` and `ContainsKey(i64::MAX, g)` on stopped `Gen` do not overflow.
    let st = interner.intern("st");
    let b_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let max_i = arena.alloc(Term::Lit(Value::Int(Int::from(i64::MAX))));
    let stopped_gen = arena.alloc(Term::Gen {
        state_var: st,
        step_var: None,
        init: z0,
        step: z0,
        guard: b_false,
        guard_pos: GuardPos::Before,
    });
    let g_at_max = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![stopped_gen, max_i],
    });
    let g_has_max = arena.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![max_i, stopped_gen],
    });
    let g_pair = arena.alloc(Term::Tuple(vec![g_at_max, g_has_max]));
    assert_eq!(
        eval(&arena, g_pair, &mut BTreeMap::new(), atoms).unwrap(),
        Value::Tuple(vec![Value::atom(atoms.out_of_bounds), Value::Bool(false),])
    );
}
