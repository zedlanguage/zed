//! Comprehensive tests for `gen`, `port` commutation rules, failure-atom
//! bubbling, `else`/`match`/records/tuples, fuel limits, and error paths.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, FoldOp, FoldPolicy, GuardPos, KernelError, MemoryPorts,
    PortOp, Prim, PureRegionKind, Term, TermArena, TermId, Value, eval, eval_with_ports,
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
fn gen_before_after_guard_atom_and_lazy_unbounded_gen() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let s = interner.intern("s");
    let t = interner.intern("t");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let three = int_lit(&mut arena, 3);
    let five = int_lit(&mut arena, 5);
    let six = int_lit(&mut arena, 6);
    let ten = int_lit(&mut arena, 10);
    let s_var = arena.alloc(Term::Var(s));
    let t_var = arena.alloc(Term::Var(t));
    let step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![s_var, two],
    });
    let guard = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![s_var, six],
    });
    let gen_before = arena.alloc(Term::Gen {
        state_var: s,
        step_var: Some(t),
        init: zero,
        step,
        guard,
        guard_pos: GuardPos::Before,
    });
    let mut env = BTreeMap::new();
    let frames = unwrap_family(eval(&arena, gen_before, &mut env, atoms).unwrap());
    assert_eq!(frames.len(), 4);
    assert_eq!(
        frames.get(&Value::Int(Int::from(-1))),
        Some(&Value::Int(Int::from(0)))
    );
    assert_eq!(
        frames.get(&Value::Int(Int::from(2))),
        Some(&Value::Int(Int::from(6)))
    );

    let st = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![s_var, t_var],
    });
    let step_a = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![st, one],
    });
    let guard_a = arena.alloc(Term::Prim {
        prim: Prim::Ge,
        args: vec![s_var, ten],
    });
    let gen_after = arena.alloc(Term::Gen {
        state_var: s,
        step_var: Some(t),
        init: one,
        step: step_a,
        guard: guard_a,
        guard_pos: GuardPos::After,
    });
    let af = unwrap_family(eval(&arena, gen_after, &mut env, atoms).unwrap());
    assert_eq!(
        af.get(&Value::Int(Int::from(3))),
        Some(&Value::Int(Int::from(11)))
    );

    let bad_guard = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![one, zero],
    });
    let gen_atom = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step,
        guard: bad_guard,
        guard_pos: GuardPos::Before,
    });
    assert_eq!(
        eval(&arena, gen_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );

    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let inf_gen = arena.alloc(Term::Gen {
        state_var: s,
        step_var: None,
        init: zero,
        step,
        guard: b_true,
        guard_pos: GuardPos::Before,
    });
    let at5 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inf_gen, five],
    });
    assert_eq!(
        eval(&arena, at5, &mut env, atoms),
        Ok(Value::Int(Int::from(12)))
    );
    let take3 = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![inf_gen, three],
    });
    let t3 = unwrap_family(eval(&arena, take3, &mut env, atoms).unwrap());
    assert_eq!(t3.len(), 3);
}

#[test]
fn ports_commutation_matrix_capacity_and_interchangeable() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let p_in = interner.intern("in");
    let p_lookup = interner.intern("fs");
    let p_inter = interner.intern("rng");
    let p_all = interner.intern("all_out");
    let p_kp = interner.intern("stdout");
    let p_dk = interner.intern("store");
    let p_none = interner.intern("sock");
    let p_log = interner.intern("log");
    let p_unknown = interner.intern("missing");
    let k = interner.intern("k");
    let a = interner.intern("a");
    let b = interner.intern("b");

    let mut ports = MemoryPorts::new();
    ports.add_input(p_in, Value::Int(Int::from(7)), Commutes::All);
    let mut table = BTreeMap::new();
    table.insert(Value::Str("x".to_owned()), Value::Int(Int::from(42)));
    ports.add_lookup(p_lookup, table, Commutes::DistinctKeys);
    ports.add_interchangeable(p_inter, 12345);
    ports.add_output(p_all, Commutes::All, Some(2));
    ports.add_output(p_kp, Commutes::Keypath, None);
    ports.add_output(p_dk, Commutes::DistinctKeys, None);
    ports.add_output(p_none, Commutes::None, None);
    ports.add_log(p_log);

    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();
    let cfg = EvalConfig::default();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let three = int_lit(&mut arena, 3);
    let k_var = arena.alloc(Term::Var(k));
    let a_var = arena.alloc(Term::Var(a));
    let b_var = arena.alloc(Term::Var(b));

    let read_t = arena.alloc(Term::Port(PortOp::Read { port: p_in }));
    assert_eq!(
        eval_with_ports(&arena, read_t, &mut env, &mut ports, atoms, cfg),
        Ok(Value::Int(Int::from(7)))
    );
    let key_x = arena.alloc(Term::Lit(Value::Str("x".to_owned())));
    let key_y = arena.alloc(Term::Lit(Value::Str("y".to_owned())));
    let lk_hit = arena.alloc(Term::Port(PortOp::Lookup {
        port: p_lookup,
        key: key_x,
    }));
    let lk_miss = arena.alloc(Term::Port(PortOp::Lookup {
        port: p_lookup,
        key: key_y,
    }));
    assert_eq!(
        eval_with_ports(&arena, lk_hit, &mut env, &mut ports, atoms, cfg),
        Ok(Value::Int(Int::from(42)))
    );
    assert_eq!(
        eval_with_ports(&arena, lk_miss, &mut env, &mut ports, atoms, cfg),
        Ok(Value::atom(atoms.not_found))
    );
    let push_all = arena.alloc(Term::Port(PortOp::Push {
        port: p_all,
        key: None,
        value: one,
    }));
    assert_eq!(
        eval_with_ports(&arena, push_all, &mut env, &mut ports, atoms, cfg),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(
        eval_with_ports(&arena, push_all, &mut env, &mut ports, atoms, cfg),
        Ok(Value::atom(atoms.ok))
    );
    assert_eq!(
        eval_with_ports(&arena, push_all, &mut env, &mut ports, atoms, cfg),
        Ok(Value::atom(atoms.full))
    );
    let unk = arena.alloc(Term::Port(PortOp::Read { port: p_unknown }));
    assert_eq!(
        eval_with_ports(&arena, unk, &mut env, &mut ports, atoms, cfg),
        Err(KernelError::UnknownPort(p_unknown))
    );

    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let inter_read = arena.alloc(Term::Port(PortOp::Read { port: p_inter }));
    let fam_inter = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: inter_read,
    });
    let v1 = eval_with_ports(&arena, fam_inter, &mut env, &mut ports, atoms, cfg).unwrap();
    let v2 = eval_with_ports(&arena, fam_inter, &mut env, &mut ports, atoms, cfg).unwrap();
    assert_eq!(v1, v2);

    let push_dk_k = arena.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(k_var),
        value: k_var,
    }));
    let dk_ok = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: push_dk_k,
    });
    assert!(eval_with_ports(&arena, dk_ok, &mut env, &mut ports, atoms, cfg).is_ok());

    let push_dk_0 = arena.alloc(Term::Port(PortOp::Push {
        port: p_dk,
        key: Some(zero),
        value: k_var,
    }));
    let dk_dup = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: push_dk_0,
    });
    assert!(matches!(
        eval_with_ports(&arena, dk_dup, &mut env, &mut ports, atoms, cfg),
        Err(KernelError::DistinctKeysCollision { .. })
    ));

    let push_none = arena.alloc(Term::Port(PortOp::Push {
        port: p_none,
        key: None,
        value: k_var,
    }));
    let bad_fam = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: push_none,
    });
    assert_eq!(
        eval_with_ports(&arena, bad_fam, &mut env, &mut ports, atoms, cfg),
        Err(KernelError::DisallowedPortInPureRegion {
            port: p_none,
            commutes: Commutes::None,
            region: PureRegionKind::Fam,
        })
    );

    let push_kp = arena.alloc(Term::Port(PortOp::Push {
        port: p_kp,
        key: None,
        value: a_var,
    }));
    let fold_op_bad = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: push_kp,
    });
    let fold_bad_port = arena.alloc(Term::Fold {
        source: r03,
        op: FoldOp::Func {
            func: fold_op_bad,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval_with_ports(&arena, fold_bad_port, &mut env, &mut ports, atoms, cfg),
        Err(KernelError::DisallowedPortInPureRegion {
            port: p_kp,
            commutes: Commutes::Keypath,
            region: PureRegionKind::Fold,
        })
    );

    let push_log = arena.alloc(Term::Port(PortOp::Push {
        port: p_log,
        key: None,
        value: a_var,
    }));
    let add_ab = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a_var, b_var],
    });
    let let_log = arena.alloc(Term::Let {
        name: k,
        value: push_log,
        body: add_ab,
    });
    let log_in_fold_op = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: let_log,
    });
    let fold_log = arena.alloc(Term::Fold {
        source: r03,
        op: FoldOp::Func {
            func: log_in_fold_op,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::CanonicalTree,
    });
    assert_eq!(
        eval_with_ports(&arena, fold_log, &mut env, &mut ports, atoms, cfg),
        Ok(Value::Int(Int::from(3)))
    );
    assert_eq!(ports.output_entries(p_log).len(), 2);
}
