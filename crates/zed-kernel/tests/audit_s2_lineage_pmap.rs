//! Slice 02 audit regressions: `S2-12` lineage FactAddr, `S2-13` surface_eq, `S2-14` lazy queries, `S2-37`/`S2-41` PMap & ports.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    BuiltinAtoms, Closure, DiscardMode, EvalConfig, FactAddr, FamilyId, GuardPos, IntRange,
    KernelError, KeyPath, MemoryPorts, PortHost, PortOp, Prim, Term, TermArena, TermId, Value,
    eval, eval_with_ports, eval_with_provenance, term_node_digest, try_surface_eq,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn s2_12_13_14_lineage_surface_eq_and_demand_honest_queries() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let log_port = interner.intern("log");
    let ack = interner.intern("_ack");
    let mut arena = TermArena::new();

    // S2-12: Two unrelated families sharing key `[0]` (`1 div 0` vs `42`) preserve `#divByZero` in BOTH orders.
    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let forty_two = int_lit(&mut arena, 42);
    let dom1 = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: false,
    });
    let div0 = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![one, zero],
    });
    let fam_bad = arena.alloc(Term::Fam {
        domain: dom1,
        key_var: k,
        body: div0,
    });
    let fam_ok = arena.alloc(Term::Fam {
        domain: dom1,
        key_var: k,
        body: forty_two,
    });
    let kp0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    for pair in [
        arena.alloc(Term::Tuple(vec![fam_bad, fam_ok])),
        arena.alloc(Term::Tuple(vec![fam_ok, fam_bad])),
    ] {
        let mut ports = MemoryPorts::new();
        let seed = KeyPath::root().digest(&interner);
        let (_, lin) = eval_with_provenance(
            &arena,
            pair,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
            term_node_digest(&arena, pair, seed),
        )
        .unwrap();
        assert_eq!(lin.entries_at(&kp0).len(), 2);
        assert_eq!(lin.failures(), vec![(kp0.clone(), atoms.div_by_zero)]);
        assert_eq!(lin.failures_by_addr().len(), 1);
        let addr = lin.failures_by_addr()[0].0.clone();
        assert!(lin.get_addr(&addr).is_some());
        assert_eq!(lin.trace_back_addr(&addr), vec![kp0.clone()]);
        assert!(lin.downstream_addrs_of(&kp0).is_empty());
    }

    // S2-13: Canonical key equality on Family, IEEE value equality, deep lazy materialization, closure TypeMismatch.
    let nan_key_fam = Value::Family(BTreeMap::from([(
        Value::F64(CanonF64::new(f64::NAN)),
        Value::Int(Int::from(1)),
    )]));
    let neg0_key_fam = Value::Family(BTreeMap::from([(
        Value::F64(CanonF64::new(-0.0)),
        Value::Int(Int::from(1)),
    )]));
    let pos0_key_fam = Value::Family(BTreeMap::from([(
        Value::F64(CanonF64::new(0.0)),
        Value::Int(Int::from(1)),
    )]));
    let neg0_val_fam = Value::Family(BTreeMap::from([(
        Value::Int(Int::from(1)),
        Value::F64(CanonF64::new(-0.0)),
    )]));
    let pos0_val_fam = Value::Family(BTreeMap::from([(
        Value::Int(Int::from(1)),
        Value::F64(CanonF64::new(0.0)),
    )]));
    assert_eq!(try_surface_eq(&nan_key_fam, &nan_key_fam), Some(true));
    assert_eq!(try_surface_eq(&neg0_key_fam, &pos0_key_fam), Some(false));
    assert_eq!(try_surface_eq(&neg0_val_fam, &pos0_val_fam), Some(true));

    let cl = Value::Closure(Closure {
        params: vec![k],
        body: zero,
        captures: BTreeMap::new(),
    });
    let cl_t = arena.alloc(Term::Lit(cl));
    let cl_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![cl_t, cl_t],
    });
    assert_eq!(
        eval(&arena, cl_eq, &mut BTreeMap::new(), atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Eq })
    );

    // Nested lazy family inside Tuple compares equal to identical lazy family.
    let nested_pair = arena.alloc(Term::Tuple(vec![fam_ok, one]));
    let nested_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![nested_pair, nested_pair],
    });
    assert_eq!(
        eval(&arena, nested_eq, &mut BTreeMap::new(), atoms),
        Ok(Value::Bool(true))
    );

    // S2-14: `count`, `last`, `MapGet` NEVER evaluate unselected entries!
    let ten = int_lit(&mut arena, 10);
    let five = int_lit(&mut arena, 5);
    let ninety_nine = int_lit(&mut arena, 99);
    let dom10 = arena.alloc(Term::Range {
        start: zero,
        end: Some(ten),
        inclusive: false,
    });
    let k_var = arena.alloc(Term::Var(k));
    let log_k = arena.alloc(Term::Port(PortOp::Push {
        port: log_port,
        key: None,
        value: k_var,
    }));
    let logged_body = arena.alloc(Term::Let {
        name: ack,
        value: log_k,
        body: k_var,
    });
    let lazy_logged = arena.alloc(Term::Fam {
        domain: dom10,
        key_var: k,
        body: logged_body,
    });

    // `count` evaluates ZERO entries!
    let mut ports = MemoryPorts::new();
    ports.add_log(log_port);
    let count_t = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![lazy_logged],
    });
    assert_eq!(
        eval_with_ports(
            &arena,
            count_t,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default()
        )
        .unwrap(),
        Value::Int(Int::from(10))
    );
    assert!(ports.canonical_values(log_port).is_empty());

    // `last` evaluates ONLY key 9!
    let mut ports = MemoryPorts::new();
    ports.add_log(log_port);
    let last_t = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![lazy_logged],
    });
    assert_eq!(
        eval_with_ports(
            &arena,
            last_t,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default()
        )
        .unwrap(),
        Value::Int(Int::from(9))
    );
    assert_eq!(
        ports.canonical_values(log_port),
        vec![Value::Int(Int::from(9))]
    );

    // `MapGet` evaluates ONLY key 5 (and ZERO keys on miss 99)!
    let mut ports = MemoryPorts::new();
    ports.add_log(log_port);
    let get5 = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![lazy_logged, five],
    });
    let get99 = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![lazy_logged, ninety_nine],
    });
    let pair_get = arena.alloc(Term::Tuple(vec![get5, get99]));
    assert_eq!(
        eval_with_ports(
            &arena,
            pair_get,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default()
        )
        .unwrap(),
        Value::Tuple(vec![Value::Int(Int::from(5)), Value::atom(atoms.not_found)])
    );
    assert_eq!(
        ports.canonical_values(log_port),
        vec![Value::Int(Int::from(5))]
    );

    // Silence unused imports that are exercised in the pmap/gen test below.
    let _ = (
        FactAddr::new,
        FamilyId(0),
        GuardPos::Before,
        IntRange::open,
        DiscardMode::Shallow,
        Rat::zero(),
    );
}

#[test]
fn s2_37_41_pmap_rotations_drop_cache_and_ports_pending_counts() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let m = interner.intern("m");
    let mut arena = TermArena::new();

    // Exercise LL, RR, LR, RL rotations, overwrite, delete (leaf, 1-child, 2-child, missing), first/last/count.
    let mut cur = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let keys = [50, 20, 80, 10, 30, 70, 90, 25, 27, 75, 72, 5, 1, 95, 99, 20];
    for &k in &keys {
        let kt = int_lit(&mut arena, k);
        let vt = int_lit(&mut arena, k * 10);
        cur = arena.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![cur, kt, vt],
        });
    }
    for &rm in &[20, 80, 50, 1, 99, 999] {
        let rt = int_lit(&mut arena, rm);
        cur = arena.alloc(Term::Prim {
            prim: Prim::MapRemove,
            args: vec![cur, rt],
        });
    }
    let m_var = arena.alloc(Term::Var(m));
    let k75 = int_lit(&mut arena, 75);
    let k50 = int_lit(&mut arena, 50);
    let first_t = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![m_var],
    });
    let last_t = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![m_var],
    });
    let count_t = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![m_var],
    });
    let get75 = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_var, k75],
    });
    let get50 = arena.alloc(Term::Prim {
        prim: Prim::MapGet,
        args: vec![m_var, k50],
    });
    let tup = arena.alloc(Term::Tuple(vec![first_t, last_t, count_t, get75, get50]));
    let checks = arena.alloc(Term::Let {
        name: m,
        value: cur,
        body: tup,
    });
    assert_eq!(
        eval(&arena, checks, &mut BTreeMap::new(), atoms),
        Ok(Value::Tuple(vec![
            Value::Int(Int::from(50)),
            Value::Int(Int::from(950)),
            Value::Int(Int::from(10)),
            Value::Int(Int::from(750)),
            Value::atom(atoms.not_found),
        ]))
    );

    // Exercise MemoryPorts O(1) pending_count across capacity, rollback, and take_tx.
    let mut ports = MemoryPorts::new();
    let p = interner.intern("cap");
    ports.add_output(p, zed_kernel::Commutes::All, Some(1));
    let mk = ports.begin_tx();
    assert_eq!(
        ports
            .push(p, None, Value::Int(Int::from(1)), &[], atoms)
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(p, None, Value::Int(Int::from(2)), &[], atoms)
            .unwrap(),
        Value::atom(atoms.full)
    );
    ports.rollback_tx(mk);
    let mk2 = ports.begin_tx();
    assert_eq!(
        ports
            .push(p, None, Value::Int(Int::from(3)), &[], atoms)
            .unwrap(),
        Value::atom(atoms.ok)
    );
    let taken = ports.take_tx(mk2);
    assert_eq!(taken.len(), 1);
    ports.apply_committed(taken, atoms).unwrap();
    assert_eq!(ports.canonical_values(p), vec![Value::Int(Int::from(3))]);
}
