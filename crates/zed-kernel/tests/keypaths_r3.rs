//! R3-02a unit tests for `zed-kernel` keypaths, `FactAddr`, opaque `Origin`, and term hashing.

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};
use zed_span::Span;

use zed_kernel::{
    BuiltinAtoms, Closure, DiscardMode, EvalConfig, FactAddr, FamilyId, KeyPath, KeyStep,
    LineageEntry, LineageMap, MatchArm, MemoryPorts, Origin, OriginKind, Pattern, PortOp,
    ReindexWitness, Term, TermArena, TermId, Value, eval_with_provenance, term_node_digest,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn keypath_steps_moves_hashing_and_sharding() -> TestRes {
    let mut interner = Interner::new();
    let f_x = interner.intern("x");
    let a_tag = interner.intern("tag");

    let root = KeyPath::root();
    assert!(root.is_empty());
    assert_eq!(root.len(), 0);
    assert!(root.last().is_none());
    assert!(root.parent().is_none());
    assert_eq!(root.show(&interner), "[]");
    assert_eq!(root.to_key_value(), Some(Value::KeyPath(Vec::new())));

    let p1 = root
        .child(KeyStep::Key(Value::Int(Int::from(7))))
        .widen(KeyStep::Rank(2))
        .child(KeyStep::Gen(-3))
        .child(KeyStep::Wave {
            epoch: 1,
            coords: vec![4, 5],
        })
        .child(KeyStep::Field(f_x))
        .child(KeyStep::SiteRank(9))
        .child(KeyStep::SeqKey(11));

    assert_eq!(p1.len(), 7);
    assert!(!p1.is_empty());
    assert_eq!(p1.last(), Some(&KeyStep::SeqKey(11)));
    assert_eq!(KeyStep::Rank(2).show(&interner), "@2");
    assert_eq!(
        p1.show(&interner),
        "[@2, 7, gen(-3), wave(1,4,5), .x, site(9), seq(11)]"
    );
    assert!(p1.to_key_value().is_none());

    let pref = p1.prefix(2);
    assert!(p1.starts_with(&pref));
    let tail = p1.strip_prefix(&pref).ok_or("prefix should strip")?;
    assert_eq!(pref.concat(&tail), p1);
    assert_eq!(p1.truncate(2), pref);
    assert_eq!(p1.parent().ok_or("non-root parent")?.len(), 6);

    let key_only = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Int(Int::from(1))),
        KeyStep::Key(Value::Str("k".into())),
    ]);
    let kv = key_only.to_key_value().ok_or("key-only path")?;
    assert_eq!(KeyPath::from_value(&kv), key_only);
    let from_scalar = KeyPath::from_value(&Value::Int(Int::from(42)));
    assert_eq!(from_scalar.to_key_value(), Some(Value::Int(Int::from(42))));
    assert_eq!(
        from_scalar.as_slice(),
        &[KeyStep::Key(Value::Int(Int::from(42)))]
    );

    let small = KeyPath::from_steps(vec![
        KeyStep::Rank(0),
        KeyStep::Field(f_x),
        KeyStep::SeqKey(5),
    ]);
    let repacked = small.repack(&[2, 0, 1]).ok_or("valid bijection")?;
    assert_eq!(
        repacked.as_slice(),
        &[KeyStep::SeqKey(5), KeyStep::Rank(0), KeyStep::Field(f_x)]
    );
    assert!(small.repack(&[0, 1]).is_none());
    assert!(small.repack(&[0, 0, 1]).is_none());
    assert!(small.repack(&[0, 1, 3]).is_none());

    // Interner-independent digests across shifted SymId integers.
    let mut interner2 = Interner::new();
    let _pad1 = interner2.intern("dummy_a");
    let _pad2 = interner2.intern("dummy_b");
    let f_x2 = interner2.intern("x");
    let a_tag2 = interner2.intern("tag");
    assert_ne!(f_x, f_x2);

    let kp_a = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Atom {
            name: a_tag,
            payload: vec![Value::Str("hi".into())],
        }),
        KeyStep::Field(f_x),
    ]);
    let kp_b = KeyPath::from_steps(vec![
        KeyStep::Key(Value::Atom {
            name: a_tag2,
            payload: vec![Value::Str("hi".into())],
        }),
        KeyStep::Field(f_x2),
    ]);
    assert_eq!(kp_a.digest(&interner), kp_b.digest(&interner2));

    // Interner-independent digest for Value::Family with Atom keys interned in opposite orders.
    let mut fi1 = Interner::new();
    let fa1_sym = fi1.intern("alpha");
    let fb1_sym = fi1.intern("beta");
    let mut fi2 = Interner::new();
    let fb2_sym = fi2.intern("beta");
    let fa2_sym = fi2.intern("alpha");
    assert!(fa1_sym < fb1_sym && fb2_sym < fa2_sym);
    let fam1 = Value::Family(BTreeMap::from([
        (Value::atom(fa1_sym), Value::Int(Int::from(1))),
        (Value::atom(fb1_sym), Value::Int(Int::from(2))),
    ]));
    let fam2 = Value::Family(BTreeMap::from([
        (Value::atom(fa2_sym), Value::Int(Int::from(1))),
        (Value::atom(fb2_sym), Value::Int(Int::from(2))),
    ]));
    assert_eq!(
        KeyPath::from_value(&fam1).digest(&fi1),
        KeyPath::from_value(&fam2).digest(&fi2)
    );

    assert_eq!(p1.shard_for_prefix(2, 0, &interner), 0);
    let shard_a = p1.shard_for_prefix(2, 16, &interner);
    let shard_b = pref.shard_for_prefix(2, 16, &interner);
    assert_eq!(shard_a, shard_b);
    assert!(shard_a < 16);

    let base_seed = root.digest(&interner);
    let seed1 = kp_a.derive_prng_seed(base_seed, &interner);
    let seed2 = kp_b.derive_prng_seed(base_seed, &interner2);
    let seed3 = p1.derive_prng_seed(base_seed, &interner);
    assert_eq!(seed1, seed2);
    assert_ne!(seed1, seed3);

    let fa_root = FactAddr::root(kp_a.digest(&interner));
    let fa_child = fa_root.child(KeyStep::Rank(0));
    assert_eq!(fa_child.dynamic_keypath.len(), 1);
    let fa1 = FactAddr::new(kp_a.digest(&interner), kp_a);
    let fa2 = FactAddr::new(kp_b.digest(&interner2), kp_b);
    assert_eq!(fa1.digest(&interner), fa2.digest(&interner2));
    assert!(fa1.show(&interner).contains('@'));
    Ok(())
}

#[test]
fn keypath_value_formatting_and_hashing_all_variants() -> TestRes {
    let mut interner = Interner::new();
    let f_a = interner.intern("a");
    let f_b = interner.intern("b");
    let sym_err = interner.intern("err");
    let sym_p = interner.intern("p");

    let big = Int::from(1_i128 << 100);
    let mut rec = BTreeMap::new();
    rec.insert(f_b, Value::Bool(false));
    rec.insert(f_a, Value::Bool(true));
    let mut fam = BTreeMap::new();
    fam.insert(Value::Int(Int::from(1)), Value::Str("v".into()));

    let samples = vec![
        Value::Unit,
        Value::Int(Int::from(0)),
        Value::Int(Int::from(-9)),
        Value::Int(big),
        Value::Rat(Rat::new(Int::from(3), Int::from(4))?),
        Value::F64(CanonF64::new(1.5)),
        Value::Bool(false),
        Value::Str("abc".into()),
        Value::Bytes(vec![0x0a, 0xff]),
        Value::Atom {
            name: sym_err,
            payload: vec![],
        },
        Value::Atom {
            name: sym_err,
            payload: vec![Value::Int(Int::from(1))],
        },
        Value::Tuple(vec![Value::Int(Int::from(1)), Value::Bool(true)]),
        Value::KeyPath(vec![Value::Int(Int::from(2)), Value::Str("k".into())]),
        Value::Record(rec),
        Value::Family(fam),
        Value::Range(zed_kernel::IntRange {
            start: Int::from(0),
            end: Some(Int::from(5)),
            inclusive: true,
        }),
        Value::Range(zed_kernel::IntRange {
            start: Int::from(0),
            end: Some(Int::from(5)),
            inclusive: false,
        }),
        Value::Range(zed_kernel::IntRange {
            start: Int::from(1),
            end: None,
            inclusive: false,
        }),
        Value::Closure(Closure {
            params: vec![sym_p],
            body: TermId(0),
            captures: BTreeMap::new(),
        }),
        Value::Lazy(FamilyId(3)),
        Value::UnboundKey,
    ];

    for val in samples {
        let kp = KeyPath::from_steps(vec![KeyStep::Key(val)]);
        let shown = kp.show(&interner);
        assert!(shown.starts_with('['));
        let d = kp.digest(&interner);
        assert_ne!(d, KeyPath::root().digest(&interner));
    }
    Ok(())
}

#[test]
fn lineage_map_cycles_and_term_node_digests() -> TestRes {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);

    let mut lm = LineageMap::new();
    assert!(lm.is_empty());
    assert!(lm.trace_back(&KeyPath::root()).is_empty());
    assert!(lm.downstream_of(&KeyPath::root()).is_empty());

    let kp_a = KeyPath::from_steps(vec![KeyStep::Rank(1)]);
    let kp_b = KeyPath::from_steps(vec![KeyStep::Rank(2)]);
    let d_a = kp_a.digest(&interner);
    let d_b = kp_b.digest(&interner);
    lm.record(LineageEntry {
        target: kp_a.clone(),
        sources: vec![kp_b.clone()],
        origin: Origin::new(
            FactAddr::new(d_a, kp_a.clone()),
            Span::synthetic(),
            Some(kp_b.clone()),
            OriginKind::MapEntry,
        ),
        failure_atom: Some(atoms.div_by_zero),
    });
    lm.record(LineageEntry {
        target: kp_b.clone(),
        sources: vec![kp_a.clone()],
        origin: Origin::new(
            FactAddr::new(d_b, kp_b.clone()),
            Span::synthetic(),
            Some(kp_a.clone()),
            OriginKind::MapEntry,
        ),
        failure_atom: None,
    });
    // Cycle boundaries return the upstream cycle leaf instead of empty [].
    assert_eq!(lm.trace_back(&kp_a), vec![kp_b.clone()]);
    assert_eq!(lm.failures(), vec![(kp_a.clone(), atoms.div_by_zero)]);

    // Overwriting kp_a with a non-failure clears stale reverse edges and stale failure.
    let kp_root = KeyPath::from_steps(vec![KeyStep::Rank(0)]);
    lm.record(LineageEntry {
        target: kp_a.clone(),
        sources: vec![kp_root.clone()],
        origin: Origin::new(
            FactAddr::new(d_a, kp_a.clone()),
            Span::synthetic(),
            Some(kp_root.clone()),
            OriginKind::MapEntry,
        ),
        failure_atom: None,
    });
    assert!(lm.failures().is_empty());
    assert!(lm.downstream_of(&kp_b).is_empty());
    assert_eq!(lm.downstream_of(&kp_root), vec![kp_a.clone()]);

    // Diamond DAG d -> [b, c] -> root resolves cleanly to [root], plus 1 -> N fan-out sorting.
    let kp_c = KeyPath::from_steps(vec![KeyStep::Rank(3)]);
    let kp_d = KeyPath::from_steps(vec![KeyStep::Rank(4)]);
    let mk_orig = |kp: &KeyPath| {
        Origin::new(
            FactAddr::new(kp.digest(&interner), kp.clone()),
            Span::synthetic(),
            None,
            OriginKind::MapEntry,
        )
    };
    let mut dag = LineageMap::new();
    dag.record(LineageEntry {
        target: kp_root.clone(),
        sources: vec![],
        origin: mk_orig(&kp_root),
        failure_atom: None,
    });
    dag.record(LineageEntry {
        target: kp_b.clone(),
        sources: vec![kp_root.clone()],
        origin: mk_orig(&kp_b),
        failure_atom: None,
    });
    dag.record(LineageEntry {
        target: kp_c.clone(),
        sources: vec![kp_root.clone()],
        origin: mk_orig(&kp_c),
        failure_atom: None,
    });
    dag.record(LineageEntry {
        target: kp_d.clone(),
        sources: vec![kp_b, kp_c],
        origin: mk_orig(&kp_d),
        failure_atom: None,
    });
    assert_eq!(dag.trace_back(&kp_d), vec![kp_root.clone()]);

    // 1 -> N reverse fan-out inserted in descending order stays O(N) and returns sorted targets.
    let mut fan = LineageMap::new();
    for i in (0..128u64).rev() {
        let dst = KeyPath::from_steps(vec![KeyStep::SeqKey(i)]);
        fan.record(LineageEntry {
            target: dst.clone(),
            sources: vec![kp_root.clone()],
            origin: mk_orig(&dst),
            failure_atom: None,
        });
    }
    let down = fan.downstream_of(&kp_root);
    assert_eq!(down.len(), 128);
    assert_eq!(down[0], KeyPath::from_steps(vec![KeyStep::SeqKey(0)]));
    assert_eq!(down[127], KeyPath::from_steps(vec![KeyStep::SeqKey(127)]));

    // Exercise term_node_digest across diverse Term variants.
    let mut t_arena = TermArena::new();
    let x = interner.intern("x");
    let p_log = interner.intern("log");
    let lit1 = t_arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let var_x = t_arena.alloc(Term::Var(x));
    let tup = t_arena.alloc(Term::Tuple(vec![lit1]));
    let kp_term = t_arena.alloc(Term::KeyPath(vec![lit1]));
    let rec = t_arena.alloc(Term::Record(vec![(x, lit1)]));
    let rec_w = t_arena.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(x, lit1)],
    });
    let fld = t_arena.alloc(Term::Field {
        target: rec_w,
        field: x,
    });
    let atom_t = t_arena.alloc(Term::Atom {
        name: x,
        payload: vec![lit1],
    });
    let lam = t_arena.alloc(Term::Lambda {
        params: vec![x],
        body: var_x,
    });
    let app = t_arena.alloc(Term::App {
        callee: lam,
        args: vec![fld],
    });
    let cond = t_arena.alloc(Term::Lit(Value::Bool(true)));
    let if_t = t_arena.alloc(Term::If {
        cond,
        then_br: app,
        else_br: tup,
    });
    let else_t = t_arena.alloc(Term::Else {
        expr: if_t,
        atoms: vec![x],
        bind: Some(x),
        fallback: kp_term,
    });
    let port_t = t_arena.alloc(Term::Port(PortOp::Push {
        port: p_log,
        key: Some(atom_t),
        value: else_t,
    }));
    let let_t = t_arena.alloc(Term::Let {
        name: x,
        value: port_t,
        body: lit1,
    });
    let match_t = t_arena.alloc(Term::Match {
        scrutinee: lit1,
        arms: vec![MatchArm {
            pattern: Pattern::Wildcard,
            body: lit1,
        }],
    });
    let range_t = t_arena.alloc(Term::Range {
        start: lit1,
        end: None,
        inclusive: false,
    });
    let reindex_t = t_arena.alloc(Term::Reindex {
        source: range_t,
        key_var: x,
        val_var: None,
        new_key: var_x,
        new_val: None,
        witness: ReindexWitness::Identity,
    });
    let discard_t = t_arena.alloc(Term::Discard {
        source: reindex_t,
        key_var: x,
        val_var: x,
        pred: cond,
        mode: DiscardMode::Shallow,
    });

    let seed = KeyPath::root().digest(&interner);
    // Hash every single Term variant plus out-of-bounds TermId.
    for tid in [
        lit1,
        var_x,
        tup,
        kp_term,
        rec,
        rec_w,
        fld,
        atom_t,
        lam,
        app,
        cond,
        if_t,
        else_t,
        port_t,
        let_t,
        match_t,
        range_t,
        reindex_t,
        discard_t,
        TermId(999),
    ] {
        let d = term_node_digest(&t_arena, tid, seed);
        assert_ne!(d, seed);
    }

    let complex_addr = term_node_digest(&t_arena, let_t, seed);
    let mut ports = MemoryPorts::new();
    let (v_all, l_all) = eval_with_provenance(
        &t_arena,
        let_t,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        complex_addr,
    )?;
    assert_eq!(v_all, Value::Int(Int::from(1)));
    assert_eq!(l_all.len(), 1);
    Ok(())
}
