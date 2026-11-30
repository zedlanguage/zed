//! Targeted coverage suite for Slice 02 audit remediations across `value_ord.rs`,
//! `pmap.rs`, `fix_tx.rs`, `fix.rs`, `family_fold.rs`, `family_discard.rs`,
//! `family_stream.rs`, `eval_fix_gen.rs`, `coll_prims.rs`, `lineage.rs`,
//! `reduce.rs`, `family_demand.rs`, and `port.rs`.

use std::cmp::Ordering;
use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Closure, Commutes, DiscardMode, EvalConfig, FamilyId, FixKind, IntRange,
    MemoryPorts, PortHost, Prim, ReindexWitness, Term, TermArena, TermId, Value,
    canonical_value_cmp, eval, eval_with_ports,
};
use zed_num::{CanonF64, Int, Rat};

#[test]
fn cov_value_ord_all_variants_and_port_sorting() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let z = interner.intern("z_sym");
    let a = interner.intern("a_sym");
    let m = interner.intern("m_sym");
    let p_log = interner.intern("log");
    assert!(z < a);

    let vals = vec![
        Value::Unit,
        Value::Bool(false),
        Value::Bool(true),
        Value::Int(Int::from(1)),
        Value::Int(Int::from(2)),
        Value::Rat(Rat::from_int(Int::from(1))),
        Value::Rat(Rat::from_int(Int::from(2))),
        Value::F64(CanonF64::new(1.0)),
        Value::F64(CanonF64::new(2.0)),
        Value::Str("a".to_owned()),
        Value::Str("b".to_owned()),
        Value::Bytes(vec![1]),
        Value::Bytes(vec![2]),
        Value::Atom {
            name: a,
            payload: vec![Value::Int(Int::from(1))],
        },
        Value::Atom {
            name: a,
            payload: vec![Value::Int(Int::from(2))],
        },
        Value::Atom {
            name: z,
            payload: vec![],
        },
        Value::Tuple(vec![Value::atom(a)]),
        Value::Tuple(vec![Value::atom(z)]),
        Value::Record(BTreeMap::from([
            (a, Value::Int(Int::from(1))),
            (z, Value::Int(Int::from(2))),
        ])),
        Value::Record(BTreeMap::from([(z, Value::Int(Int::from(1)))])),
        Value::KeyPath(vec![Value::atom(a)]),
        Value::KeyPath(vec![Value::atom(z)]),
        Value::Range(IntRange::half_open(Int::from(0), Int::from(2))),
        Value::Range(IntRange::half_open(Int::from(0), Int::from(3))),
        Value::Family(BTreeMap::from([(Value::atom(a), Value::Int(Int::from(1)))])),
        Value::Family(BTreeMap::from([(Value::atom(z), Value::Int(Int::from(1)))])),
        Value::Closure(Closure {
            params: vec![a],
            body: TermId(0),
            captures: BTreeMap::from([(a, Value::Int(Int::from(1)))]),
        }),
        Value::Closure(Closure {
            params: vec![z],
            body: TermId(1),
            captures: BTreeMap::from([(z, Value::Int(Int::from(2)))]),
        }),
        Value::Lazy(FamilyId(0)),
        Value::Lazy(FamilyId(1)),
        Value::UnboundKey,
    ];
    for (i, vi) in vals.iter().enumerate() {
        assert_eq!(canonical_value_cmp(vi, vi, &interner), Ordering::Equal);
        for vj in &vals[(i + 1)..] {
            assert_eq!(canonical_value_cmp(vi, vj, &interner), Ordering::Less);
            assert_eq!(canonical_value_cmp(vj, vi, &interner), Ordering::Greater);
        }
    }

    // Port canonical_values_with_interner edge cases: missing port, key/no-key, keypath lengths, capacity outside tx.
    let mut ports = MemoryPorts::new();
    assert!(
        ports
            .canonical_values_with_interner(m, &interner)
            .is_empty()
    );
    ports.add_output(p_log, Commutes::All, Some(5));
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(z)),
                Value::Int(Int::from(2)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                None,
                Value::Int(Int::from(4)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                None,
                Value::Int(Int::from(1)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(a)),
                Value::Int(Int::from(3)),
                &[Value::atom(a)],
                atoms
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    assert_eq!(
        ports
            .push(
                p_log,
                Some(Value::atom(a)),
                Value::Int(Int::from(0)),
                &[Value::atom(a), Value::atom(z)],
                atoms,
            )
            .unwrap(),
        Value::atom(atoms.ok)
    );
    // Exceed capacity outside tx -> #full.
    assert_eq!(
        ports
            .push(p_log, None, Value::Int(Int::from(9)), &[], atoms)
            .unwrap(),
        Value::atom(atoms.full)
    );
    let ordered = ports.canonical_values_with_interner(p_log, &interner);
    assert_eq!(ordered.len(), 5);
    assert_eq!(ordered[0], Value::Int(Int::from(1)));
    assert_eq!(ordered[1], Value::Int(Int::from(4)));
    assert_eq!(ordered[2], Value::Int(Int::from(3)));
    assert_eq!(ordered[3], Value::Int(Int::from(2)));
    assert_eq!(ordered[4], Value::Int(Int::from(0)));
}

#[test]
fn cov_value_ord_multi_entry_family_and_no_interner_first_last() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let z = interner.intern("z_key");
    let a = interner.intern("a_key");
    let m = interner.intern("m_key");
    assert!(z < a);

    // Multi-entry symbol-keyed families exercise `sort_by` closures in `push_family_cmp`.
    let fam_az = Value::Family(BTreeMap::from([
        (Value::atom(z), Value::Int(Int::from(1))),
        (Value::atom(a), Value::Int(Int::from(2))),
    ]));
    let fam_am = Value::Family(BTreeMap::from([
        (Value::atom(m), Value::Int(Int::from(3))),
        (Value::atom(a), Value::Int(Int::from(2))),
    ]));
    assert_eq!(
        canonical_value_cmp(&fam_am, &fam_az, &interner),
        Ordering::Less
    );
    assert_eq!(
        canonical_value_cmp(&fam_az, &fam_am, &interner),
        Ordering::Greater
    );
    assert_eq!(
        canonical_value_cmp(&fam_az, &fam_az, &interner),
        Ordering::Equal
    );

    // Empty and int-only families exercise `map_has_symbol_key` fast returns (`None` & `rank < 7`).
    let empty_f = Value::Family(BTreeMap::new());
    let int_f1 = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(1)), Value::Int(Int::from(10))),
        (Value::Int(Int::from(2)), Value::Int(Int::from(20))),
    ]));
    let int_f2 = Value::Family(BTreeMap::from([
        (Value::Int(Int::from(1)), Value::Int(Int::from(10))),
        (Value::Int(Int::from(3)), Value::Int(Int::from(30))),
    ]));
    assert_eq!(
        canonical_value_cmp(&empty_f, &empty_f, &interner),
        Ordering::Equal
    );
    assert_eq!(
        canonical_value_cmp(&empty_f, &int_f1, &interner),
        Ordering::Less
    );
    assert_eq!(
        canonical_value_cmp(&int_f1, &int_f2, &interner),
        Ordering::Less
    );

    // Compound non-symbol keys (Tuple / Family of ints) exercise `value_has_symbol` false branches.
    let tup_f = Value::Family(BTreeMap::from([
        (
            Value::Tuple(vec![Value::Int(Int::from(1))]),
            Value::Int(Int::from(1)),
        ),
        (
            Value::Family(BTreeMap::from([(
                Value::Int(Int::from(1)),
                Value::Int(Int::from(2)),
            )])),
            Value::Int(Int::from(2)),
        ),
    ]));
    assert_eq!(
        canonical_value_cmp(&tup_f, &tup_f, &interner),
        Ordering::Equal
    );

    // `Prim::First` and `Prim::Last` without attached interner hit `canonical_{first,last}_entry` `None` paths.
    let mut arena = TermArena::new();
    let fam_lit = arena.alloc(Term::Lit(int_f1));
    let first_t = arena.alloc(Term::Prim {
        prim: Prim::First,
        args: vec![fam_lit],
    });
    let last_t = arena.alloc(Term::Prim {
        prim: Prim::Last,
        args: vec![fam_lit],
    });
    assert_eq!(
        eval(&arena, first_t, &mut BTreeMap::new(), atoms).unwrap(),
        Value::Int(Int::from(10))
    );
    assert_eq!(
        eval(&arena, last_t, &mut BTreeMap::new(), atoms).unwrap(),
        Value::Int(Int::from(20))
    );
}

#[test]
fn cov_fix_tx_discovery_caches_record_pending_and_nested_undef_dep() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let f = interner.intern("f");
    let fin = interner.intern("fin");
    let unbound = interner.intern("unbound_var");
    let mut arena = TermArena::new();

    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
    let tr = arena.alloc(Term::Lit(Value::Bool(true)));
    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let kv = arena.alloc(Term::Var(k));
    let vv = arena.alloc(Term::Var(v));
    let fv = arena.alloc(Term::Var(f));
    let unbound_v = arena.alloc(Term::Var(unbound));

    // Free var absent from env hits `capture_free_vars` `None` branch.
    let if_unused = arena.alloc(Term::If {
        cond: tr,
        then_br: one,
        else_br: unbound_v,
    });
    let fam_unbound = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: if_unused,
    });
    let ask_unbound = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fam_unbound, zero],
    });
    assert_eq!(
        eval(&arena, ask_unbound, &mut BTreeMap::new(), atoms).unwrap(),
        Value::Int(Int::from(1))
    );

    // Trigger discovery FIRST (`f[k - 1]`), then run:
    // - Record pending check (`value_contains_fix_pending` Record branch)
    // - Clean Eq check during discovery (`value_contains_fix_pending` returns `false`)
    // - Non-var `At(If(true, f, f), f[k - 1])` (`lookup_active_fix_value` `is_fix_pending(key)`)
    // - Fresh Discard / Reindex / Drop during discovery (`in_fix_discovery()` early returns)
    let km1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![kv, one],
    });
    let f_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, km1],
    });
    let rec_only = arena.alloc(Term::Record(vec![(k, f_prev)]));
    let rec_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![rec_only, zero],
    });
    let clean_rec = arena.alloc(Term::Record(vec![(k, one)]));
    let clean_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![clean_rec, one],
    });
    let non_var_f = arena.alloc(Term::If {
        cond: tr,
        then_br: fv,
        else_br: fv,
    });
    let pending_key_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![non_var_f, f_prev],
    });
    let dc_disc = arena.alloc(Term::Discard {
        source: r03,
        key_var: k,
        val_var: v,
        pred: tr,
        mode: DiscardMode::Shallow,
    });
    let kp1 = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![kv, one],
    });
    let rx_disc = arena.alloc(Term::Reindex {
        source: r03,
        key_var: k,
        val_var: None,
        new_key: kp1,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let mp_disc = arena.alloc(Term::Reindex {
        source: r03,
        key_var: k,
        val_var: Some(v),
        new_key: kv,
        new_val: Some(vv),
        witness: ReindexWitness::Identity,
    });
    let dr_disc = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![mp_disc, one],
    });
    let at_dc = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dc_disc, one],
    });
    let at_rx = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![rx_disc, one],
    });
    let at_dr = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dr_disc, one],
    });
    let disc_tuple = arena.alloc(Term::Tuple(vec![
        f_prev,
        rec_eq,
        clean_eq,
        pending_key_at,
        at_dc,
        at_rx,
        at_dr,
    ]));
    let tmp = interner.intern("_disc");
    let step_disc = arena.alloc(Term::Let {
        name: tmp,
        value: disc_tuple,
        body: f_prev,
    });
    let seed0 = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(7)),
    )]))));
    let fix_disc = arena.alloc(Term::Fix {
        self_var: f,
        init: seed0,
        step: step_disc,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r03),
        },
    });
    let ask_disc = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_disc, two],
    });
    assert_eq!(
        eval(&arena, ask_disc, &mut BTreeMap::new(), atoms).unwrap(),
        Value::Int(Int::from(7))
    );

    // Nested inner `Fix` reading outer `f[k - 1]` propagates `UndefinedDep { dep_fix == outer_fix_id }`
    // directly into outer `finish_attempt_result` (hitting `dep_fix == fix_id` defer path).
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let inner_reads_outer = arena.alloc(Term::Fix {
        self_var: fin,
        init: empty_m,
        step: f_prev,
        kind: FixKind::Definedness {
            key_var: v,
            domain: Some(r03),
        },
    });
    let ask_inner = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_reads_outer, zero],
    });
    let outer_nested = arena.alloc(Term::Fix {
        self_var: f,
        init: seed0,
        step: ask_inner,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r03),
        },
    });
    let ask_nested = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_nested, two],
    });
    let mut ports = MemoryPorts::new();
    assert_eq!(
        eval_with_ports(
            &arena,
            ask_nested,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
        )
        .unwrap(),
        Value::Int(Int::from(7))
    );
}
