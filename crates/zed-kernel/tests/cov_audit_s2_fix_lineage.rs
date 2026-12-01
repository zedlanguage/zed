//! Targeted coverage suite for Slice 02 var-index fast paths, all `CacheUndo` rollback
//! variants, `LineageMap` edges, and linear `Concat` fold.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;

use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, FactAddr, FixKind, FixSchedule, FoldOp, FoldPolicy,
    GuardPos, IntRange, KernelError, KeyPath, LineageEntry, LineageMap, MemoryPorts, Origin,
    OriginKind, PortOp, Prim, ReindexWitness, Term, TermArena, TermId, Value, eval,
    eval_with_ports, eval_with_provenance, fold_values_prim, term_node_digest,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn cov_var_index_fix_rollback_all_caches_lineage_and_concat() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let t_s = interner.intern("t");
    let b_s = interner.intern("b");
    let m_s = interner.intern("m");
    let m2_s = interner.intern("m2");
    let r_s = interner.intern("r");
    let bad_s = interner.intern("bad");
    let k = interner.intern("k");
    let v = interner.intern("v");
    let f = interner.intern("f");
    let f_in = interner.intern("fin");
    let log_p = interner.intern("log");
    let mut arena = TermArena::new();

    let zero = int_lit(&mut arena, 0);
    let one = int_lit(&mut arena, 1);
    let two = int_lit(&mut arena, 2);
    let nine = int_lit(&mut arena, 9);
    let s_lit = arena.alloc(Term::Lit(Value::Str("bad".to_owned())));
    let mut env = BTreeMap::new();
    env.insert(t_s, Value::Tuple(vec![Value::Int(Int::from(7))]));
    env.insert(b_s, Value::Bytes(vec![42]));
    env.insert(
        m_s,
        Value::Family(BTreeMap::from([(
            Value::Int(Int::from(0)),
            Value::Int(Int::from(10)),
        )])),
    );
    env.insert(
        m2_s,
        Value::Family(BTreeMap::from([(
            Value::Str("a".to_owned()),
            Value::Int(Int::from(1)),
        )])),
    );
    env.insert(
        r_s,
        Value::Range(IntRange::half_open(Int::from(0), Int::from(3))),
    );
    env.insert(bad_s, Value::Str("nope".to_owned()));

    let tv = arena.alloc(Term::Var(t_s));
    let bv = arena.alloc(Term::Var(b_s));
    let mv = arena.alloc(Term::Var(m_s));
    let m2v = arena.alloc(Term::Var(m2_s));
    let rv = arena.alloc(Term::Var(r_s));
    let badv = arena.alloc(Term::Var(bad_s));
    let vi_items = vec![
        arena.alloc(Term::Prim {
            prim: Prim::TupleGet,
            args: vec![tv, zero],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::TupleGet,
            args: vec![tv, nine],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::BytesGet,
            args: vec![bv, zero],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::BytesGet,
            args: vec![bv, nine],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![mv, nine],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![m2v, s_lit],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::MapGet,
            args: vec![mv, zero],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::MapGet,
            args: vec![mv, nine],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![rv, one],
        }),
        arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![rv, nine],
        }),
    ];
    let vi_ok = arena.alloc(Term::Tuple(vi_items));
    assert_eq!(
        eval(&arena, vi_ok, &mut env, atoms).unwrap(),
        Value::Tuple(vec![
            Value::Int(Int::from(7)),
            Value::atom(atoms.out_of_bounds),
            Value::Int(Int::from(42)),
            Value::atom(atoms.out_of_bounds),
            Value::atom(atoms.out_of_bounds),
            Value::atom(atoms.not_found),
            Value::Int(Int::from(10)),
            Value::atom(atoms.not_found),
            Value::Int(Int::from(1)),
            Value::atom(atoms.out_of_bounds),
        ])
    );
    let vi_t_err = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![tv, s_lit],
    });
    let vi_b_err = arena.alloc(Term::Prim {
        prim: Prim::BytesGet,
        args: vec![bv, s_lit],
    });
    let vi_fb_err = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![badv, zero],
    });
    assert_eq!(
        eval(&arena, vi_t_err, &mut env, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::TupleGet
        })
    );
    assert_eq!(
        eval(&arena, vi_b_err, &mut env, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::BytesGet
        })
    );
    assert_eq!(
        eval(&arena, vi_fb_err, &mut env, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::TupleGet
        })
    );

    // Exercise ALL CacheUndo rollback variants (Map, Discard, Reindex, Drop, Gen, FixDefined) + discovery port/eq/match/var-index + OutOfFuel!
    let three = int_lit(&mut arena, 3);
    let r03 = arena.alloc(Term::Range {
        start: zero,
        end: Some(three),
        inclusive: false,
    });
    let kv = arena.alloc(Term::Var(k));
    let vv = arena.alloc(Term::Var(v));
    let fv = arena.alloc(Term::Var(f));
    let mp = arena.alloc(Term::Reindex {
        source: r03,
        key_var: k,
        val_var: Some(v),
        new_key: kv,
        new_val: Some(vv),
        witness: ReindexWitness::Identity,
    });
    let tr = arena.alloc(Term::Lit(Value::Bool(true)));
    let dc = arena.alloc(Term::Discard {
        source: r03,
        key_var: k,
        val_var: v,
        pred: tr,
        mode: DiscardMode::Shallow,
    });
    let kp1_expr = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![kv, one],
    });
    let rx = arena.alloc(Term::Reindex {
        source: r03,
        key_var: k,
        val_var: None,
        new_key: kp1_expr,
        new_val: None,
        witness: ReindexWitness::Residue,
    });
    let dr = arena.alloc(Term::Prim {
        prim: Prim::Drop,
        args: vec![mp, one],
    });
    let st_s = interner.intern("st");
    let stv = arena.alloc(Term::Var(st_s));
    let inc = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![stv, one],
    });
    let lt2 = arena.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![stv, two],
    });
    let gn = arena.alloc(Term::Gen {
        state_var: st_s,
        step_var: None,
        init: zero,
        step: inc,
        guard: lt2,
        guard_pos: GuardPos::Before,
    });
    let empty_m = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let inner_fix = arena.alloc(Term::Fix {
        self_var: f_in,
        init: empty_m,
        step: kv,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r03),
        },
    });
    let c_map = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![mp, one],
    });
    let c_dc = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dc, one],
    });
    let c_rx = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![rx, one],
    });
    let c_dr = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![dr, one],
    });
    let c_gn = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![gn, zero],
    });
    let c_in = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_fix, one],
    });
    let km1 = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![kv, one],
    });
    let f_prev = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, km1],
    });
    let p_after = arena.alloc(Term::Port(PortOp::Push {
        port: log_p,
        key: None,
        value: kv,
    }));
    let rec_dep = arena.alloc(Term::Record(vec![(k, f_prev)]));
    let atom_dep = arena.alloc(Term::Atom {
        name: k,
        payload: vec![f_prev],
    });
    let lhs_dep = arena.alloc(Term::Tuple(vec![rec_dep, atom_dep, one]));
    let rhs_dep = arena.alloc(Term::Tuple(vec![zero, one, one]));
    let nested_dep_eq = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![lhs_dep, rhs_dep],
    });
    let nested_dep_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fv, f_prev],
    });
    let all_side = arena.alloc(Term::Tuple(vec![
        c_map,
        c_dc,
        c_rx,
        c_dr,
        c_gn,
        c_in,
        f_prev,
        p_after,
        nested_dep_eq,
        nested_dep_at,
    ]));
    let a_sym = interner.intern("_all");
    let step_rb = arena.alloc(Term::Let {
        name: a_sym,
        value: all_side,
        body: f_prev,
    });
    let seed0 = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(0)),
    )]))));
    let outer_fix = arena.alloc(Term::Fix {
        self_var: f,
        init: seed0,
        step: step_rb,
        kind: FixKind::Definedness {
            key_var: k,
            domain: Some(r03),
        },
    });
    let ask_outer2 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![outer_fix, two],
    });
    let mut ports = MemoryPorts::new();
    ports.add_log(log_p);
    assert_eq!(
        eval_with_ports(
            &arena,
            ask_outer2,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default()
        )
        .unwrap(),
        Value::Int(Int::from(0))
    );
    // OutOfFuel inside fix rolls back cleanly.
    let mut ports_fuel = MemoryPorts::new();
    ports_fuel.add_log(log_p);
    assert_eq!(
        eval_with_ports(
            &arena,
            ask_outer2,
            &mut BTreeMap::new(),
            &mut ports_fuel,
            atoms,
            EvalConfig {
                fuel: Some(35),
                fix_schedule: FixSchedule::Pull,
            },
        ),
        Err(KernelError::OutOfFuel)
    );
    let bad_op_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![kv, s_lit],
    });
    let bad_op = arena.alloc(Term::Lambda {
        params: vec![k, v],
        body: bad_op_body,
    });
    let bad_tree_fold = arena.alloc(Term::Fold {
        source: r03,
        op: FoldOp::Func {
            func: bad_op,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::CanonicalTree,
    });
    assert_eq!(
        eval(&arena, bad_tree_fold, &mut BTreeMap::new(), atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // LineageMap edge coverage: self-source inheritance, missing entries_at/trace_back_addr, non-empty downstream_addrs_of, failing fold provenance.
    let mut lm = LineageMap::new();
    let kp0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    let kp1 = KeyPath::from_value(&Value::Int(Int::from(1)));
    let d0 = kp0.digest(&interner);
    let d1 = kp1.digest(&interner);
    let fa0 = FactAddr::new(d0, kp0.clone());
    assert!(lm.entries_at(&kp0).is_empty());
    assert!(lm.trace_back_addr(&fa0).is_empty());
    lm.record(LineageEntry {
        target: kp0.clone(),
        sources: vec![kp1.clone()],
        origin: Origin::new(
            fa0.clone(),
            Span::synthetic(),
            Some(kp1.clone()),
            OriginKind::FamEntry,
        ),
        failure_atom: None,
    });
    lm.record(LineageEntry {
        target: kp0.clone(),
        sources: vec![kp0.clone()],
        origin: Origin::new(
            fa0.clone(),
            Span::synthetic(),
            Some(kp0.clone()),
            OriginKind::MapEntry,
        ),
        failure_atom: None,
    });
    assert_eq!(lm.downstream_addrs_of(&kp1), vec![fa0]);
    let _ = d1;
    let div0 = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![one, zero],
    });
    let bad_f = arena.alloc(Term::Fam {
        domain: r03,
        key_var: k,
        body: div0,
    });
    let bad_fold = arena.alloc(Term::Fold {
        source: bad_f,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let mut pf = MemoryPorts::new();
    let (_, lin_f) = eval_with_provenance(
        &arena,
        bad_fold,
        &mut BTreeMap::new(),
        &mut pf,
        atoms,
        EvalConfig::default(),
        term_node_digest(&arena, bad_fold, d0),
    )
    .unwrap();
    assert!(!lin_f.failures().is_empty());

    // Reduce Concat error + atom bubbling.
    assert_eq!(
        fold_values_prim(
            Prim::Concat,
            vec![Value::Int(Int::from(1)), Value::Str("a".to_owned())],
            None,
            FoldPolicy::Default,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Concat })
    );
    assert_eq!(
        fold_values_prim(
            Prim::Concat,
            vec![Value::Str("a".to_owned()), Value::atom(atoms.div_by_zero)],
            None,
            FoldPolicy::Default,
            atoms,
        ),
        Ok(Value::atom(atoms.div_by_zero))
    );
    let _ = Rat::zero();
}
