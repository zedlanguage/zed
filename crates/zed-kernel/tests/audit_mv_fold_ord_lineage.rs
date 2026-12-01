//! Multi-vendor cross-review regressions for `zed-kernel`:
//! `A2-07`, `C2-08`, `A2-08`/`C2-03`/`C2-09`, `A2-09`, `A2-10`,
//! `A2-11`/`C2-04`, and `C2-18`.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};

use zed_kernel::{
    BuiltinAtoms, ClassesMode, Closure, DiscardMode, EvalConfig, FactAddr, FoldOp, FoldPolicy,
    KernelError, KeyPath, LineageEntry, LineageMap, MemoryPorts, Origin, OriginKind, PortOp, Prim,
    ReindexWitness, Term, TermArena, Value, eval, eval_with_interner, eval_with_ports_and_interner,
    eval_with_provenance, term_node_digest,
};

fn int_lit(arena: &mut TermArena, n: i64) -> zed_kernel::TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn a2_07_c2_08_closure_float_folds_and_eager_validation() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let b = interner.intern("b");
    let mut arena = TermArena::new();

    let floats_map = BTreeMap::from([
        (Value::Int(Int::from(0)), Value::F64(CanonF64::new(1e16))),
        (Value::Int(Int::from(1)), Value::F64(CanonF64::new(1.0))),
        (Value::Int(Int::from(2)), Value::F64(CanonF64::new(-1e16))),
        (Value::Int(Int::from(3)), Value::F64(CanonF64::new(1.0))),
    ]);
    let f_lit = arena.alloc(Term::Lit(Value::Family(floats_map)));
    let av = arena.alloc(Term::Var(a));
    let bv = arena.alloc(Term::Var(b));
    let add_ab = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![av, bv],
    });
    let mul_ab = arena.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![av, bv],
    });
    let add_fn = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: add_ab,
    });
    let mul_fn = arena.alloc(Term::Lambda {
        params: vec![a, b],
        body: mul_ab,
    });

    // A2-07(1): Default closure float fold matches Prim::Add CanonicalTree (`0.0`).
    let f_def = arena.alloc(Term::Fold {
        source: f_lit,
        op: FoldOp::Func {
            func: add_fn,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, f_def, &mut BTreeMap::new(), atoms).unwrap(),
        Value::F64(CanonF64::new(0.0))
    );

    // A2-07(2): Compensated addition closure matches Prim::Add Compensated (`2.0`).
    let f_comp = arena.alloc(Term::Fold {
        source: f_lit,
        op: FoldOp::Func {
            func: add_fn,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert_eq!(
        eval(&arena, f_comp, &mut BTreeMap::new(), atoms).unwrap(),
        Value::F64(CanonF64::new(2.0))
    );

    // A2-07(3): Unsupported compensated closure (`*`) is rejected explicitly.
    let f_comp_mul = arena.alloc(Term::Fold {
        source: f_lit,
        op: FoldOp::Func {
            func: mul_fn,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert_eq!(
        eval(&arena, f_comp_mul, &mut BTreeMap::new(), atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );

    // C2-08: identity & func errors/atoms are NEVER swallowed on non-empty or len <= 1 sources.
    let two_ints = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (Value::Int(Int::from(0)), Value::Int(Int::from(1))),
        (Value::Int(Int::from(1)), Value::Int(Int::from(2))),
    ]))));
    let one_int = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(42)),
    )]))));
    let z0 = int_lit(&mut arena, 0);
    let z1 = int_lit(&mut arena, 1);
    let z99 = int_lit(&mut arena, 99);
    let div0 = arena.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![z1, z0],
    });
    let bad_str = arena.alloc(Term::Lit(Value::Str("bad".to_owned())));
    let fold_id_atom = arena.alloc(Term::Fold {
        source: two_ints,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(div0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_id_atom, &mut BTreeMap::new(), atoms).unwrap(),
        Value::atom(atoms.div_by_zero)
    );
    let fold_id_bad = arena.alloc(Term::Fold {
        source: two_ints,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(bad_str),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_id_bad, &mut BTreeMap::new(), atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    let fold_fn_atom = arena.alloc(Term::Fold {
        source: one_int,
        op: FoldOp::Func {
            func: div0,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_fn_atom, &mut BTreeMap::new(), atoms).unwrap(),
        Value::atom(atoms.div_by_zero)
    );
    let fold_fn_noncall = arena.alloc(Term::Fold {
        source: one_int,
        op: FoldOp::Func {
            func: z99,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_fn_noncall, &mut BTreeMap::new(), atoms),
        Err(KernelError::NotCallable)
    );
    let unary_fn = arena.alloc(Term::Lambda {
        params: vec![a],
        body: av,
    });
    let fold_fn_arity = arena.alloc(Term::Fold {
        source: one_int,
        op: FoldOp::Func {
            func: unary_fn,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fold_fn_arity, &mut BTreeMap::new(), atoms),
        Err(KernelError::ArityMismatch {
            expected: 2,
            got: 1,
        })
    );
}

#[test]
fn a2_08_c2_03_c2_09_cross_interner_classes_nested_fold_interchangeable_and_closure_hash() {
    let run_in_interner = |beta_first: bool| -> (bool, Vec<i64>, Value) {
        let mut interner = Interner::new();
        let atoms = BuiltinAtoms::from_interner(&mut interner);
        let (alpha, beta) = if beta_first {
            let b = interner.intern("beta");
            let a = interner.intern("alpha");
            (a, b)
        } else {
            let a = interner.intern("alpha");
            let b = interner.intern("beta");
            (a, b)
        };
        let log_p = interner.intern("log");
        let rng_p = interner.intern("rng");
        let x = interner.intern("x");
        let y = interner.intern("y");
        let mut arena = TermArena::new();

        // 1. Classes(PairSeq, [(#beta, #alpha)]) must pick canonical representative `#alpha`.
        let links = arena.alloc(Term::Lit(Value::Tuple(vec![Value::Tuple(vec![
            Value::atom(beta),
            Value::atom(alpha),
        ])])));
        let cls = arena.alloc(Term::Prim {
            prim: Prim::Classes(ClassesMode::PairSeq),
            args: vec![links],
        });
        let alpha_lit = arena.alloc(Term::Lit(Value::atom(alpha)));
        let has_alpha = arena.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![alpha_lit, cls],
        });
        let cls_has_alpha = matches!(
            eval_with_interner(&arena, has_alpha, &mut BTreeMap::new(), atoms, &interner).unwrap(),
            Value::Bool(true)
        );

        // 2. Depth-2 nested fold over symbol outer keys executes inner log pushes in alphabetical order.
        let inner_beta = Value::Family(BTreeMap::from([
            (Value::Int(Int::from(0)), Value::Int(Int::from(20))),
            (Value::Int(Int::from(1)), Value::Int(Int::from(2))),
        ]));
        let inner_alpha = Value::Family(BTreeMap::from([
            (Value::Int(Int::from(0)), Value::Int(Int::from(10))),
            (Value::Int(Int::from(1)), Value::Int(Int::from(1))),
        ]));
        let outer = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([
            (Value::atom(beta), inner_beta),
            (Value::atom(alpha), inner_alpha),
        ]))));
        let xv = arena.alloc(Term::Var(x));
        let yv = arena.alloc(Term::Var(y));
        let sum_xy = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![xv, yv],
        });
        let push_sum = arena.alloc(Term::Port(PortOp::Push {
            port: log_p,
            key: None,
            value: sum_xy,
        }));
        let log_and_sum = arena.alloc(Term::Let {
            name: interner.intern("_"),
            value: push_sum,
            body: sum_xy,
        });
        let op_fn = arena.alloc(Term::Lambda {
            params: vec![x, y],
            body: log_and_sum,
        });
        let nested_fold = arena.alloc(Term::Fold {
            source: outer,
            op: FoldOp::Func {
                func: op_fn,
                consumes_atoms: false,
            },
            identity: None,
            depth: 2,
            policy: FoldPolicy::Default,
        });
        let mut ports = MemoryPorts::new();
        ports.add_log(log_p);
        let _ = eval_with_ports_and_interner(
            &arena,
            nested_fold,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
            &interner,
        )
        .unwrap();
        let logged: Vec<i64> = ports
            .output_entries(log_p)
            .iter()
            .filter_map(|e| match &e.value {
                Value::Int(n) => n.to_i64(),
                _ => None,
            })
            .collect();
        assert_eq!(logged.len(), ports.output_entries(log_p).len());

        // 3. `#interchangeable` port Read (at atom keypath `#beta`) and Lookup (tuple containing `#beta`)
        //    must be bit-identical across interners.
        let mut rng_ports = MemoryPorts::new();
        rng_ports.add_interchangeable(rng_p, 0xCAFE_BABE);
        let dom_beta = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
            Value::atom(beta),
            Value::Int(Int::from(1)),
        )]))));
        let read_rng = arena.alloc(Term::Port(PortOp::Read { port: rng_p }));
        let fam_rng = arena.alloc(Term::Fam {
            domain: dom_beta,
            key_var: x,
            body: read_rng,
        });
        let beta_lit = arena.alloc(Term::Lit(Value::atom(beta)));
        let read_at_beta = arena.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![fam_rng, beta_lit],
        });
        let z7 = int_lit(&mut arena, 7);
        let tup_key = arena.alloc(Term::Tuple(vec![beta_lit, z7]));
        let lookup_t = arena.alloc(Term::Port(PortOp::Lookup {
            port: rng_p,
            key: tup_key,
        }));
        let draw_pair = arena.alloc(Term::Tuple(vec![read_at_beta, lookup_t]));
        let draw = eval_with_ports_and_interner(
            &arena,
            draw_pair,
            &mut BTreeMap::new(),
            &mut rng_ports,
            atoms,
            EvalConfig::default(),
            &interner,
        )
        .unwrap();
        assert!(
            matches!(draw, Value::Tuple(ref xs) if matches!(&xs[0], Value::Int(_)) && matches!(&xs[1], Value::Int(_)))
        );

        (cls_has_alpha, logged, draw)
    };

    let (has_a_1, log_1, draw_1) = run_in_interner(true);
    let (has_a_2, log_2, draw_2) = run_in_interner(false);
    assert!(has_a_1 && has_a_2);
    assert_eq!(log_1, vec![11, 22]);
    assert_eq!(log_1, log_2);
    assert_eq!(draw_1, draw_2);

    // C2-09: `KeyPath::digest` hashes full `Value::Closure` captures and resolves symbol names.
    let mut i1 = Interner::new();
    let p1 = i1.intern("p");
    let c1 = i1.intern("cap");
    let cl_a = Value::Closure(Closure {
        params: vec![p1],
        body: zed_kernel::TermId(1),
        captures: BTreeMap::from([(c1, Value::Int(Int::from(1)))]),
    });
    let cl_b = Value::Closure(Closure {
        params: vec![p1],
        body: zed_kernel::TermId(1),
        captures: BTreeMap::from([(c1, Value::Int(Int::from(2)))]),
    });
    assert_ne!(
        KeyPath::from_value(&cl_a).digest(&i1),
        KeyPath::from_value(&cl_b).digest(&i1)
    );
    let mut i2 = Interner::new();
    let _pad = i2.intern("dummy_shift");
    let c2 = i2.intern("cap");
    let p2 = i2.intern("p");
    let cl_a2 = Value::Closure(Closure {
        params: vec![p2],
        body: zed_kernel::TermId(1),
        captures: BTreeMap::from([(c2, Value::Int(Int::from(1)))]),
    });
    assert_eq!(
        KeyPath::from_value(&cl_a).digest(&i1),
        KeyPath::from_value(&cl_a2).digest(&i2)
    );
}

#[test]
fn a2_09_exact_fact_addr_traceback_no_cross_producer_leak() {
    let mut interner = Interner::new();
    let seed = KeyPath::root().digest(&interner);
    let mut arena = TermArena::new();
    let t_a = int_lit(&mut arena, 100);
    let t_b = int_lit(&mut arena, 200);
    let t_c = int_lit(&mut arena, 300);
    let da = term_node_digest(&arena, t_a, seed);
    let db = term_node_digest(&arena, t_b, seed);
    let dc = term_node_digest(&arena, t_c, seed);

    let kp0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    let kp1 = KeyPath::from_value(&Value::Int(Int::from(1)));
    let kp10 = KeyPath::from_value(&Value::Int(Int::from(10)));
    let kp20 = KeyPath::from_value(&Value::Int(Int::from(20)));

    let a0 = FactAddr::new(da, kp0.clone());
    let b0 = FactAddr::new(db, kp0.clone());
    let c1 = FactAddr::new(dc, kp1.clone());

    let mut lm = LineageMap::new();
    lm.record_with_addrs(
        LineageEntry {
            target: kp0.clone(),
            sources: vec![kp10.clone()],
            origin: Origin::new(
                a0.clone(),
                Span::synthetic(),
                Some(kp10.clone()),
                OriginKind::FamEntry,
            ),
            failure_atom: None,
        },
        vec![FactAddr::new(da, kp10.clone())],
    );
    lm.record_with_addrs(
        LineageEntry {
            target: kp0,
            sources: vec![kp20.clone()],
            origin: Origin::new(
                b0.clone(),
                Span::synthetic(),
                Some(kp20.clone()),
                OriginKind::FamEntry,
            ),
            failure_atom: None,
        },
        vec![FactAddr::new(db, kp20.clone())],
    );
    lm.record_with_addrs(
        LineageEntry {
            target: kp1,
            sources: Vec::new(),
            origin: Origin::new(c1.clone(), Span::synthetic(), None, OriginKind::MapEntry),
            failure_atom: None,
        },
        vec![a0.clone()],
    );

    let traced = lm.trace_back_addr(&c1);
    assert!(traced.contains(&kp10), "must trace through A[0] to [10]");
    assert!(
        !traced.contains(&kp20),
        "must NOT leak across unrelated producer B[0] to [20]"
    );
    assert_eq!(lm.downstream_of_addr(&a0), vec![c1.clone()]);
    assert!(lm.downstream_of_addr(&b0).is_empty());
    assert_eq!(lm.source_addrs_of(&c1), &[a0]);
    let _ = interner.intern("done");
}

#[test]
fn a2_10_a2_11_c2_04_sibling_folds_alpha_digest_and_streaming_provenance() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let seed = KeyPath::root().digest(&interner);

    // A2-10(1): sibling folds `Tuple(Fold([#bad], Add), Fold([1], Add))` never overwrite failure evidence.
    let mut arena = TermArena::new();
    let bad_src = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::atom(atoms.invalid),
    )]))));
    let ok_src = arena.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        Value::Int(Int::from(0)),
        Value::Int(Int::from(1)),
    )]))));
    let sp1 = Span::new(FileId(1), BytePos(10), BytePos(25));
    let sp2 = Span::new(FileId(1), BytePos(30), BytePos(45));
    let fold1 = arena.alloc_spanned(
        Term::Fold {
            source: bad_src,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 1,
            policy: FoldPolicy::Default,
        },
        sp1,
    );
    let fold2 = arena.alloc_spanned(
        Term::Fold {
            source: ok_src,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 1,
            policy: FoldPolicy::Default,
        },
        sp2,
    );
    let tup = arena.alloc(Term::Tuple(vec![fold1, fold2]));
    let mut ports = MemoryPorts::new();
    let (val, lin) = eval_with_provenance(
        &arena,
        tup,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        seed,
    )
    .unwrap();
    assert_eq!(
        val,
        Value::Tuple(vec![Value::atom(atoms.invalid), Value::Int(Int::from(1))])
    );
    assert_eq!(lin.failures(), vec![(KeyPath::root(), atoms.invalid)]);
    let f1_addr = FactAddr::new(term_node_digest(&arena, fold1, seed), KeyPath::root());
    let f2_addr = FactAddr::new(term_node_digest(&arena, fold2, seed), KeyPath::root());
    assert_ne!(f1_addr, f2_addr);
    assert_eq!(lin.get_addr(&f1_addr).unwrap().origin.span(), sp1);
    assert_eq!(lin.get_addr(&f2_addr).unwrap().origin.span(), sp2);

    // A2-10(2): `term_node_digest` is alpha-invariant and independent of arena allocation order.
    let mut a1 = TermArena::new();
    let x1 = interner.intern("x1");
    let a1_one = int_lit(&mut a1, 1);
    let a1_x = a1.alloc(Term::Var(x1));
    let a1_add = a1.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a1_x, a1_one],
    });
    let a1_lam = a1.alloc(Term::Lambda {
        params: vec![x1],
        body: a1_add,
    });

    let mut a2 = TermArena::new();
    for pad in 0..12 {
        let _ = int_lit(&mut a2, pad);
    }
    let y2 = interner.intern("y2");
    let a2_one = int_lit(&mut a2, 1);
    let a2_y = a2.alloc(Term::Var(y2));
    let a2_add = a2.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![a2_y, a2_one],
    });
    let a2_lam = a2.alloc(Term::Lambda {
        params: vec![y2],
        body: a2_add,
    });
    assert_ne!(a1_lam, a2_lam);
    assert_eq!(
        term_node_digest(&a1, a1_lam, seed),
        term_node_digest(&a2, a2_lam, seed)
    );

    // A2-11 / C2-04: cursor-streamed `Map` and `Discard` record lineage & failure forensics.
    let mut sa = TermArena::new();
    let z0 = int_lit(&mut sa, 0);
    let z2 = int_lit(&mut sa, 2);
    let z10 = int_lit(&mut sa, 10);
    let dom = sa.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let kv = sa.alloc(Term::Var(k));
    let vv = sa.alloc(Term::Var(v));
    let div_t = sa.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![z10, vv],
    });
    let mapped = sa.alloc(Term::Reindex {
        source: dom,
        key_var: k,
        val_var: Some(v),
        new_key: kv,
        new_val: Some(div_t),
        witness: ReindexWitness::Identity,
    });
    let keep_true = sa.alloc(Term::Lit(Value::Bool(true)));
    let disc = sa.alloc(Term::Discard {
        source: mapped,
        key_var: k,
        val_var: v,
        pred: keep_true,
        mode: DiscardMode::Shallow,
    });
    let mut p_s = MemoryPorts::new();
    let (_dv, d_lin) = eval_with_provenance(
        &sa,
        disc,
        &mut BTreeMap::new(),
        &mut p_s,
        atoms,
        EvalConfig::default(),
        seed,
    )
    .unwrap();
    let kp0 = KeyPath::from_value(&Value::Int(Int::from(0)));
    let kp1 = KeyPath::from_value(&Value::Int(Int::from(1)));
    let map_addr_0 = FactAddr::new(term_node_digest(&sa, div_t, seed), kp0.clone());
    let disc_addr_0 = FactAddr::new(term_node_digest(&sa, keep_true, seed), kp0.clone());
    let map_addr_1 = FactAddr::new(term_node_digest(&sa, div_t, seed), kp1.clone());
    let disc_addr_1 = FactAddr::new(term_node_digest(&sa, keep_true, seed), kp1);
    assert_eq!(
        d_lin.get_addr(&map_addr_1).unwrap().origin.kind(),
        OriginKind::MapEntry
    );
    assert_eq!(
        d_lin.get_addr(&disc_addr_1).unwrap().origin.kind(),
        OriginKind::DiscardEntry
    );
    assert_eq!(
        d_lin.get_addr(&map_addr_0).unwrap().failure_atom,
        Some(atoms.div_by_zero)
    );
    assert_eq!(
        d_lin.get_addr(&disc_addr_0).unwrap().failure_atom,
        Some(atoms.div_by_zero)
    );
    assert_eq!(d_lin.failures_by_addr().len(), 2);
}

#[test]
fn c2_18_pseq_persistent_array_and_bytes_semantics() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();

    // Build a 100-element persistent array via repeated ArrayPush, verify persistence across Set/Pop/Slice/Concat.
    let mut cur = arena.alloc(Term::Lit(Value::Tuple(Vec::new())));
    for i in 0..100i64 {
        let elem = int_lit(&mut arena, i);
        cur = arena.alloc(Term::Prim {
            prim: Prim::ArrayPush,
            args: vec![cur, elem],
        });
    }
    let a_sym = interner.intern("arr");
    let av = arena.alloc(Term::Var(a_sym));
    let z0 = int_lit(&mut arena, 0);
    let z10 = int_lit(&mut arena, 10);
    let z20 = int_lit(&mut arena, 20);
    let z999 = int_lit(&mut arena, 999);
    let updated = arena.alloc(Term::Prim {
        prim: Prim::ArraySet,
        args: vec![av, z10, z999],
    });
    let orig_10 = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![av, z10],
    });
    let upd_10 = arena.alloc(Term::Prim {
        prim: Prim::TupleGet,
        args: vec![updated, z10],
    });
    let popped = arena.alloc(Term::Prim {
        prim: Prim::ArrayPop,
        args: vec![av],
    });
    let sliced = arena.alloc(Term::Prim {
        prim: Prim::ArraySlice,
        args: vec![av, z10, z20],
    });
    let joined = arena.alloc(Term::Prim {
        prim: Prim::ArrayConcat,
        args: vec![sliced, sliced],
    });
    let joined_len = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![joined],
    });

    // Build a 600-byte persistent byte sequence via repeated BytesConcat across chunk boundaries.
    let chunk = arena.alloc(Term::Lit(Value::Bytes((0..60u8).collect())));
    let mut b_cur = arena.alloc(Term::Lit(Value::Bytes(Vec::new())));
    for _ in 0..10 {
        b_cur = arena.alloc(Term::Prim {
            prim: Prim::BytesConcat,
            args: vec![b_cur, chunk],
        });
    }
    let b_len = arena.alloc(Term::Prim {
        prim: Prim::BytesLen,
        args: vec![b_cur],
    });
    let idx_65 = int_lit(&mut arena, 65);
    let b_65 = arena.alloc(Term::Prim {
        prim: Prim::BytesGet,
        args: vec![b_cur, idx_65],
    });
    let b_sl = arena.alloc(Term::Prim {
        prim: Prim::BytesSlice,
        args: vec![b_cur, z0, z10],
    });
    let res_tup = arena.alloc(Term::Tuple(vec![
        orig_10, upd_10, popped, joined_len, b_len, b_65, b_sl,
    ]));
    let root = arena.alloc(Term::Let {
        name: a_sym,
        value: cur,
        body: res_tup,
    });
    let res = eval(&arena, root, &mut BTreeMap::new(), atoms).unwrap();
    let expected_rest = Value::Tuple((0..99i64).map(|i| Value::Int(Int::from(i))).collect());
    assert_eq!(
        res,
        Value::Tuple(vec![
            Value::Int(Int::from(10)),
            Value::Int(Int::from(999)),
            Value::Tuple(vec![expected_rest, Value::Int(Int::from(99))]),
            Value::Int(Int::from(20)),
            Value::Int(Int::from(600)),
            Value::Int(Int::from(5)),
            Value::Bytes((0..10u8).collect()),
        ])
    );
}
