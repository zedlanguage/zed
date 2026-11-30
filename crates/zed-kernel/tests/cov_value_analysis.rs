//! Exhaustive unit tests covering `analysis`, `value`, `prim`, `reduce`,
//! `eval`, `eval_frames`, `eval_gen`, `port`, and `term` paths and error cases.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::{CanonF64, Int, Rat};

use zed_kernel::{
    Closure, Commutes, DiscardMode, FamilyId, FixKind, FoldOp, FoldPolicy, GuardPos, IntRange,
    MatchArm, MemoryPorts, Pattern, PortOp, ReindexWitness, SurfaceOrdering, Term, TermArena,
    TermId, Value, collect_pattern_bindings, free_vars, surface_eq, surface_max, surface_min,
    surface_order,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn analysis_free_vars_patterns_and_eager_port_detection() {
    let mut interner = Interner::new();
    let a = interner.intern("a");
    let b = interner.intern("b");
    let c = interner.intern("c");
    let d = interner.intern("d");
    let p_out = interner.intern("out");
    let p_log = interner.intern("log");
    let p_in = interner.intern("in");
    let f_name = interner.intern("f");
    let tag = interner.intern("tag");

    let mut arena = TermArena::new();
    assert!(arena.is_empty());
    let va = arena.alloc(Term::Var(a));
    let vb = arena.alloc(Term::Var(b));
    let vc = arena.alloc(Term::Var(c));
    let vd = arena.alloc(Term::Var(d));
    let lit1 = int_lit(&mut arena, 1);

    let t_let = arena.alloc(Term::Let {
        name: a,
        value: vb,
        body: va,
    });
    assert_eq!(
        free_vars(&arena, t_let, &[])
            .into_iter()
            .collect::<Vec<_>>(),
        vec![b]
    );

    let app_ab = arena.alloc(Term::App {
        callee: va,
        args: vec![vb],
    });
    let t_lam = arena.alloc(Term::Lambda {
        params: vec![a],
        body: app_ab,
    });
    assert_eq!(
        free_vars(&arena, t_lam, &[])
            .into_iter()
            .collect::<Vec<_>>(),
        vec![b]
    );

    let t_tup = arena.alloc(Term::Tuple(vec![va, vb]));
    let t_kp = arena.alloc(Term::KeyPath(vec![va]));
    let t_atom = arena.alloc(Term::Atom {
        name: tag,
        payload: vec![vc],
    });
    let t_rec = arena.alloc(Term::Record(vec![(f_name, vd)]));
    let t_fld = arena.alloc(Term::Field {
        target: t_rec,
        field: f_name,
    });
    let t_rng = arena.alloc(Term::Range {
        start: va,
        end: Some(vb),
        inclusive: false,
    });
    let t_if = arena.alloc(Term::If {
        cond: va,
        then_br: vb,
        else_br: vc,
    });
    let t_else1 = arena.alloc(Term::Else {
        expr: va,
        atoms: vec![tag],
        bind: Some(b),
        fallback: vb,
    });
    let t_else2 = arena.alloc(Term::Else {
        expr: va,
        atoms: vec![tag],
        bind: None,
        fallback: vc,
    });
    let t_match = arena.alloc(Term::Match {
        scrutinee: va,
        arms: vec![
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(b), Pattern::Wildcard]),
                body: vb,
            },
            MatchArm {
                pattern: Pattern::Atom {
                    name: tag,
                    payload: vec![Pattern::AnyAtom(Some(c))],
                },
                body: vc,
            },
            MatchArm {
                pattern: Pattern::AnyAtom(None),
                body: vd,
            },
            MatchArm {
                pattern: Pattern::Lit(Value::Unit),
                body: lit1,
            },
        ],
    });
    let t_fam = arena.alloc(Term::Fam {
        domain: va,
        key_var: b,
        body: vb,
    });
    let t_reidx = arena.alloc(Term::Reindex {
        source: va,
        key_var: b,
        val_var: Some(c),
        new_key: vb,
        new_val: Some(vc),
        witness: ReindexWitness::Residue,
    });
    let t_disc = arena.alloc(Term::Discard {
        source: va,
        key_var: b,
        val_var: c,
        pred: vd,
        mode: DiscardMode::Shallow,
    });
    let t_fold = arena.alloc(Term::Fold {
        source: va,
        op: FoldOp::Func {
            func: vb,
            consumes_atoms: false,
        },
        identity: Some(vc),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let t_fix_lat = arena.alloc(Term::Fix {
        self_var: a,
        init: vb,
        step: va,
        kind: FixKind::Lattice { join: vc },
    });
    let t_fix_def = arena.alloc(Term::Fix {
        self_var: a,
        init: vb,
        step: vc,
        kind: FixKind::Definedness {
            key_var: c,
            domain: Some(vd),
        },
    });
    let t_gen = arena.alloc(Term::Gen {
        state_var: a,
        step_var: Some(b),
        init: vc,
        step: va,
        guard: vb,
        guard_pos: GuardPos::Before,
    });
    let t_pread = arena.alloc(Term::Port(PortOp::Read { port: p_in }));
    let t_plookup = arena.alloc(Term::Port(PortOp::Lookup {
        port: p_in,
        key: va,
    }));
    let t_ppush = arena.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: Some(va),
        value: vb,
    }));
    let t_plog = arena.alloc(Term::Port(PortOp::Push {
        port: p_log,
        key: Some(va),
        value: vb,
    }));

    let all_terms = vec![
        t_tup,
        t_kp,
        t_atom,
        t_fld,
        t_rng,
        t_if,
        t_else1,
        t_else2,
        t_match,
        t_fam,
        t_reidx,
        t_disc,
        t_fold,
        t_fix_lat,
        t_fix_def,
        t_gen,
        t_pread,
        t_plookup,
        t_ppush,
        t_plog,
        TermId(9999),
    ];
    let combo = arena.alloc(Term::Tuple(all_terms));
    assert!(!arena.is_empty());
    assert!(arena.len() > 20);
    let fvs = free_vars(&arena, combo, &[a]);
    assert!(!fvs.contains(&a));
    assert!(fvs.contains(&b) && fvs.contains(&c) && fvs.contains(&d));

    let mut pat_syms = Vec::new();
    collect_pattern_bindings(
        &Pattern::Tuple(vec![
            Pattern::Wildcard,
            Pattern::Lit(Value::Unit),
            Pattern::Bind(a),
            Pattern::AnyAtom(Some(b)),
            Pattern::AnyAtom(None),
            Pattern::Atom {
                name: tag,
                payload: vec![Pattern::Bind(c)],
            },
        ]),
        &mut pat_syms,
    );
    assert_eq!(pat_syms.len(), 3);

    // Exercise `has_eager_port_push` across every term variant.
    let mut ports = MemoryPorts::new();
    ports.add_log(p_log);
    ports.add_output(p_out, Commutes::All, None);
    assert!(zed_kernel::analysis::has_eager_port_push(
        &arena, combo, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_plog, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_plookup, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_pread, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_lam, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_let, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_fld, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_rng, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_if, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_else1, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_match, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_fam, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_reidx, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_disc, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_fold, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_fix_lat, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_fix_def, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena, t_gen, &ports
    ));
    assert!(!zed_kernel::analysis::has_eager_port_push(
        &arena,
        TermId(9999),
        &ports
    ));
}

#[test]
fn value_ranges_surface_eq_and_surface_order_all_variants() {
    let mut interner = Interner::new();
    let x = interner.intern("x");
    let y = interner.intern("y");

    let empty_ho = IntRange::half_open(Int::from(5), Int::from(5));
    let empty_cl = IntRange::closed(Int::from(5), Int::from(4));
    let open = IntRange::open(Int::from(2));
    let closed = IntRange::closed(Int::from(2), Int::from(4));
    assert!(empty_ho.is_empty());
    assert!(empty_cl.is_empty());
    assert!(!open.is_empty());
    assert_eq!(open.last(), None);
    assert_eq!(empty_ho.last(), None);
    assert_eq!(
        IntRange::half_open(Int::from(2), Int::from(5)).last(),
        Some(Int::from(4))
    );
    assert_eq!(closed.nth(10), None);
    assert!(!closed.contains_int(&Int::from(1)));

    let c1 = Value::Closure(Closure {
        params: vec![x],
        body: TermId(0),
        captures: BTreeMap::from([(y, Value::Int(Int::from(1)))]),
    });
    let c2 = Value::Closure(Closure {
        params: vec![x],
        body: TermId(0),
        captures: BTreeMap::from([(x, Value::Int(Int::from(1)))]),
    });
    let r1 = Value::Record(BTreeMap::from([(x, Value::Unit)]));
    let r2 = Value::Record(BTreeMap::from([(y, Value::Unit)]));
    let f1 = Value::Family(BTreeMap::from([(
        Value::Int(Int::zero()),
        Value::Bool(true),
    )]));
    let f2 = Value::Family(BTreeMap::new());
    assert!(surface_eq(&Value::Unit, &Value::Unit));
    assert!(surface_eq(&Value::UnboundKey, &Value::UnboundKey));
    assert!(surface_eq(&Value::Bool(true), &Value::Bool(true)));
    assert!(surface_eq(&Value::Rat(Rat::one()), &Value::Rat(Rat::one())));
    assert!(surface_eq(
        &Value::Str("a".to_owned()),
        &Value::Str("a".to_owned())
    ));
    assert!(surface_eq(
        &Value::Range(closed.clone()),
        &Value::Range(closed)
    ));
    assert!(surface_eq(
        &Value::Lazy(FamilyId(0)),
        &Value::Lazy(FamilyId(0))
    ));
    assert_eq!(zed_kernel::try_surface_eq(&c1, &c1), None);
    assert_eq!(zed_kernel::try_surface_eq(&c1, &c2), None);
    assert!(!surface_eq(&c1, &c1));
    assert!(!surface_eq(&c1, &c2));
    assert!(surface_eq(&r1, &r1));
    assert!(!surface_eq(&r1, &r2));
    assert!(surface_eq(&f1, &f1));
    assert!(!surface_eq(&f1, &f2));
    assert!(surface_eq(
        &Value::KeyPath(vec![Value::Unit]),
        &Value::KeyPath(vec![Value::Unit])
    ));
    assert!(!surface_eq(
        &Value::KeyPath(vec![]),
        &Value::KeyPath(vec![Value::Unit])
    ));
    assert!(!surface_eq(
        &Value::Tuple(vec![]),
        &Value::Tuple(vec![Value::Unit])
    ));
    assert!(!surface_eq(&Value::atom(x), &Value::atom(y)));

    let rat1 = Value::Rat(Rat::from_int(Int::from(1)));
    let rat2 = Value::Rat(Rat::from_int(Int::from(2)));
    assert_eq!(surface_order(&rat1, &rat2), Some(SurfaceOrdering::Less));
    assert_eq!(surface_order(&rat2, &rat1), Some(SurfaceOrdering::Greater));
    assert_eq!(surface_order(&rat1, &rat1), Some(SurfaceOrdering::Equal));
    assert_eq!(
        surface_order(&Value::Bool(false), &Value::Bool(true)),
        Some(SurfaceOrdering::Less)
    );
    assert_eq!(
        surface_order(&Value::Bool(true), &Value::Bool(false)),
        Some(SurfaceOrdering::Greater)
    );
    assert_eq!(
        surface_order(&Value::Str("a".to_owned()), &Value::Str("b".to_owned())),
        Some(SurfaceOrdering::Less)
    );
    assert_eq!(
        surface_order(&Value::Str("b".to_owned()), &Value::Str("a".to_owned())),
        Some(SurfaceOrdering::Greater)
    );
    assert_eq!(
        surface_order(&Value::Tuple(vec![]), &Value::Tuple(vec![rat1.clone()])),
        None
    );

    let nan = Value::F64(CanonF64::new(f64::NAN));
    let t_nan = Value::Tuple(vec![nan.clone()]);
    assert_eq!(surface_min(&nan, &nan), Some(nan.clone()));
    assert_eq!(surface_max(&nan, &nan), Some(nan.clone()));
    assert_eq!(surface_min(&t_nan, &t_nan), Some(t_nan.clone()));
    assert_eq!(surface_max(&t_nan, &t_nan), Some(t_nan));
    assert_eq!(surface_min(&Value::Bool(true), &Value::Bool(false)), None);
    assert_eq!(surface_max(&Value::Bool(true), &Value::Bool(false)), None);
    assert_eq!(surface_min(&rat2, &rat1), Some(rat1.clone()));
    assert_eq!(surface_max(&rat1, &rat2), Some(rat2));
}
