//! Deterministic reference evaluation, α-invariant hashing, and free-variable
//! tests for [`Term::ParFork`] and [`Term::DagSchedule`] (`R7-02b/par-fork-plan`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, KernelDagChunk, KernelError, ParForkJoinMode, Prim, Term, TermArena, Value, eval,
    free_vars, term_node_digest_with_interner,
};

fn run_term(
    arena: &TermArena,
    root: zed_kernel::TermId,
    atoms: BuiltinAtoms,
) -> Result<Value, KernelError> {
    let mut env = BTreeMap::new();
    eval(arena, root, &mut env, atoms)
}

fn vint(n: i64) -> Value {
    Value::Int(n.into())
}

#[test]
fn par_fork_all_cancel_and_speculative_select_semantics() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let err_sym = interner.intern("boom");
    let mut a = TermArena::new();

    // 1. JoinMode::All empty -> empty tuple; multi -> tuple of all results; failure propagates.
    let empty_all = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: Vec::new(),
    });
    assert_eq!(
        run_term(&a, empty_all, atoms).expect("empty all"),
        Value::Tuple(Vec::new())
    );

    let c10 = a.alloc(Term::Lit(vint(10)));
    let c20 = a.alloc(Term::Lit(vint(20)));
    let c30 = a.alloc(Term::Lit(vint(30)));
    let ok_all = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![c10, c20, c30],
    });
    assert_eq!(
        run_term(&a, ok_all, atoms).expect("ok all"),
        Value::Tuple(vec![vint(10), vint(20), vint(30)])
    );

    let boom = a.alloc(Term::Atom {
        name: err_sym,
        payload: Vec::new(),
    });
    let fail_all = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![c10, boom, c30],
    });
    assert_eq!(
        run_term(&a, fail_all, atoms).expect("fail all"),
        Value::Atom {
            name: err_sym,
            payload: Vec::new()
        }
    );

    // 2. CancelOnFalse / CancelOnTrue: empty identities, absorption, atom propagation, bad type.
    let empty_and = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: Vec::new(),
    });
    let empty_or = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnTrue,
        branches: Vec::new(),
    });
    assert_eq!(
        run_term(&a, empty_and, atoms).expect("empty and"),
        Value::Bool(true)
    );
    assert_eq!(
        run_term(&a, empty_or, atoms).expect("empty or"),
        Value::Bool(false)
    );

    let t = a.alloc(Term::Lit(Value::Bool(true)));
    let f = a.alloc(Term::Lit(Value::Bool(false)));
    let and_abs = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![t, f, boom],
    });
    assert_eq!(
        run_term(&a, and_abs, atoms).expect("and abs"),
        Value::Bool(false)
    );
    let and_all_t = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![t, t],
    });
    assert_eq!(
        run_term(&a, and_all_t, atoms).expect("and true"),
        Value::Bool(true)
    );

    let or_abs = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnTrue,
        branches: vec![f, t, boom],
    });
    assert_eq!(
        run_term(&a, or_abs, atoms).expect("or abs"),
        Value::Bool(true)
    );
    let or_all_f = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnTrue,
        branches: vec![f, f],
    });
    assert_eq!(
        run_term(&a, or_all_f, atoms).expect("or false"),
        Value::Bool(false)
    );

    let cancel_atom = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![t, boom],
    });
    assert_eq!(
        run_term(&a, cancel_atom, atoms).expect("cancel atom"),
        Value::Atom {
            name: err_sym,
            payload: Vec::new()
        }
    );
    let cancel_bad = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![c10],
    });
    assert!(matches!(
        run_term(&a, cancel_bad, atoms),
        Err(KernelError::InvalidCondition { .. })
    ));

    // 3. SpeculativeSelect: non-taken failing arm is NEVER evaluated -> zero leaked failures!
    let zero = a.alloc(Term::Lit(vint(0)));
    let div_zero = a.alloc(Term::Prim {
        prim: Prim::Div,
        args: vec![c10, zero],
    });
    let spec_true = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![t, c20, div_zero],
    });
    assert_eq!(run_term(&a, spec_true, atoms).expect("spec true"), vint(20));

    let spec_false = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![f, div_zero, c30],
    });
    assert_eq!(
        run_term(&a, spec_false, atoms).expect("spec false"),
        vint(30)
    );

    let i1 = a.alloc(Term::Lit(vint(1)));
    let spec_int = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![i1, c10, c20, c30],
    });
    assert_eq!(run_term(&a, spec_int, atoms).expect("spec int"), vint(20));

    let spec_cond_err = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![boom, c10, c20],
    });
    assert_eq!(
        run_term(&a, spec_cond_err, atoms).expect("spec cond err"),
        Value::Atom {
            name: err_sym,
            payload: Vec::new()
        }
    );

    let spec_short = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![t, c10],
    });
    assert!(matches!(
        run_term(&a, spec_short, atoms),
        Err(KernelError::InvalidTerm(_))
    ));
    let neg1 = a.alloc(Term::Lit(vint(-1)));
    let spec_neg = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![neg1, c10, c20],
    });
    assert!(matches!(
        run_term(&a, spec_neg, atoms),
        Err(KernelError::InvalidCondition { .. })
    ));
    let spec_oob = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![c10, c10, c20],
    });
    assert!(matches!(
        run_term(&a, spec_oob, atoms),
        Err(KernelError::InvalidCondition { .. })
    ));
    let unit = a.alloc(Term::Lit(Value::Unit));
    let spec_unit = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![unit, c10, c20],
    });
    assert!(matches!(
        run_term(&a, spec_unit, atoms),
        Err(KernelError::InvalidCondition { .. })
    ));
}

#[test]
fn dag_schedule_eval_scoping_free_vars_and_hashing() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let c0 = interner.intern("c0");
    let c1 = interner.intern("c1");
    let c2 = interner.intern("c2");
    let err_sym = interner.intern("fail_chunk");
    let mut a = TermArena::new();

    let vx = a.alloc(Term::Var(x));
    let vc0 = a.alloc(Term::Var(c0));
    let vc1 = a.alloc(Term::Var(c1));
    let k1 = a.alloc(Term::Lit(vint(1)));
    let k2 = a.alloc(Term::Lit(vint(2)));
    let b0 = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vx, k1],
    });
    let b1 = a.alloc(Term::Prim {
        prim: Prim::Mul,
        args: vec![vc0, k2],
    });
    let b2 = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vc0, vc1],
    });
    let dag_multi = a.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk { bind: c0, body: b0 },
            KernelDagChunk { bind: c1, body: b1 },
            KernelDagChunk { bind: c2, body: b2 },
        ],
        outputs: vec![c1, c2],
    });
    let dag_single = a.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk { bind: c0, body: b0 },
            KernelDagChunk { bind: c1, body: b1 },
            KernelDagChunk { bind: c2, body: b2 },
        ],
        outputs: vec![c2],
    });

    let fvs = free_vars(&a, dag_multi, &[]);
    assert!(fvs.contains(&x));
    assert!(!fvs.contains(&c0) && !fvs.contains(&c1) && !fvs.contains(&c2));

    let five = a.alloc(Term::Lit(vint(5)));
    let let_multi = a.alloc(Term::Let {
        name: x,
        value: five,
        body: dag_multi,
    });
    assert_eq!(
        run_term(&a, let_multi, atoms).expect("dag multi"),
        Value::Tuple(vec![vint(12), vint(18)])
    );
    let let_single = a.alloc(Term::Let {
        name: x,
        value: five,
        body: dag_single,
    });
    assert_eq!(
        run_term(&a, let_single, atoms).expect("dag single"),
        vint(18)
    );

    let boom = a.alloc(Term::Atom {
        name: err_sym,
        payload: Vec::new(),
    });
    let dag_fail = a.alloc(Term::DagSchedule {
        chunks: vec![
            KernelDagChunk {
                bind: c0,
                body: boom,
            },
            KernelDagChunk { bind: c1, body: b1 },
        ],
        outputs: vec![c1],
    });
    assert_eq!(
        run_term(&a, dag_fail, atoms).expect("dag fail"),
        Value::Atom {
            name: err_sym,
            payload: Vec::new()
        }
    );

    let dag_empty = a.alloc(Term::DagSchedule {
        chunks: Vec::new(),
        outputs: vec![x],
    });
    let let_empty = a.alloc(Term::Let {
        name: x,
        value: five,
        body: dag_empty,
    });
    assert_eq!(run_term(&a, let_empty, atoms).expect("dag empty"), vint(5));

    let h_multi = term_node_digest_with_interner(&a, dag_multi, Digest::ZERO, Some(&interner));
    let h_multi2 = term_node_digest_with_interner(&a, dag_multi, Digest::ZERO, Some(&interner));
    let h_single = term_node_digest_with_interner(&a, dag_single, Digest::ZERO, Some(&interner));
    assert_eq!(h_multi, h_multi2);
    assert_ne!(h_multi, h_single);

    let pf_a = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![k1, k2],
    });
    let pf_b = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![k1, k2],
    });
    assert_ne!(
        term_node_digest_with_interner(&a, pf_a, Digest::ZERO, Some(&interner)),
        term_node_digest_with_interner(&a, pf_b, Digest::ZERO, Some(&interner))
    );

    // ParBool hashing (And + Or) & SpeculativeSelect/Cancel/DagSchedule error + Fix discovery paths.
    let kt = a.alloc(Term::Lit(Value::Bool(true)));
    let kf = a.alloc(Term::Lit(Value::Bool(false)));
    let pb_and = a.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: false,
        operands: vec![kt, kf],
    });
    let pb_or = a.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::Or,
        full_scan: true,
        operands: vec![kt, kf],
    });
    assert_ne!(
        term_node_digest_with_interner(&a, pb_and, Digest::ZERO, Some(&interner)),
        term_node_digest_with_interner(&a, pb_or, Digest::ZERO, Some(&interner))
    );

    let spec_empty = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: Vec::new(),
    });
    assert!(run_term(&a, spec_empty, atoms).is_err());

    let cancel_bad_ty = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnFalse,
        branches: vec![five, kt],
    });
    assert!(run_term(&a, cancel_bad_ty, atoms).is_err());

    let cancel_or_bad_ty = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::CancelOnTrue,
        branches: vec![five, kf],
    });
    assert!(run_term(&a, cancel_or_bad_ty, atoms).is_err());

    let unit_t = a.alloc(Term::Lit(Value::Unit));
    let spec_bad_cond = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::SpeculativeSelect,
        branches: vec![unit_t, k1, k2],
    });
    assert!(run_term(&a, spec_bad_cond, atoms).is_err());

    let missing_sym = interner.intern("unbound_out");
    let dag_unbound = a.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: c0,
            body: five,
        }],
        outputs: vec![missing_sym],
    });
    assert!(run_term(&a, dag_unbound, atoms).is_err());

    let dag_unbound_multi = a.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: c0,
            body: five,
        }],
        outputs: vec![c0, missing_sym],
    });
    assert!(run_term(&a, dag_unbound_multi, atoms).is_err());

    // Fix discovery with ParFork and DagSchedule propagating FixPending.
    let fvar = interner.intern("f_self");
    let kvar = interner.intern("k_idx");
    let fref = a.alloc(Term::Var(fvar));
    let kref = a.alloc(Term::Var(kvar));
    let init_map = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let z0 = a.alloc(Term::Lit(vint(0)));
    let z1 = a.alloc(Term::Lit(vint(1)));
    let z2 = a.alloc(Term::Lit(vint(2)));
    let dom_rng = a.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let pending_call = a.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fref, z1],
    });
    let _ = kref;
    let pf_in_fix = a.alloc(Term::ParFork {
        join_mode: ParForkJoinMode::All,
        branches: vec![pending_call, five],
    });
    let fix_pf = a.alloc(Term::Fix {
        self_var: fvar,
        init: init_map,
        step: pf_in_fix,
        kind: zed_kernel::FixKind::Definedness {
            key_var: kvar,
            domain: Some(dom_rng),
        },
    });
    assert_eq!(
        run_term(&a, fix_pf, atoms),
        Err(KernelError::UndefinedCycle {
            keys: vec![vint(0), vint(1)]
        })
    );

    let dag_in_fix = a.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: c0,
            body: pending_call,
        }],
        outputs: vec![c0],
    });
    let fix_dag = a.alloc(Term::Fix {
        self_var: fvar,
        init: init_map,
        step: dag_in_fix,
        kind: zed_kernel::FixKind::Definedness {
            key_var: kvar,
            domain: Some(dom_rng),
        },
    });
    assert_eq!(
        run_term(&a, fix_dag, atoms),
        Err(KernelError::UndefinedCycle {
            keys: vec![vint(0), vint(1)]
        })
    );
}

#[test]
fn dag_in_fam_keeps_capture() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let c = interner.intern("c");
    let k = interner.intern("k");
    let ca = interner.intern("a");
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let two = arena.alloc(Term::Lit(vint(2)));
    let five = arena.alloc(Term::Lit(vint(5)));
    let c_ref = arena.alloc(Term::Var(c));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let dag = arena.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: ca,
            body: one,
        }],
        outputs: vec![ca],
    });
    let body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![dag, c_ref],
    });
    let fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: k,
        body,
    });
    let root = arena.alloc(Term::Let {
        name: c,
        value: five,
        body: fam,
    });
    let mut want = BTreeMap::new();
    want.insert(vint(0), vint(6));
    want.insert(vint(1), vint(6));
    assert_eq!(run_term(&arena, root, atoms), Ok(Value::Family(want)));
}

#[test]
fn dag_in_fix_step_keeps_capture() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let c = interner.intern("c");
    let f = interner.intern("f");
    let k = interner.intern("k");
    let ca = interner.intern("a");
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let two = arena.alloc(Term::Lit(vint(2)));
    let five = arena.alloc(Term::Lit(vint(5)));
    let init = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let c_ref = arena.alloc(Term::Var(c));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(two),
        inclusive: false,
    });
    let dag = arena.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: ca,
            body: one,
        }],
        outputs: vec![ca],
    });
    let step = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![dag, c_ref],
    });
    let fx = arena.alloc(Term::Fix {
        self_var: f,
        init,
        step,
        kind: zed_kernel::FixKind::Definedness {
            key_var: k,
            domain: Some(dom),
        },
    });
    let root = arena.alloc(Term::Let {
        name: c,
        value: five,
        body: fx,
    });
    let mut want = BTreeMap::new();
    want.insert(vint(0), vint(6));
    want.insert(vint(1), vint(6));
    assert_eq!(run_term(&arena, root, atoms), Ok(Value::Family(want)));
}

#[test]
fn dag_in_nested_fam_reads_inner_capture() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let c = interner.intern("c");
    let i = interner.intern("i");
    let j = interner.intern("j");
    let ca = interner.intern("a");
    let mut arena = TermArena::new();
    let zero = arena.alloc(Term::Lit(vint(0)));
    let one = arena.alloc(Term::Lit(vint(1)));
    let ten = arena.alloc(Term::Lit(vint(10)));
    let twenty = arena.alloc(Term::Lit(vint(20)));
    let c_ref = arena.alloc(Term::Var(c));
    let dom = arena.alloc(Term::Range {
        start: zero,
        end: Some(one),
        inclusive: false,
    });
    let dag = arena.alloc(Term::DagSchedule {
        chunks: vec![KernelDagChunk {
            bind: ca,
            body: one,
        }],
        outputs: vec![ca],
    });
    let inner_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![dag, c_ref],
    });
    let inner_fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: j,
        body: inner_body,
    });
    let inner_let = arena.alloc(Term::Let {
        name: c,
        value: twenty,
        body: inner_fam,
    });
    let inner_at = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![inner_let, zero],
    });
    let c_sub_c = arena.alloc(Term::Prim {
        prim: Prim::Sub,
        args: vec![c_ref, c_ref],
    });
    let outer_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![c_sub_c, inner_at],
    });
    let outer_fam = arena.alloc(Term::Fam {
        domain: dom,
        key_var: i,
        body: outer_body,
    });
    let root = arena.alloc(Term::Let {
        name: c,
        value: ten,
        body: outer_fam,
    });
    let mut want = BTreeMap::new();
    want.insert(vint(0), vint(21));
    assert_eq!(run_term(&arena, root, atoms), Ok(Value::Family(want)));
}
