//! Exhaustive unit tests covering `analysis`, `value`, `prim`, `reduce`,
//! `eval`, `eval_frames`, `eval_gen`, `port`, and `term` paths and error cases.

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, Commutes, DiscardMode, EvalConfig, EvalSession, FixKind, FoldOp, FoldPolicy,
    KernelError, MatchArm, MemoryPorts, Pattern, PortHost, PortOp, Prim, ReindexWitness, Term,
    TermArena, TermId, Value, eval, eval_with_ports,
};

fn int_lit(arena: &mut TermArena, n: i64) -> TermId {
    arena.alloc(Term::Lit(Value::Int(Int::from(n))))
}

#[test]
fn eval_control_errors_match_ports_and_nested_tx() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let p_out = interner.intern("out");
    let p_inter = interner.intern("rng");
    let p_unk = interner.intern("unk");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let i1 = int_lit(&mut arena, 1);
    let err = arena.alloc(Term::Lit(Value::atom(atoms.div_by_zero)));
    let bad_if = arena.alloc(Term::If {
        cond: i1,
        then_br: i1,
        else_br: i1,
    });
    let atom_if = arena.alloc(Term::If {
        cond: err,
        then_br: i1,
        else_br: i1,
    });
    assert_eq!(
        eval(&arena, TermId(9999), &mut env, atoms),
        Err(KernelError::InvalidTerm(TermId(9999)))
    );
    assert_eq!(
        eval(&arena, bad_if, &mut env, atoms),
        Err(KernelError::InvalidCondition { context: "if" })
    );
    assert_eq!(
        eval(&arena, atom_if, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );

    // Empty tuple/keypath/record/atom/0-arg app, NotCallable, ArityMismatch, atom call & field.
    let e_tup = arena.alloc(Term::Tuple(vec![]));
    let e_kp = arena.alloc(Term::KeyPath(vec![]));
    let e_rec = arena.alloc(Term::Record(vec![]));
    let lam0 = arena.alloc(Term::Lambda {
        params: vec![],
        body: i1,
    });
    let app0 = arena.alloc(Term::App {
        callee: lam0,
        args: vec![],
    });
    let app_atom = arena.alloc(Term::App {
        callee: err,
        args: vec![i1],
    });
    let app_bad = arena.alloc(Term::App {
        callee: i1,
        args: vec![],
    });
    let app_arity = arena.alloc(Term::App {
        callee: lam0,
        args: vec![i1],
    });
    let fld_atom = arena.alloc(Term::Field {
        target: err,
        field: x,
    });
    let fld_bad = arena.alloc(Term::Field {
        target: i1,
        field: x,
    });
    let rng_atom = arena.alloc(Term::Range {
        start: err,
        end: None,
        inclusive: false,
    });
    let rng_end_atom = arena.alloc(Term::Range {
        start: i1,
        end: Some(err),
        inclusive: false,
    });
    let rng_bad = arena.alloc(Term::Range {
        start: e_tup,
        end: None,
        inclusive: false,
    });
    let rng_end_bad = arena.alloc(Term::Range {
        start: i1,
        end: Some(e_tup),
        inclusive: false,
    });
    assert_eq!(
        eval(&arena, e_tup, &mut env, atoms),
        Ok(Value::Tuple(vec![]))
    );
    assert_eq!(
        eval(&arena, e_kp, &mut env, atoms),
        Ok(Value::KeyPath(vec![]))
    );
    assert_eq!(
        eval(&arena, e_rec, &mut env, atoms),
        Ok(Value::Record(BTreeMap::new()))
    );
    assert_eq!(
        eval(&arena, app0, &mut env, atoms),
        Ok(Value::Int(Int::one()))
    );
    assert_eq!(
        eval(&arena, app_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, app_bad, &mut env, atoms),
        Err(KernelError::NotCallable)
    );
    assert_eq!(
        eval(&arena, app_arity, &mut env, atoms),
        Err(KernelError::ArityMismatch {
            expected: 0,
            got: 1
        })
    );
    assert_eq!(
        eval(&arena, fld_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, fld_bad, &mut env, atoms),
        Err(KernelError::MissingField(x))
    );
    assert_eq!(
        eval(&arena, rng_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, rng_end_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert!(eval(&arena, rng_bad, &mut env, atoms).is_err());
    assert!(eval(&arena, rng_end_bad, &mut env, atoms).is_err());

    // Match: Tuple, AnyAtom(Some), AnyAtom(None), NonExhaustiveMatch.
    let tup2 = arena.alloc(Term::Tuple(vec![i1, err]));
    let x_var = arena.alloc(Term::Var(x));
    let m_tup = arena.alloc(Term::Match {
        scrutinee: tup2,
        arms: vec![MatchArm {
            pattern: Pattern::Tuple(vec![
                Pattern::Lit(Value::Int(Int::one())),
                Pattern::AnyAtom(Some(x)),
            ]),
            body: x_var,
        }],
    });
    assert_eq!(
        eval(&arena, m_tup, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    let m_fail = arena.alloc(Term::Match {
        scrutinee: i1,
        arms: vec![],
    });
    assert_eq!(
        eval(&arena, m_fail, &mut env, atoms),
        Err(KernelError::NonExhaustiveMatch)
    );

    // Generator atom propagation & non-family errors + eager Reindex/Discard port push + nested port tx.
    let fam_atom = arena.alloc(Term::Fam {
        domain: err,
        key_var: x,
        body: i1,
    });
    let reidx_atom = arena.alloc(Term::Reindex {
        source: err,
        key_var: x,
        val_var: None,
        new_key: i1,
        new_val: None,
        witness: ReindexWitness::Identity,
    });
    let disc_atom = arena.alloc(Term::Discard {
        source: err,
        key_var: x,
        val_var: x,
        pred: i1,
        mode: DiscardMode::Shallow,
    });
    let fold_atom = arena.alloc(Term::Fold {
        source: err,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&arena, fam_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, reidx_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, disc_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval(&arena, fold_atom, &mut env, atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );

    let mut ports = MemoryPorts::new();
    ports.add_output(p_out, Commutes::All, Some(1));
    ports.add_interchangeable(p_inter, 7);
    assert!(ports.canonical_values(p_unk).is_empty());
    assert!(ports.push(p_unk, None, Value::Unit, &[], atoms).is_err());
    let lkp_inter = ports
        .lookup(p_inter, &Value::Int(Int::one()), &[], atoms)
        .unwrap();
    assert!(matches!(lkp_inter, Value::Int(_)));
    let m1 = ports.begin_tx();
    let m2 = ports.begin_tx();
    assert_eq!(
        ports.push(p_out, None, Value::Int(Int::one()), &[], atoms),
        Ok(Value::atom(atoms.ok))
    );
    let taken = ports.take_tx(m2);
    ports.apply_committed(taken, atoms).unwrap();
    let taken_outer = ports.take_tx(m1);
    ports.apply_committed(taken_outer, atoms).unwrap();
    assert_eq!(ports.canonical_values(p_out), vec![Value::Int(Int::one())]);

    let s = EvalSession::new(
        &arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    assert!(s.env().is_empty());
    let _ = eval_with_ports(
        &arena,
        i1,
        &mut env,
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
}

#[test]
fn app_tail_unwind_lattice_join_and_port_atom_key_edges() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a = interner.intern("a");
    let x = interner.intern("x");
    let p_none = interner.intern("p_none");
    let mut arena = TermArena::new();
    let mut env = BTreeMap::new();

    let z0 = int_lit(&mut arena, 0);
    let t1 = int_lit(&mut arena, 1);
    let t5 = int_lit(&mut arena, 5);
    let t42 = int_lit(&mut arena, 42);
    let b_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let err_a = Value::atom(atoms.invalid);
    let thunk = arena.alloc(Term::Lambda {
        params: vec![],
        body: t42,
    });
    let call0 = arena.alloc(Term::App {
        callee: thunk,
        args: vec![],
    });
    let atom_callee = arena.alloc(Term::Lit(err_a.clone()));
    let call_atom = arena.alloc(Term::App {
        callee: atom_callee,
        args: vec![t1],
    });
    let call_bad = arena.alloc(Term::App {
        callee: t5,
        args: vec![],
    });
    let call_arity = arena.alloc(Term::App {
        callee: thunk,
        args: vec![t1],
    });
    let non_tail = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![call0, call0],
    });
    let tail_in_let = arena.alloc(Term::Let {
        name: a,
        value: t1,
        body: call0,
    });
    let wrap_tail = arena.alloc(Term::Lambda {
        params: vec![x],
        body: tail_in_let,
    });
    let call_wrap_tail = arena.alloc(Term::App {
        callee: wrap_tail,
        args: vec![t1],
    });
    let bad_lam_body = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![t1, b_true],
    });
    let err_in_lam = arena.alloc(Term::Lambda {
        params: vec![x],
        body: bad_lam_body,
    });
    let call_err_lam = arena.alloc(Term::App {
        callee: err_in_lam,
        args: vec![t1],
    });
    let lat_atom_join = arena.alloc(Term::Fix {
        self_var: x,
        init: t1,
        step: t1,
        kind: FixKind::Lattice { join: atom_callee },
    });
    let lat_bad_arity = arena.alloc(Term::Fix {
        self_var: x,
        init: t1,
        step: t1,
        kind: FixKind::Lattice { join: thunk },
    });
    assert_eq!(
        eval(&arena, call0, &mut env, atoms),
        Ok(Value::Int(Int::from(42)))
    );
    assert_eq!(eval(&arena, call_atom, &mut env, atoms), Ok(err_a.clone()));
    assert_eq!(
        eval(&arena, call_bad, &mut env, atoms),
        Err(KernelError::NotCallable)
    );
    assert_eq!(
        eval(&arena, call_arity, &mut env, atoms),
        Err(KernelError::ArityMismatch {
            expected: 0,
            got: 1
        })
    );
    assert_eq!(
        eval(&arena, non_tail, &mut env, atoms),
        Ok(Value::Int(Int::from(84)))
    );
    assert_eq!(
        eval(&arena, call_wrap_tail, &mut env, atoms),
        Ok(Value::Int(Int::from(42)))
    );
    assert_eq!(
        eval(&arena, call_err_lam, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    );
    assert_eq!(eval(&arena, lat_atom_join, &mut env, atoms), Ok(err_a));
    assert_eq!(
        eval(&arena, lat_bad_arity, &mut env, atoms),
        Err(KernelError::ArityMismatch {
            expected: 0,
            got: 2
        })
    );

    let mut ports = MemoryPorts::new();
    ports.add_output(p_none, Commutes::None, None);
    let push_none = arena.alloc(Term::Port(PortOp::Push {
        port: p_none,
        key: None,
        value: t1,
    }));
    let app_with_push = arena.alloc(Term::App {
        callee: thunk,
        args: vec![push_none],
    });
    assert!(zed_kernel::analysis::has_eager_port_push(
        &arena,
        app_with_push,
        &ports
    ));
    let r01 = arena.alloc(Term::Range {
        start: z0,
        end: Some(t1),
        inclusive: false,
    });
    let x_var = arena.alloc(Term::Var(x));
    let reidx_push = arena.alloc(Term::Reindex {
        source: r01,
        key_var: x,
        val_var: None,
        new_key: x_var,
        new_val: Some(push_none),
        witness: ReindexWitness::Identity,
    });
    assert!(matches!(
        eval_with_ports(
            &arena,
            reidx_push,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Err(KernelError::DisallowedPortInPureRegion { .. })
    ));
    let port_lk_atom = arena.alloc(Term::Port(PortOp::Lookup {
        port: p_none,
        key: atom_callee,
    }));
    let port_push_atom_k = arena.alloc(Term::Port(PortOp::Push {
        port: p_none,
        key: Some(atom_callee),
        value: t1,
    }));
    assert_eq!(
        eval_with_ports(
            &arena,
            port_lk_atom,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Ok(Value::atom(atoms.invalid))
    );
    assert_eq!(
        eval_with_ports(
            &arena,
            port_push_atom_k,
            &mut env,
            &mut ports,
            atoms,
            EvalConfig::default()
        ),
        Ok(Value::atom(atoms.invalid))
    );
}

#[test]
fn par_bool_eval_dispatch_edges_and_fix_pending() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let e1 = interner.intern("e1");
    let e2 = interner.intern("e2");
    let self_v = interner.intern("f");
    let k_var = interner.intern("k");
    let mut arena = TermArena::new();
    let t_true = arena.alloc(Term::Lit(Value::Bool(true)));
    let t_false = arena.alloc(Term::Lit(Value::Bool(false)));
    let t_int = arena.alloc(Term::Lit(Value::Int(Int::from(7))));
    let t_a1 = arena.alloc(Term::Lit(Value::atom(e1)));
    let t_a2 = arena.alloc(Term::Lit(Value::atom(e2)));
    let mut env = std::collections::BTreeMap::new();

    // Empty operand identities for And/Or.
    let empty_and = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: false,
        operands: vec![],
    });
    let empty_or = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::Or,
        full_scan: false,
        operands: vec![],
    });
    assert_eq!(
        eval(&arena, empty_and, &mut env, atoms),
        Ok(Value::Bool(true))
    );
    assert_eq!(
        eval(&arena, empty_or, &mut env, atoms),
        Ok(Value::Bool(false))
    );

    // Short-circuit vs full_scan with multiple atoms (preserving leftmost atom) + non-bool error.
    let sc_and = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: false,
        operands: vec![t_false, t_a1],
    });
    let sc_atom = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::Or,
        full_scan: false,
        operands: vec![t_a1, t_true],
    });
    let fs_multi = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: true,
        operands: vec![t_true, t_a1, t_a2, t_false],
    });
    let fs_or = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::Or,
        full_scan: true,
        operands: vec![t_false, t_true],
    });
    let bad_cond = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: false,
        operands: vec![t_int, t_true],
    });
    assert_eq!(
        eval(&arena, sc_and, &mut env, atoms),
        Ok(Value::Bool(false))
    );
    assert_eq!(eval(&arena, sc_atom, &mut env, atoms), Ok(Value::atom(e1)));
    assert_eq!(eval(&arena, fs_multi, &mut env, atoms), Ok(Value::atom(e1)));
    assert_eq!(eval(&arena, fs_or, &mut env, atoms), Ok(Value::Bool(true)));
    assert_eq!(
        eval(&arena, bad_cond, &mut env, atoms),
        Err(KernelError::InvalidCondition {
            context: "par_bool",
        })
    );

    // `ParBool` evaluated during `Term::Fix` discovery handles `fix_pending` cleanly.
    let z0 = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let z1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let dom = arena.alloc(Term::Range {
        start: z0,
        end: Some(z1),
        inclusive: true,
    });
    let k_ref = arena.alloc(Term::Var(k_var));
    let f_ref = arena.alloc(Term::Var(self_v));
    let is_zero = arena.alloc(Term::Prim {
        prim: Prim::Eq,
        args: vec![k_ref, z0],
    });
    let lookup_0 = arena.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![f_ref, z0],
    });
    let pb_in_fix = arena.alloc(Term::ParBool {
        op: zed_kernel::ParBoolOp::And,
        full_scan: false,
        operands: vec![lookup_0, t_true],
    });
    let fam_body = arena.alloc(Term::If {
        cond: is_zero,
        then_br: t_true,
        else_br: pb_in_fix,
    });
    let empty_fam = arena.alloc(Term::Lit(Value::Family(std::collections::BTreeMap::new())));
    let fix_term = arena.alloc(Term::Fix {
        self_var: self_v,
        init: empty_fam,
        step: fam_body,
        kind: FixKind::Definedness {
            key_var: k_var,
            domain: Some(dom),
        },
    });
    let out = eval(&arena, fix_term, &mut env, atoms).expect("fix par_bool");
    assert!(matches!(out, Value::Family(ref m) if m.len() == 2));
}
