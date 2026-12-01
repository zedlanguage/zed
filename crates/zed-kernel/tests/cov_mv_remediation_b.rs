//! Part B of targeted regression and coverage suite for Wave 7d Part 1
//! multi-vendor remediation (`cov_mv_remediation.rs` split to keep all test
//! files well under 1000 LOC).

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, ClassesMode, Commutes, DiscardMode, EvalConfig, EvalSession,
    FactAddr, FixKind, FixSchedule, FoldOp, FoldPolicy, KernelError, KeyPath, LineageEntry,
    LineageMap, MatchArm, MemoryPorts, Origin, OriginKind, Pattern, PortOp, Prim, Term, TermArena,
    TermId, Value, eval, eval_with_ports, fold_values_prim,
};
use zed_num::{CanonF64, Int};
use zed_span::Span;

fn mk_atoms(interner: &mut Interner) -> BuiltinAtoms {
    BuiltinAtoms::from_interner(interner)
}

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

fn lit_i(a: &mut TermArena, n: i64) -> TermId {
    a.alloc(Term::Lit(iv(n)))
}

fn mk_prim(a: &mut TermArena, prim: Prim, args: Vec<TermId>) -> TermId {
    a.alloc(Term::Prim { prim, args })
}

fn mk_range(a: &mut TermArena, lo: i64, hi: Option<i64>, inclusive: bool) -> TermId {
    let start = lit_i(a, lo);
    let end = hi.map(|h| lit_i(a, h));
    a.alloc(Term::Range {
        start,
        end,
        inclusive,
    })
}

#[test]
fn materialize_discard_and_pseq_dispatch_edges() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let k = interner.intern("k");
    let v = interner.intern("v");
    let x = interner.intern("x");
    let b_var = interner.intern("b_var");
    let unb = interner.intern("unbound_v");
    let f_sym = interner.intern("f");
    let err_atom = interner.intern("err_a");

    let mut env = BTreeMap::new();

    // 1. Materializing unbounded family fails with UnboundedFamily("materialize").
    let mut a = TermArena::new();
    let open_r = mk_range(&mut a, 0, None, false);
    let vk = a.alloc(Term::Var(k));
    let inf_fam = a.alloc(Term::Fam {
        domain: open_r,
        key_var: k,
        body: vk,
    });
    assert!(matches!(
        eval(&a, inf_fam, &mut env, atoms),
        Err(KernelError::UnboundedFamily("materialize"))
    ));

    // 2. PMap containing nested lazy family materialized via Union + PVec containing lazy family.
    let mut a = TermArena::new();
    let r2 = mk_range(&mut a, 0, Some(2), false);
    let vk = a.alloc(Term::Var(k));
    let lazy_fam = a.alloc(Term::Fam {
        domain: r2,
        key_var: k,
        body: vk,
    });
    let ef = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let l1 = lit_i(&mut a, 1);
    let l2 = lit_i(&mut a, 2);
    let l10 = lit_i(&mut a, 10);
    let pm_plain = mk_prim(&mut a, Prim::MapSet, vec![ef, l1, l10]);
    let pm_nested = mk_prim(&mut a, Prim::MapSet, vec![ef, l2, lazy_fam]);
    let union_pm = mk_prim(&mut a, Prim::Union, vec![pm_plain, pm_nested]);
    assert!(eval(&a, union_pm, &mut env, atoms).is_ok());

    let empty_tup = a.alloc(Term::Tuple(vec![]));
    let pvec_lazy = mk_prim(&mut a, Prim::ArrayPush, vec![empty_tup, lazy_fam]);
    let eq_pvec = mk_prim(&mut a, Prim::Eq, vec![pvec_lazy, pvec_lazy]);
    assert_eq!(eval(&a, eq_pvec, &mut env, atoms), Ok(Value::Bool(true)));

    // 3. Lazy ordering prim (Lt) on PVec & PBytes + TupleGet/BytesGet edges + Match on PVec/PBytes.
    let mut a = TermArena::new();
    let l0 = lit_i(&mut a, 0);
    let l1 = lit_i(&mut a, 1);
    let l2 = lit_i(&mut a, 2);
    let l3 = lit_i(&mut a, 3);
    let l9 = lit_i(&mut a, 9);
    let l77 = lit_i(&mut a, 77);
    let l88 = lit_i(&mut a, 88);
    let t_one = a.alloc(Term::Tuple(vec![l1]));
    let pv = mk_prim(&mut a, Prim::ArrayPush, vec![t_one, l2]);
    let b1 = a.alloc(Term::Lit(Value::Bytes(vec![1])));
    let b2 = a.alloc(Term::Lit(Value::Bytes(vec![2])));
    let pb = mk_prim(&mut a, Prim::BytesConcat, vec![b1, b2]);
    let t_13 = a.alloc(Term::Tuple(vec![l1, l3]));
    let lt_pv = mk_prim(&mut a, Prim::Lt, vec![pv, t_13]);
    let err_t = a.alloc(Term::Lit(Value::atom(err_atom)));
    let tg_atom = mk_prim(&mut a, Prim::TupleGet, vec![pv, err_t]);
    let tg_oob = mk_prim(&mut a, Prim::TupleGet, vec![pv, l9]);

    let vb = a.alloc(Term::Var(b_var));
    let bg_ok = mk_prim(&mut a, Prim::BytesGet, vec![vb, l1]);
    let bg_oob = mk_prim(&mut a, Prim::BytesGet, vec![vb, l9]);
    let bg_match = a.alloc(Term::Match {
        scrutinee: vb,
        arms: vec![MatchArm {
            pattern: Pattern::Lit(Value::Bytes(vec![1, 2])),
            body: l77,
        }],
    });
    let bg_body = a.alloc(Term::Tuple(vec![bg_ok, bg_oob, bg_match]));
    let bg_let = a.alloc(Term::Let {
        name: b_var,
        value: pb,
        body: bg_body,
    });

    let vx = a.alloc(Term::Var(x));
    let vv = a.alloc(Term::Var(v));
    let pv_oob = mk_prim(&mut a, Prim::TupleGet, vec![vx, l9]);
    let pv_lit_m = a.alloc(Term::Match {
        scrutinee: vx,
        arms: vec![MatchArm {
            pattern: Pattern::Lit(Value::Tuple(vec![iv(1), iv(2)])),
            body: l88,
        }],
    });
    let pv_tup_m = a.alloc(Term::Match {
        scrutinee: vx,
        arms: vec![
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(k)]),
                body: l0,
            },
            MatchArm {
                pattern: Pattern::Tuple(vec![Pattern::Bind(k), Pattern::Bind(v)]),
                body: vv,
            },
        ],
    });
    let pv_to_fam = mk_prim(&mut a, Prim::ArrayToFamily, vec![vx]);
    let pv_body = a.alloc(Term::Tuple(vec![pv_oob, pv_lit_m, pv_tup_m, pv_to_fam]));
    let pv_let = a.alloc(Term::Let {
        name: x,
        value: pv,
        body: pv_body,
    });

    let non_tup_body = mk_prim(&mut a, Prim::TupleGet, vec![vx, l0]);
    let non_tup_idx = a.alloc(Term::Let {
        name: x,
        value: err_t,
        body: non_tup_body,
    });
    let atom_call = a.alloc(Term::App {
        callee: err_t,
        args: vec![l1],
    });
    let all_ok = a.alloc(Term::Tuple(vec![
        lt_pv,
        tg_atom,
        tg_oob,
        bg_let,
        pv_let,
        non_tup_idx,
        atom_call,
    ]));
    assert!(eval(&a, all_ok, &mut env, atoms).is_ok());

    // 4. Error paths in eval_dispatch, eval_frames, coll_seq_prims, remap_prims.
    let mut a = TermArena::new();
    let v_unb = a.alloc(Term::Var(unb));
    let l0 = lit_i(&mut a, 0);
    let l1 = lit_i(&mut a, 1);
    let l2 = lit_i(&mut a, 2);
    let l3 = lit_i(&mut a, 3);
    let l5 = lit_i(&mut a, 5);
    let unbound_idx = mk_prim(&mut a, Prim::TupleGet, vec![v_unb, l0]);
    assert_eq!(
        eval(&a, unbound_idx, &mut env, atoms),
        Err(KernelError::UnboundVar(unb))
    );
    let bad_call = a.alloc(Term::App {
        callee: l5,
        args: vec![l1],
    });
    assert_eq!(
        eval(&a, bad_call, &mut env, atoms),
        Err(KernelError::NotCallable)
    );
    let bad_str = a.alloc(Term::Lit(Value::Str("no".to_owned())));
    let bad_range = a.alloc(Term::Range {
        start: bad_str,
        end: Some(l3),
        inclusive: false,
    });
    assert!(matches!(
        eval(&a, bad_range, &mut env, atoms),
        Err(KernelError::TypeMismatch { .. })
    ));
    let bad_rec_with = a.alloc(Term::RecordWith {
        target: l1,
        updates: vec![(f_sym, l2)],
    });
    assert_eq!(
        eval(&a, bad_rec_with, &mut env, atoms),
        Err(KernelError::MissingField(f_sym))
    );

    // ArrayToFamily on PBytes -> TypeMismatch; Classes(PairSeq) on PVec + non-pvec Lazy.
    let mut a = TermArena::new();
    let b1 = a.alloc(Term::Lit(Value::Bytes(vec![1])));
    let b2 = a.alloc(Term::Lit(Value::Bytes(vec![2])));
    let pb = mk_prim(&mut a, Prim::BytesConcat, vec![b1, b2]);
    let atf_pb = mk_prim(&mut a, Prim::ArrayToFamily, vec![pb]);
    assert!(matches!(
        eval(&a, atf_pb, &mut env, atoms),
        Err(KernelError::TypeMismatch {
            prim: Prim::ArrayToFamily
        })
    ));
    let l1 = lit_i(&mut a, 1);
    let l2 = lit_i(&mut a, 2);
    let pair = a.alloc(Term::Tuple(vec![l1, l2]));
    let empty_t = a.alloc(Term::Tuple(vec![]));
    let pv_edges = mk_prim(&mut a, Prim::ArrayPush, vec![empty_t, pair]);
    let cls_ok = mk_prim(&mut a, Prim::Classes(ClassesMode::PairSeq), vec![pv_edges]);
    assert!(eval(&a, cls_ok, &mut env, atoms).is_ok());

    let cls_bad = mk_prim(&mut a, Prim::Classes(ClassesMode::PairSeq), vec![pb]);
    assert!(matches!(
        eval(&a, cls_bad, &mut env, atoms),
        Err(KernelError::TypeMismatch { .. })
    ));

    // Coll seq prims type mismatches.
    for prim in [
        Prim::ArrayPush,
        Prim::ArrayPop,
        Prim::ArraySet,
        Prim::ArrayConcat,
        Prim::ArraySlice,
        Prim::BytesConcat,
        Prim::BytesSlice,
    ] {
        let mut a_m = TermArena::new();
        let x1 = lit_i(&mut a_m, 1);
        let x2 = lit_i(&mut a_m, 2);
        let x3 = lit_i(&mut a_m, 3);
        let t = mk_prim(&mut a_m, prim, vec![x1, x2, x3]);
        assert!(matches!(
            eval(&a_m, t, &mut env, atoms),
            Err(KernelError::TypeMismatch { .. })
        ));
    }

    // Discard TopDown on nested family (family_discard.rs).
    let mut a = TermArena::new();
    let nested_src = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        iv(0),
        Value::Family(BTreeMap::from([(iv(1), iv(10))])),
    )]))));
    let tr = a.alloc(Term::Lit(Value::Bool(true)));
    let td = a.alloc(Term::Discard {
        source: nested_src,
        key_var: k,
        val_var: v,
        pred: tr,
        mode: DiscardMode::TopDown,
    });
    assert!(eval(&a, td, &mut env, atoms).is_ok());
}

#[test]
fn fold_reduce_fix_lineage_analysis_edges() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let k_sym = interner.intern("k");
    let self_sym = interner.intern("self");
    let p_out = interner.intern("out_cap");
    let h_sym = interner.intern("helper");
    let err_a = interner.intern("boom");

    let mut env = BTreeMap::new();

    // 1. CanonicalTreeFold empty + fold_values_prim error + closure Compensated edges.
    let empty_tree = CanonicalTreeFold::new();
    assert_eq!(empty_tree.finish(&mut |x, _| Ok(x)), Ok(None));
    assert!(matches!(
        fold_values_prim(
            Prim::Add,
            vec![Value::Str("x".to_owned()), Value::Str("y".to_owned())],
            None,
            FoldPolicy::Default,
            atoms,
        ),
        Err(KernelError::TypeMismatch { .. })
    ));

    let mut a = TermArena::new();
    let empty_fam = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let va = a.alloc(Term::Var(a_sym));
    let vb = a.alloc(Term::Var(b_sym));
    let add_b = mk_prim(&mut a, Prim::Add, vec![va, vb]);
    let mul_b = mk_prim(&mut a, Prim::Mul, vec![va, vb]);
    let add_cl = a.alloc(Term::Lambda {
        params: vec![a_sym, b_sym],
        body: add_b,
    });
    let non_add_cl = a.alloc(Term::Lambda {
        params: vec![a_sym, b_sym],
        body: mul_b,
    });
    let comp_empty = a.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Func {
            func: add_cl,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert_eq!(
        eval(&a, comp_empty, &mut env, atoms),
        Ok(Value::F64(CanonF64::new(-0.0)))
    );
    let l1 = lit_i(&mut a, 1);
    let comp_bad_id = a.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Func {
            func: add_cl,
            consumes_atoms: false,
        },
        identity: Some(l1),
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert!(matches!(
        eval(&a, comp_bad_id, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    let comp_bad_cl = a.alloc(Term::Fold {
        source: empty_fam,
        op: FoldOp::Func {
            func: non_add_cl,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert!(matches!(
        eval(&a, comp_bad_cl, &mut env, atoms),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    let fold_non_fam = a.alloc(Term::Fold {
        source: l1,
        op: FoldOp::Prim(Prim::Add),
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert!(matches!(
        eval(&a, fold_non_fam, &mut env, atoms),
        Err(KernelError::TypeMismatch { .. })
    ));
    let atom_fam = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        iv(0),
        Value::atom(err_a),
    )]))));
    let atom_fn = a.alloc(Term::Lit(Value::atom(err_a)));
    let atom_fold = a.alloc(Term::Fold {
        source: atom_fam,
        op: FoldOp::Func {
            func: atom_fn,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    assert!(eval(&a, atom_fold, &mut env, atoms).is_ok());

    // Multi-level nested Fold with provenance enabled (family_fold.rs:195,218-227).
    let nested_lvl = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (
            iv(0),
            Value::Family(BTreeMap::from([(iv(0), iv(3)), (iv(1), iv(4))])),
        ),
        (iv(1), Value::Family(BTreeMap::from([(iv(0), iv(5))]))),
    ]))));
    let l0 = lit_i(&mut a, 0);
    let fold_lvl2 = a.alloc(Term::Fold {
        source: nested_lvl,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(l0),
        depth: 2,
        policy: FoldPolicy::Default,
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::with_provenance(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        Digest::from_bytes([2; 32]),
    )
    .with_interner(&interner);
    assert!(sess.eval(fold_lvl2).is_ok());

    // 2. Bounded capacity replay: reverse key discovery + replay UndefinedCycle rollback (fix_bounded.rs).
    let mut a = TermArena::new();
    let vk = a.alloc(Term::Var(k_sym));
    let vself = a.alloc(Term::Var(self_sym));
    let va = a.alloc(Term::Var(a_sym));
    let l0 = lit_i(&mut a, 0);
    let l1 = lit_i(&mut a, 1);
    let l2 = lit_i(&mut a, 2);
    let l10 = lit_i(&mut a, 10);
    let full_lit = a.alloc(Term::Lit(Value::atom(atoms.full)));
    let push_val = a.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: vk,
    }));
    let k_eq_2 = mk_prim(&mut a, Prim::Eq, vec![vk, l2]);
    let k_eq_1 = mk_prim(&mut a, Prim::Eq, vec![vk, l1]);
    let dep_1 = mk_prim(&mut a, Prim::At, vec![vself, l1]);
    let dep_0 = mk_prim(&mut a, Prim::At, vec![vself, l0]);
    let is_full = mk_prim(&mut a, Prim::Eq, vec![va, full_lit]);
    let if_full = a.alloc(Term::If {
        cond: is_full,
        then_br: dep_1,
        else_br: l10,
    });
    let branch_1 = a.alloc(Term::Let {
        name: a_sym,
        value: push_val,
        body: if_full,
    });
    let branch_0 = a.alloc(Term::Let {
        name: b_sym,
        value: push_val,
        body: l1,
    });
    let branch_2 = mk_prim(&mut a, Prim::Add, vec![dep_1, dep_0]);
    let inner_if = a.alloc(Term::If {
        cond: k_eq_1,
        then_br: branch_1,
        else_br: branch_0,
    });
    let step = a.alloc(Term::If {
        cond: k_eq_2,
        then_br: branch_2,
        else_br: inner_if,
    });
    let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let dom3 = mk_range(&mut a, 0, Some(3), false);
    let fix_t = a.alloc(Term::Fix {
        self_var: self_sym,
        init: empty_f,
        step,
        kind: FixKind::Definedness {
            key_var: k_sym,
            domain: Some(dom3),
        },
    });
    let query = mk_prim(&mut a, Prim::At, vec![fix_t, l2]);
    let mut cap_ports = MemoryPorts::new();
    cap_ports.add_output(p_out, Commutes::All, Some(1));
    let res = eval_with_ports(
        &a,
        query,
        &mut env,
        &mut cap_ports,
        atoms,
        EvalConfig {
            fix_schedule: FixSchedule::Pull,
            ..EvalConfig::default()
        },
    );
    assert!(matches!(res, Err(KernelError::UndefinedCycle { .. })));
    assert!(cap_ports.output_entries(p_out).is_empty());

    // 3. LineageMap exact self-update, overwrite cleanup, cycle boundary, unrecorded source.
    let mut lm = LineageMap::new();
    let d1 = Digest::from_bytes([1; 32]);
    let d2 = Digest::from_bytes([2; 32]);
    let kp0 = KeyPath::from_value(&iv(0));
    let kp1 = KeyPath::from_value(&iv(1));
    let kp_ghost = KeyPath::from_value(&iv(99));
    let addr0 = FactAddr::new(d1, kp0.clone());
    let addr1 = FactAddr::new(d2, kp1.clone());
    let mk_entry = |kp: &KeyPath, addr: &FactAddr, srcs: Vec<KeyPath>| LineageEntry {
        target: kp.clone(),
        origin: Origin::new(addr.clone(), Span::synthetic(), None, OriginKind::FamEntry),
        sources: srcs,
        failure_atom: None,
    };
    lm.record_with_addrs(
        mk_entry(&kp0, &addr0, vec![kp_ghost.clone()]),
        vec![addr1.clone()],
    );
    lm.record_with_addrs(
        mk_entry(&kp0, &addr0, vec![kp0.clone()]),
        vec![addr0.clone()],
    );
    lm.record_with_addrs(
        mk_entry(&kp1, &addr1, vec![kp0.clone()]),
        vec![addr0.clone()],
    );
    let cyc = lm.trace_back_addr(&addr0);
    assert!(!cyc.is_empty());
    let d3 = Digest::from_bytes([3; 32]);
    let kp2 = KeyPath::from_value(&iv(2));
    let addr2 = FactAddr::new(d3, kp2.clone());
    lm.record(mk_entry(&kp2, &addr2, vec![kp_ghost.clone(), kp2.clone()]));
    let tb = lm.trace_back(&kp2);
    assert!(tb.contains(&kp_ghost));

    // 4. analysis_ports.rs: Let-bound helper closure called inside Fam triggers eager push check.
    let mut a = TermArena::new();
    let va = a.alloc(Term::Var(a_sym));
    let push_a = a.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: va,
    }));
    let helper_fn = a.alloc(Term::Lambda {
        params: vec![a_sym],
        body: push_a,
    });
    let dom2 = mk_range(&mut a, 0, Some(2), false);
    let vh = a.alloc(Term::Var(h_sym));
    let vk = a.alloc(Term::Var(k_sym));
    let call_h = a.alloc(Term::App {
        callee: vh,
        args: vec![vk],
    });
    let fam_call = a.alloc(Term::Fam {
        domain: dom2,
        key_var: k_sym,
        body: call_h,
    });
    let prog = a.alloc(Term::Let {
        name: h_sym,
        value: helper_fn,
        body: fam_call,
    });
    let mut p_eager = MemoryPorts::new();
    p_eager.add_output(p_out, Commutes::All, None);
    assert!(
        eval_with_ports(
            &a,
            prog,
            &mut env,
            &mut p_eager,
            atoms,
            EvalConfig::default()
        )
        .is_ok()
    );
    assert_eq!(p_eager.output_entries(p_out).len(), 2);
}
