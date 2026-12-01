//! Part B of targeted regression and coverage suite for Wave 7d Part 1
//! multi-vendor remediation (`cov_mv_remediation.rs` split to keep all test
//! files well under 1000 LOC).

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, CanonicalTreeFold, ClassesMode, Commutes, EvalConfig, EvalSession, FixKind,
    FixSchedule, FoldOp, FoldPolicy, KernelError, MemoryPorts, PortOp, Prim, Term, TermArena,
    TermId, Value, eval, eval_with_ports, fold_values_prim,
};
use zed_num::{CanonF64, Int};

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
fn round2_fold_fix_remap_analysis_edges() {
    let mut interner = Interner::new();
    let atoms = mk_atoms(&mut interner);
    let a_s = interner.intern("a");
    let b_s = interner.intern("b");
    let k_s = interner.intern("k");
    let h_s = interner.intern("h");
    let self_s = interner.intern("self");
    let x_s = interner.intern("x");
    let p_out = interner.intern("p_out");
    let mut env = BTreeMap::new();

    // 1. reduce.rs: CanonicalTreeFold::current_prefix + error propagation + fold_values_prim edges.
    let mut tree = CanonicalTreeFold::new();
    assert_eq!(tree.current_prefix(&mut |x, _| Ok(x)), Ok(None));
    assert!(tree.push(iv(1), &mut |x, _| Ok(x)).is_ok());
    assert!(tree.push(iv(2), &mut |x, _| Ok(x)).is_ok());
    assert!(tree.push(iv(3), &mut |x, _| Ok(x)).is_ok());
    assert!(tree.current_prefix(&mut |x, _| Ok(x)).is_ok());
    assert_eq!(
        tree.current_prefix(&mut |_, _| Err(KernelError::OutOfFuel)),
        Err(KernelError::OutOfFuel)
    );
    assert_eq!(
        tree.finish(&mut |_, _| Err(KernelError::OutOfFuel)),
        Err(KernelError::OutOfFuel)
    );
    let mut tree_err = CanonicalTreeFold::new();
    assert!(tree_err.push(iv(1), &mut |x, _| Ok(x)).is_ok());
    assert_eq!(
        tree_err.push(iv(2), &mut |_, _| Err(KernelError::OutOfFuel)),
        Err(KernelError::OutOfFuel)
    );
    assert!(matches!(
        fold_values_prim(
            Prim::Add,
            vec![],
            Some(Value::Str("bad".to_owned())),
            FoldPolicy::Default,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    assert!(matches!(
        fold_values_prim(
            Prim::Add,
            vec![],
            Some(iv(1)),
            FoldPolicy::Compensated,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    assert!(matches!(
        fold_values_prim(
            Prim::Add,
            vec![iv(1), Value::F64(CanonF64::new(2.0))],
            None,
            FoldPolicy::Default,
            atoms,
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    assert!(matches!(
        fold_values_prim(
            Prim::Add,
            vec![iv(1), iv(2)],
            None,
            FoldPolicy::Compensated,
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Add })
    ));
    assert_eq!(
        fold_values_prim(Prim::Add, vec![], None, FoldPolicy::Compensated, atoms),
        Ok(Value::F64(CanonF64::new(-0.0)))
    );
    assert!(
        fold_values_prim(
            Prim::Add,
            vec![Value::atom(a_s), iv(1)],
            Some(Value::atom(b_s)),
            FoldPolicy::Default,
            atoms,
        )
        .is_ok()
    );

    // 2. family_fold.rs: is_float_add_closure false cases + depth-2 empty/non-family + depth-3 provenance.
    let mut a = TermArena::new();
    let va = a.alloc(Term::Var(a_s));
    let vb = a.alloc(Term::Var(b_s));
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let cl_const = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: z1,
    });
    let add_aa = mk_prim(&mut a, Prim::Add, vec![va, va]);
    let cl_aa = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: add_aa,
    });
    let add_a1 = mk_prim(&mut a, Prim::Add, vec![va, z1]);
    let cl_a1 = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: add_a1,
    });
    let cl_dup_param = a.alloc(Term::Lambda {
        params: vec![a_s, a_s],
        body: add_aa,
    });
    let add_1arg = mk_prim(&mut a, Prim::Add, vec![va]);
    let cl_1arg = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: add_1arg,
    });
    for bad_cl in [cl_const, cl_aa, cl_a1, cl_dup_param, cl_1arg] {
        let f_bad = a.alloc(Term::Fold {
            source: empty_f,
            op: FoldOp::Func {
                func: bad_cl,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy: FoldPolicy::Compensated,
        });
        assert!(matches!(
            eval(&a, f_bad, &mut env, atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        ));
    }
    let add_ba = mk_prim(&mut a, Prim::Add, vec![vb, va]);
    let cl_ba = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: add_ba,
    });
    let f_ba = a.alloc(Term::Fold {
        source: empty_f,
        op: FoldOp::Func {
            func: cl_ba,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Compensated,
    });
    assert_eq!(
        eval(&a, f_ba, &mut env, atoms),
        Ok(Value::F64(CanonF64::new(-0.0)))
    );
    let fold_d2_empty = a.alloc(Term::Fold {
        source: empty_f,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(z0),
        depth: 2,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&a, fold_d2_empty, &mut env, atoms),
        Ok(Value::Family(BTreeMap::new()))
    );
    let flat_f = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(iv(0), iv(5))]))));
    let fold_d2_bad = a.alloc(Term::Fold {
        source: flat_f,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(z0),
        depth: 2,
        policy: FoldPolicy::Default,
    });
    assert_eq!(
        eval(&a, fold_d2_bad, &mut env, atoms),
        Err(KernelError::InvalidDepth {
            expected: 2,
            actual: 1
        })
    );
    let nested3 = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
        iv(0),
        Value::Family(BTreeMap::from([(
            iv(1),
            Value::Family(BTreeMap::from([(iv(2), iv(7)), (iv(3), iv(8))])),
        )])),
    )]))));
    let fold_d3 = a.alloc(Term::Fold {
        source: nested3,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(z0),
        depth: 3,
        policy: FoldPolicy::Default,
    });
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::with_provenance(
        &a,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
        Digest::from_bytes([4; 32]),
    )
    .with_interner(&interner);
    assert!(sess.eval(fold_d3).is_ok());

    // 3. remap_prims.rs: MapInverse/MapImage on PVec + Classes(PairSeq) with Lazy PVec/PBytes element.
    let mut a = TermArena::new();
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let t1 = a.alloc(Term::Tuple(vec![z1]));
    let pv = mk_prim(&mut a, Prim::ArrayPush, vec![t1, z2]);
    let inv_pv = mk_prim(&mut a, Prim::MapInverse, vec![pv]);
    let img_pv = mk_prim(&mut a, Prim::MapImage, vec![pv]);
    let empty_t = a.alloc(Term::Tuple(vec![]));
    let pairs_with_pvec = mk_prim(&mut a, Prim::ArrayPush, vec![empty_t, pv]);
    let cls_pvec = mk_prim(
        &mut a,
        Prim::Classes(ClassesMode::PairSeq),
        vec![pairs_with_pvec],
    );
    let ok_remaps = a.alloc(Term::Tuple(vec![inv_pv, img_pv, cls_pvec]));
    assert!(eval(&a, ok_remaps, &mut env, atoms).is_ok());

    let b1 = a.alloc(Term::Lit(Value::Bytes(vec![1])));
    let b2 = a.alloc(Term::Lit(Value::Bytes(vec![2])));
    let pb = mk_prim(&mut a, Prim::BytesConcat, vec![b1, b2]);
    let pairs_bad = mk_prim(&mut a, Prim::ArrayPush, vec![empty_t, pb]);
    let cls_bad_elem = mk_prim(&mut a, Prim::Classes(ClassesMode::PairSeq), vec![pairs_bad]);
    assert!(matches!(
        eval(&a, cls_bad_elem, &mut env, atoms),
        Err(KernelError::TypeMismatch { .. })
    ));

    // 4. analysis_ports.rs: Let-bound lambda INSIDE Fam body + Fold with identity inside Fam.
    let mut a = TermArena::new();
    let va = a.alloc(Term::Var(a_s));
    let vh = a.alloc(Term::Var(h_s));
    let vk = a.alloc(Term::Var(k_s));
    let z0 = lit_i(&mut a, 0);
    let push_a = a.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: va,
    }));
    let h_lam = a.alloc(Term::Lambda {
        params: vec![a_s],
        body: push_a,
    });
    let call_h = a.alloc(Term::App {
        callee: vh,
        args: vec![vk],
    });
    let let_in_fam = a.alloc(Term::Let {
        name: h_s,
        value: h_lam,
        body: call_h,
    });
    let r2 = mk_range(&mut a, 0, Some(2), false);
    let fam_inner_let = a.alloc(Term::Fam {
        domain: r2,
        key_var: k_s,
        body: let_in_fam,
    });
    let lam_a = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: va,
    });
    let fold_id = a.alloc(Term::Fold {
        source: r2,
        op: FoldOp::Func {
            func: lam_a,
            consumes_atoms: false,
        },
        identity: Some(z0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let fam_fold_id = a.alloc(Term::Fam {
        domain: r2,
        key_var: k_s,
        body: fold_id,
    });
    let mut p_an = MemoryPorts::new();
    p_an.add_output(p_out, Commutes::All, None);
    let both_an = a.alloc(Term::Tuple(vec![fam_inner_let, fam_fold_id]));
    assert!(
        eval_with_ports(
            &a,
            both_an,
            &mut env,
            &mut p_an,
            atoms,
            EvalConfig::default()
        )
        .is_ok()
    );

    // 5. fix.rs, fix_tx.rs, fix_bounded.rs, eval_frames.rs, remap_prims.rs, family_fold.rs:
    // DefinednessFix exercising:
    // - Lattice fix with UndefinedDep in step & join (fix.rs:141, 155)
    // - Nested At(self, self[0]) during discovery (fix.rs:186, fix_tx.rs:425)
    // - Fold with fix_pending identity (family_fold.rs:292)
    // - Refine with UndefinedDep (remap_prims.rs:90)
    // - Bounded replay with provenance + pre-populated init entry (fix_bounded.rs:67, 135)
    let mut a = TermArena::new();
    let vk = a.alloc(Term::Var(k_s));
    let vself = a.alloc(Term::Var(self_s));
    let vx = a.alloc(Term::Var(x_s));
    let vb = a.alloc(Term::Var(b_s));
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let z3 = lit_i(&mut a, 3);
    let z4 = lit_i(&mut a, 4);
    let dep0 = mk_prim(&mut a, Prim::At, vec![vself, z0]);
    let eq0 = mk_prim(&mut a, Prim::Eq, vec![vk, z0]);
    let eq1 = mk_prim(&mut a, Prim::Eq, vec![vk, z1]);
    let eq2 = mk_prim(&mut a, Prim::Eq, vec![vk, z2]);
    let eq3 = mk_prim(&mut a, Prim::Eq, vec![vk, z3]);
    let join_plain = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: vb,
    });
    let join_dep = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: dep0,
    });
    let lat_step_dep = a.alloc(Term::Fix {
        self_var: x_s,
        init: z0,
        step: dep0,
        kind: FixKind::Lattice { join: join_plain },
    });
    let lat_join_dep = a.alloc(Term::Fix {
        self_var: x_s,
        init: z0,
        step: vx,
        kind: FixKind::Lattice { join: join_dep },
    });
    let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fold_id_dep = a.alloc(Term::Fold {
        source: empty_f,
        op: FoldOp::Prim(Prim::Add),
        identity: Some(dep0),
        depth: 1,
        policy: FoldPolicy::Default,
    });
    let ref_eq = mk_prim(&mut a, Prim::Eq, vec![vx, dep0]);
    let ref_pred = a.alloc(Term::Lambda {
        params: vec![x_s],
        body: ref_eq,
    });
    let refine_dep = mk_prim(&mut a, Prim::Refine, vec![z0, ref_pred]);
    let self_of_self = mk_prim(&mut a, Prim::At, vec![vself, dep0]);
    let k4_body = a.alloc(Term::Tuple(vec![
        lat_step_dep,
        lat_join_dep,
        fold_id_dep,
        refine_dep,
        self_of_self,
    ]));
    let b3 = a.alloc(Term::If {
        cond: eq3,
        then_br: lat_join_dep,
        else_br: k4_body,
    });
    let b2 = a.alloc(Term::If {
        cond: eq2,
        then_br: lat_step_dep,
        else_br: b3,
    });
    let b1 = a.alloc(Term::If {
        cond: eq1,
        then_br: fold_id_dep,
        else_br: b2,
    });
    let step_all = a.alloc(Term::If {
        cond: eq0,
        then_br: z0,
        else_br: b1,
    });
    let dom5 = mk_range(&mut a, 0, Some(5), false);
    let fix_all = a.alloc(Term::Fix {
        self_var: self_s,
        init: empty_f,
        step: step_all,
        kind: FixKind::Definedness {
            key_var: k_s,
            domain: Some(dom5),
        },
    });
    let q4 = mk_prim(&mut a, Prim::At, vec![fix_all, z4]);
    let mut p_fix = MemoryPorts::new();
    for sched in [FixSchedule::Rounds, FixSchedule::Pull] {
        assert!(
            eval_with_ports(
                &a,
                q4,
                &mut env,
                &mut p_fix,
                atoms,
                EvalConfig {
                    fix_schedule: sched,
                    ..EvalConfig::default()
                },
            )
            .is_ok()
        );
    }

    // Bounded capacity replay with provenance enabled & pre-seeded init (fix_bounded.rs:67, 135).
    let mut a = TermArena::new();
    let vk = a.alloc(Term::Var(k_s));
    let vself = a.alloc(Term::Var(self_s));
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let push_k = a.alloc(Term::Port(PortOp::Push {
        port: p_out,
        key: None,
        value: vk,
    }));
    let dep0 = mk_prim(&mut a, Prim::At, vec![vself, z0]);
    let dep1 = mk_prim(&mut a, Prim::At, vec![vself, z1]);
    let eq2 = mk_prim(&mut a, Prim::Eq, vec![vk, z2]);
    let add_01 = mk_prim(&mut a, Prim::Add, vec![dep0, dep1]);
    let b2 = a.alloc(Term::Let {
        name: a_s,
        value: push_k,
        body: add_01,
    });
    let b_other = a.alloc(Term::Let {
        name: b_s,
        value: push_k,
        body: z1,
    });
    let step_cap = a.alloc(Term::If {
        cond: eq2,
        then_br: b2,
        else_br: b_other,
    });
    let init_seeded = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(iv(0), iv(1))]))));
    let dom3 = mk_range(&mut a, 0, Some(3), false);
    let fix_cap = a.alloc(Term::Fix {
        self_var: self_s,
        init: init_seeded,
        step: step_cap,
        kind: FixKind::Definedness {
            key_var: k_s,
            domain: Some(dom3),
        },
    });
    let q_cap = mk_prim(&mut a, Prim::At, vec![fix_cap, z2]);
    let mut cap_p = MemoryPorts::new();
    cap_p.add_output(p_out, Commutes::All, Some(1));
    let mut sess_cap = EvalSession::with_provenance(
        &a,
        BTreeMap::new(),
        &mut cap_p,
        atoms,
        EvalConfig {
            fix_schedule: FixSchedule::Pull,
            ..EvalConfig::default()
        },
        Digest::from_bytes([8; 32]),
    )
    .with_interner(&interner);
    assert_eq!(sess_cap.eval(q_cap), Ok(iv(2)));
    assert_eq!(cap_p.output_entries(p_out).len(), 1);

    // 6. Nested DefinednessFix -> inner DefinednessFix -> Lattice fix reading outer[0]:
    // triggers real EvalOutcome::UndefinedDep in eval_lattice_fix (fix.rs:141-142, 155) & fix_tx.rs!
    let mut a = TermArena::new();
    let outer_s = interner.intern("outer_fix");
    let inner_s = interner.intern("inner_fix");
    let k_out = interner.intern("ko");
    let k_in = interner.intern("ki");
    let v_out = a.alloc(Term::Var(outer_s));
    let v_ko = a.alloc(Term::Var(k_out));
    let v_ki = a.alloc(Term::Var(k_in));
    let vx = a.alloc(Term::Var(x_s));
    let vb = a.alloc(Term::Var(b_s));
    let z0 = lit_i(&mut a, 0);
    let z1 = lit_i(&mut a, 1);
    let z2 = lit_i(&mut a, 2);
    let ef = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let read_outer0 = mk_prim(&mut a, Prim::At, vec![v_out, z0]);
    let join_plain = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: vb,
    });
    let join_outer = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: read_outer0,
    });
    let lat_step_u = a.alloc(Term::Fix {
        self_var: x_s,
        init: z0,
        step: read_outer0,
        kind: FixKind::Lattice { join: join_plain },
    });
    let lat_join_u = a.alloc(Term::Fix {
        self_var: x_s,
        init: z0,
        step: vx,
        kind: FixKind::Lattice { join: join_outer },
    });
    let ki_eq0 = mk_prim(&mut a, Prim::Eq, vec![v_ki, z0]);
    let inner_step = a.alloc(Term::If {
        cond: ki_eq0,
        then_br: lat_step_u,
        else_br: lat_join_u,
    });
    let dom2 = mk_range(&mut a, 0, Some(2), false);
    let inner_fix = a.alloc(Term::Fix {
        self_var: inner_s,
        init: ef,
        step: inner_step,
        kind: FixKind::Definedness {
            key_var: k_in,
            domain: Some(dom2),
        },
    });
    let in_0 = mk_prim(&mut a, Prim::At, vec![inner_fix, z0]);
    let in_1 = mk_prim(&mut a, Prim::At, vec![inner_fix, z1]);
    let ko_eq0 = mk_prim(&mut a, Prim::Eq, vec![v_ko, z0]);
    let ko_eq1 = mk_prim(&mut a, Prim::Eq, vec![v_ko, z1]);
    let br_ko = a.alloc(Term::If {
        cond: ko_eq1,
        then_br: in_0,
        else_br: in_1,
    });
    let outer_step = a.alloc(Term::If {
        cond: ko_eq0,
        then_br: z2,
        else_br: br_ko,
    });
    let dom3 = mk_range(&mut a, 0, Some(3), false);
    let outer_fix = a.alloc(Term::Fix {
        self_var: outer_s,
        init: ef,
        step: outer_step,
        kind: FixKind::Definedness {
            key_var: k_out,
            domain: Some(dom3),
        },
    });
    let q_o1 = mk_prim(&mut a, Prim::At, vec![outer_fix, z1]);
    let q_o2 = mk_prim(&mut a, Prim::At, vec![outer_fix, z2]);
    let q_both = a.alloc(Term::Tuple(vec![q_o1, q_o2]));
    assert_eq!(
        eval(&a, q_both, &mut env, atoms),
        Ok(Value::Tuple(vec![iv(2), iv(2)]))
    );
}
