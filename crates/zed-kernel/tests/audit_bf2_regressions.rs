//! Regression tests for Off-DAG `BF-2` (`zed-kernel`) semantic fixes:
//! - `S2-32`: non-associative `Sub`/`Div`/`Mod`/`FDiv` rejected in `Term::Fold`
//! - `S2-33`: lazy-returning lattice `fix` convergence and symmetric `insert_keypath`
//! - `S2-35`: unknown field rejection in `apply_record_with` and exact `Rat ^ Int`
//! - `A2-03`: sparse `Take`/`Slice` bounds cache, `PMap::rank_of`, and demand honesty

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, Commutes, EvalConfig, FixKind, FoldOp, FoldPolicy, GuardPos, KernelError,
    MemoryPorts, Prim, Term, TermArena, Value, eval, eval_prim_scalar, eval_with_interner,
    eval_with_ports, family::insert_keypath, fold_values_prim,
};
use zed_num::{CanonF64, Int, Rat};

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn s2_32_term_fold_rejects_all_four_non_associative_prims() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut a = TermArena::new();
    let z1 = a.alloc(Term::Lit(iv(1)));
    let z4 = a.alloc(Term::Lit(iv(4)));
    let r14 = a.alloc(Term::Range {
        start: z1,
        end: Some(z4),
        inclusive: false,
    });
    let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let fvals = vec![
        Value::F64(CanonF64::new(10.0)),
        Value::F64(CanonF64::new(2.0)),
    ];

    for bad in [Prim::Sub, Prim::Div, Prim::Mod, Prim::FDiv] {
        for src in [r14, empty_f] {
            let fold_t = a.alloc(Term::Fold {
                source: src,
                op: FoldOp::Prim(bad),
                identity: None,
                depth: 1,
                policy: FoldPolicy::Default,
            });
            assert_eq!(
                eval(&a, fold_t, &mut BTreeMap::new(), atoms),
                Err(KernelError::TypeMismatch { prim: bad })
            );
        }
        assert_eq!(
            fold_values_prim(
                bad,
                vec![Value::atom(atoms.div_by_zero), iv(1)],
                None,
                FoldPolicy::Default,
                atoms
            ),
            Err(KernelError::TypeMismatch { prim: bad })
        );
        assert_eq!(
            fold_values_prim(bad, fvals.clone(), None, FoldPolicy::Default, atoms),
            Err(KernelError::TypeMismatch { prim: bad })
        );
    }
}

#[test]
fn s2_33_lazy_lattice_fix_converges_and_insert_keypath_is_symmetric() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x_s = interner.intern("x");
    let k_s = interner.intern("k");
    let a_s = interner.intern("a");
    let b_s = interner.intern("b");

    // 1. Lazy-returning lattice `fix` converges cleanly (previously looped until OutOfFuel).
    let mut a = TermArena::new();
    let z0 = a.alloc(Term::Lit(iv(0)));
    let z1 = a.alloc(Term::Lit(iv(1)));
    let z2 = a.alloc(Term::Lit(iv(2)));
    let z3 = a.alloc(Term::Lit(iv(3)));
    let r02 = a.alloc(Term::Range {
        start: z0,
        end: Some(z2),
        inclusive: false,
    });
    let vx = a.alloc(Term::Var(x_s));
    let vk = a.alloc(Term::Var(k_s));
    let va = a.alloc(Term::Var(a_s));
    let vb = a.alloc(Term::Var(b_s));

    let init = a.alloc(Term::Fam {
        domain: r02,
        key_var: k_s,
        body: z0,
    });
    let cur_k = a.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![vx, vk],
    });
    let lt3 = a.alloc(Term::Prim {
        prim: Prim::Lt,
        args: vec![cur_k, z3],
    });
    let inc = a.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![cur_k, z1],
    });
    let step_elem = a.alloc(Term::If {
        cond: lt3,
        then_br: inc,
        else_br: z3,
    });
    let step = a.alloc(Term::Fam {
        domain: r02,
        key_var: k_s,
        body: step_elem,
    });
    let a_k = a.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![va, vk],
    });
    let b_k = a.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![vb, vk],
    });
    let max_ab = a.alloc(Term::Prim {
        prim: Prim::Max,
        args: vec![a_k, b_k],
    });
    let join_body = a.alloc(Term::Fam {
        domain: r02,
        key_var: k_s,
        body: max_ab,
    });
    let join_lam = a.alloc(Term::Lambda {
        params: vec![a_s, b_s],
        body: join_body,
    });
    let fix_t = a.alloc(Term::Fix {
        self_var: x_s,
        init,
        step,
        kind: FixKind::Lattice { join: join_lam },
    });
    let mut ports = MemoryPorts::new();
    let res = eval_with_ports(
        &a,
        fix_t,
        &mut BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig {
            fuel: Some(10_000),
            ..EvalConfig::default()
        },
    );
    assert_eq!(
        res,
        Ok(Value::Family(BTreeMap::from([
            (iv(0), iv(3)),
            (iv(1), iv(3))
        ])))
    );

    // 2. Order-symmetric `insert_keypath` empty level and family merging.
    let mut m_ab = BTreeMap::new();
    assert_eq!(
        insert_keypath(&mut m_ab, &[iv(0)], Value::Family(BTreeMap::new())),
        Ok(())
    );
    assert_eq!(insert_keypath(&mut m_ab, &[iv(0), iv(1)], iv(42)), Ok(()));

    let mut m_ba = BTreeMap::new();
    assert_eq!(insert_keypath(&mut m_ba, &[iv(0), iv(1)], iv(42)), Ok(()));
    assert_eq!(
        insert_keypath(&mut m_ba, &[iv(0)], Value::Family(BTreeMap::new())),
        Ok(())
    );
    assert_eq!(m_ab, m_ba);
    assert_eq!(
        m_ab,
        BTreeMap::from([(iv(0), Value::Family(BTreeMap::from([(iv(1), iv(42))])))])
    );

    let sub_y = Value::Family(BTreeMap::from([(iv(2), iv(9))]));
    let mut p1 = BTreeMap::new();
    assert_eq!(insert_keypath(&mut p1, &[iv(0)], sub_y.clone()), Ok(()));
    assert_eq!(insert_keypath(&mut p1, &[iv(0), iv(1)], iv(42)), Ok(()));
    let mut p2 = BTreeMap::new();
    assert_eq!(insert_keypath(&mut p2, &[iv(0), iv(1)], iv(42)), Ok(()));
    assert_eq!(insert_keypath(&mut p2, &[iv(0)], sub_y), Ok(()));
    assert_eq!(p1, p2);

    // Duplicate empty levels and conflicting scalar/subtree keys collide in BOTH orders.
    let mut dup_empty = BTreeMap::new();
    assert_eq!(
        insert_keypath(&mut dup_empty, &[iv(0)], Value::Family(BTreeMap::new())),
        Ok(())
    );
    assert!(matches!(
        insert_keypath(&mut dup_empty, &[iv(0)], Value::Family(BTreeMap::new())),
        Err(KernelError::KeyCollision { .. })
    ));

    let mut c1 = BTreeMap::new();
    assert_eq!(insert_keypath(&mut c1, &[iv(0)], iv(42)), Ok(()));
    assert!(matches!(
        insert_keypath(&mut c1, &[iv(0), iv(1)], iv(99)),
        Err(KernelError::KeyCollision { .. })
    ));
    let mut c2 = BTreeMap::new();
    assert_eq!(insert_keypath(&mut c2, &[iv(0), iv(1)], iv(99)), Ok(()));
    assert!(matches!(
        insert_keypath(&mut c2, &[iv(0)], iv(42)),
        Err(KernelError::KeyCollision { .. })
    ));

    let mut c3 = BTreeMap::new();
    assert_eq!(insert_keypath(&mut c3, &[iv(0), iv(1)], iv(99)), Ok(()));
    assert!(matches!(
        insert_keypath(
            &mut c3,
            &[iv(0)],
            Value::Family(BTreeMap::from([(iv(1), iv(7))]))
        ),
        Err(KernelError::KeyCollision { .. })
    ));
}

#[test]
fn s2_35_record_with_rejects_unknown_field_and_rat_pow_int_is_exact() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let x = interner.intern("x");
    let y = interner.intern("y");
    let z = interner.intern("z");
    let e_a = interner.intern("e_a");

    // 1. Unknown field rejected in apply_record_with; valid updates preserve extra fields.
    let mut a = TermArena::new();
    let i1 = a.alloc(Term::Lit(iv(1)));
    let i2 = a.alloc(Term::Lit(iv(2)));
    let i9 = a.alloc(Term::Lit(iv(9)));
    let rec = a.alloc(Term::Record(vec![(x, i1), (y, i2)]));
    let rw_unknown = a.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(z, i9)],
    });
    assert_eq!(
        eval(&a, rw_unknown, &mut BTreeMap::new(), atoms),
        Err(KernelError::MissingField(z))
    );
    let rw_mixed = a.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(x, i9), (z, i9)],
    });
    assert_eq!(
        eval(&a, rw_mixed, &mut BTreeMap::new(), atoms),
        Err(KernelError::MissingField(z))
    );
    let rw_ok = a.alloc(Term::RecordWith {
        target: rec,
        updates: vec![(x, i9)],
    });
    assert_eq!(
        eval(&a, rw_ok, &mut BTreeMap::new(), atoms),
        Ok(Value::Record(BTreeMap::from([(x, iv(9)), (y, iv(2))])))
    );

    // 2. Exact `Rat ^ Int` (positive, zero, negative, 0^(-k) -> #divByZero, overflow, atom prop).
    let two_thirds = Value::Rat(Rat::new(Int::from(2), Int::from(3)).unwrap());
    let neg_two_thirds = Value::Rat(Rat::new(Int::from(-2), Int::from(3)).unwrap());
    let zero_r = Value::Rat(Rat::zero());
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[two_thirds.clone(), iv(3)], atoms),
        Ok(Value::Rat(Rat::new(Int::from(8), Int::from(27)).unwrap()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[two_thirds.clone(), iv(0)], atoms),
        Ok(Value::Rat(Rat::one()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[zero_r.clone(), iv(0)], atoms),
        Ok(Value::Rat(Rat::one()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[two_thirds.clone(), iv(-2)], atoms),
        Ok(Value::Rat(Rat::new(Int::from(9), Int::from(4)).unwrap()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[neg_two_thirds, iv(-3)], atoms),
        Ok(Value::Rat(Rat::new(Int::from(-27), Int::from(8)).unwrap()))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[zero_r, iv(-1)], atoms),
        Ok(Value::atom(atoms.div_by_zero))
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[two_thirds.clone(), iv(100_000_000)], atoms),
        Err(KernelError::ExponentOverflow)
    );
    assert_eq!(
        eval_prim_scalar(Prim::Pow, &[two_thirds.clone(), Value::atom(e_a)], atoms),
        Ok(Value::atom(e_a))
    );
    assert_eq!(
        eval_prim_scalar(
            Prim::Pow,
            &[two_thirds, Value::F64(CanonF64::new(0.5))],
            atoms
        ),
        Err(KernelError::TypeMismatch { prim: Prim::Pow })
    );
}

#[test]
fn a2_03_sparse_take_slice_cache_pmap_rank_of_and_demand_honesty() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let s_s = interner.intern("s");
    let t_s = interner.intern("t");
    let f_s = interner.intern("f");
    let k_s = interner.intern("k");

    // 1. Sparse Concrete Slice progressive cache: hit/miss below, inside, at boundary, above, empty.
    let sparse_map = Value::Family((0..20).map(|i| (iv(i * 2), iv(i * 10))).collect());
    let mut a = TermArena::new();
    let src = a.alloc(Term::Lit(sparse_map));
    let z3 = a.alloc(Term::Lit(iv(3)));
    let z12 = a.alloc(Term::Lit(iv(12)));
    let z50 = a.alloc(Term::Lit(iv(50)));
    let z60 = a.alloc(Term::Lit(iv(60)));
    let sl = a.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![src, z3, z12],
    });
    let sl_empty = a.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![src, z50, z60],
    });
    let sl_sym = interner.intern("sl");
    let emp_sym = interner.intern("emp");
    let v_sl = a.alloc(Term::Var(sl_sym));
    let v_emp = a.alloc(Term::Var(emp_sym));
    let queries: Vec<_> = [10, 8, 6, 4, 9, 16, 22, 24, 14]
        .into_iter()
        .map(|k| {
            let kl = a.alloc(Term::Lit(iv(k)));
            a.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![v_sl, kl],
            })
        })
        .collect();
    let k0 = a.alloc(Term::Lit(iv(0)));
    let emp_q1 = a.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![k0, v_emp],
    });
    let emp_q2 = a.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![k0, v_emp],
    });
    let mut tup_items = queries;
    tup_items.push(emp_q1);
    tup_items.push(emp_q2);
    let tup = a.alloc(Term::Tuple(tup_items));
    let l2 = a.alloc(Term::Let {
        name: emp_sym,
        value: sl_empty,
        body: tup,
    });
    let root = a.alloc(Term::Let {
        name: sl_sym,
        value: sl,
        body: l2,
    });
    let nf = Value::atom(atoms.not_found);
    // Kept ranks 3..12 -> keys {6, 8, 10, 12, 14, 16, 18, 20, 22}, values 30..=110.
    assert_eq!(
        eval(&a, root, &mut BTreeMap::new(), atoms),
        Ok(Value::Tuple(vec![
            iv(50),
            iv(40),
            iv(30),
            nf.clone(),
            nf.clone(),
            iv(80),
            iv(110),
            nf,
            iv(70),
            Value::Bool(false),
            Value::Bool(false),
        ]))
    );

    // 2. PMap fast-path `rank_of` for Slice on persistent map + active-fix uncached fallback.
    let mut a2 = TermArena::new();
    let mut pm = a2.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    for i in [10, 2, 14, 6, 18, 4, 12, 8, 16] {
        let kl = a2.alloc(Term::Lit(iv(i)));
        let vl = a2.alloc(Term::Lit(iv(i * 10)));
        pm = a2.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![pm, kl, vl],
        });
    }
    let z2 = a2.alloc(Term::Lit(iv(2)));
    let z6 = a2.alloc(Term::Lit(iv(6)));
    let pm_sl = a2.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![pm, z2, z6],
    });
    // Sorted keys: [2, 4, 6, 8, 10, 12, 14, 16, 18]; ranks 2..6 => {6, 8, 10, 12}.
    let pm_sym = interner.intern("pm");
    let v_pm = a2.alloc(Term::Var(pm_sym));
    let pm_qs: Vec<_> = [2, 6, 12, 14, 7]
        .into_iter()
        .map(|k| {
            let kl = a2.alloc(Term::Lit(iv(k)));
            a2.alloc(Term::Prim {
                prim: Prim::ContainsKey,
                args: vec![kl, v_pm],
            })
        })
        .collect();
    let pm_tup = a2.alloc(Term::Tuple(pm_qs));
    let pm_root = a2.alloc(Term::Let {
        name: pm_sym,
        value: pm_sl,
        body: pm_tup,
    });
    assert_eq!(
        eval(&a2, pm_root, &mut BTreeMap::new(), atoms),
        Ok(Value::Tuple(vec![
            Value::Bool(false),
            Value::Bool(true),
            Value::Bool(true),
            Value::Bool(false),
            Value::Bool(false),
        ]))
    );

    // 3. Demand honesty: Take(Gen, 1_000_000)[0] must NOT force step 1 (which would blow fuel)!
    let mut a3 = TermArena::new();
    let z0 = a3.alloc(Term::Lit(iv(0)));
    let z1 = a3.alloc(Term::Lit(iv(1)));
    let z1m = a3.alloc(Term::Lit(iv(1_000_000)));
    let vs = a3.alloc(Term::Var(s_s));
    let btrue = a3.alloc(Term::Lit(Value::Bool(true)));
    let inc = a3.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![vs, z1],
    });
    let gen_t = a3.alloc(Term::Gen {
        state_var: s_s,
        step_var: Some(t_s),
        init: z0,
        step: inc,
        guard: btrue,
        guard_pos: GuardPos::Before,
    });
    let tk_1m = a3.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![gen_t, z1m],
    });
    let at_0 = a3.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![tk_1m, z0],
    });
    let mut ports = MemoryPorts::new();
    assert_eq!(
        eval_with_ports(
            &a3,
            at_0,
            &mut BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig {
                fuel: Some(500),
                ..EvalConfig::default()
            }
        ),
        Ok(iv(1))
    );

    // 4. Active-fix uncached fallback for sparse Slice inside DefinednessFix.
    let mut a4 = TermArena::new();
    let sparse4 = a4.alloc(Term::Lit(Value::Family(BTreeMap::from([
        (iv(10), iv(1)),
        (iv(20), iv(2)),
        (iv(30), iv(3)),
    ]))));
    let z0 = a4.alloc(Term::Lit(iv(0)));
    let z1 = a4.alloc(Term::Lit(iv(1)));
    let z2 = a4.alloc(Term::Lit(iv(2)));
    let z20 = a4.alloc(Term::Lit(iv(20)));
    let z30 = a4.alloc(Term::Lit(iv(30)));
    let sl_in_fix = a4.alloc(Term::Prim {
        prim: Prim::Slice,
        args: vec![sparse4, z1, z2],
    });
    let ck20 = a4.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![z20, sl_in_fix],
    });
    let ck30 = a4.alloc(Term::Prim {
        prim: Prim::ContainsKey,
        args: vec![z30, sl_in_fix],
    });
    let res_pair = a4.alloc(Term::Tuple(vec![ck20, ck30]));
    let empty_f = a4.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let r01 = a4.alloc(Term::Range {
        start: z0,
        end: Some(z1),
        inclusive: false,
    });
    let fix_t = a4.alloc(Term::Fix {
        self_var: f_s,
        init: empty_f,
        step: res_pair,
        kind: FixKind::Definedness {
            key_var: k_s,
            domain: Some(r01),
        },
    });
    let q_fix = a4.alloc(Term::Prim {
        prim: Prim::At,
        args: vec![fix_t, z0],
    });
    assert_eq!(
        eval(&a4, q_fix, &mut BTreeMap::new(), atoms),
        Ok(Value::Tuple(vec![Value::Bool(true), Value::Bool(false)]))
    );
    let _ = Commutes::All;
}

#[test]
fn bf2_range_find_union_error_paths() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut env = BTreeMap::new();
    let mut ae = TermArena::new();
    let e0 = ae.alloc(Term::Lit(iv(0)));
    let e3 = ae.alloc(Term::Lit(iv(3)));
    let e42 = ae.alloc(Term::Lit(iv(42)));
    let e_bad = ae.alloc(Term::Lit(Value::Str("bad".to_owned())));
    let bad_end = ae.alloc(Term::Range {
        start: e0,
        end: Some(e_bad),
        inclusive: false,
    });
    assert!(matches!(
        eval(&ae, bad_end, &mut env, atoms),
        Err(KernelError::TypeMismatch { .. })
    ));
    let er3 = ae.alloc(Term::Range {
        start: e0,
        end: Some(e3),
        inclusive: false,
    });
    let find_nc = ae.alloc(Term::Prim {
        prim: Prim::Find,
        args: vec![er3, e42],
    });
    assert_eq!(
        eval(&ae, find_nc, &mut env, atoms),
        Err(KernelError::NotCallable)
    );
    let e_open = ae.alloc(Term::Range {
        start: e0,
        end: None,
        inclusive: false,
    });
    let e_empty = ae.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let u_inf = ae.alloc(Term::Prim {
        prim: Prim::Union,
        args: vec![e_open, e_empty],
    });
    assert!(matches!(
        eval(&ae, u_inf, &mut env, atoms),
        Err(KernelError::UnboundedFamily("materialize"))
    ));
}

#[test]
fn bf2_frames_and_pmap_slice_coverage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a_s = interner.intern("a");
    let x_s = interner.intern("x");
    let err_s = interner.intern("my_err");

    // RecordWith non-record + apply_value_call atom/non-callable/arity paths.
    {
        let mut a = TermArena::new();
        let z1 = a.alloc(Term::Lit(iv(1)));
        let z2 = a.alloc(Term::Lit(iv(2)));
        let z5 = a.alloc(Term::Lit(iv(5)));
        let rw_nonrec = a.alloc(Term::RecordWith {
            target: z5,
            updates: vec![(x_s, z1)],
        });
        assert_eq!(
            eval(&a, rw_nonrec, &mut BTreeMap::new(), atoms),
            Err(KernelError::MissingField(x_s))
        );
        let seq12 = a.alloc(Term::Prim {
            prim: Prim::SeqMake,
            args: vec![z1, z2],
        });
        let flag0 = a.alloc(Term::Lit(iv(0)));
        let err_atom = a.alloc(Term::Lit(Value::atom(err_s)));
        let scan_atom = a.alloc(Term::Prim {
            prim: Prim::PrefixScan,
            args: vec![seq12, flag0, err_atom],
        });
        assert_eq!(
            eval(&a, scan_atom, &mut BTreeMap::new(), atoms),
            Ok(Value::atom(err_s))
        );
        let scan_nc = a.alloc(Term::Prim {
            prim: Prim::PrefixScan,
            args: vec![seq12, flag0, z5],
        });
        assert_eq!(
            eval(&a, scan_nc, &mut BTreeMap::new(), atoms),
            Err(KernelError::NotCallable)
        );
        let va = a.alloc(Term::Var(a_s));
        let lam1 = a.alloc(Term::Lambda {
            params: vec![a_s],
            body: va,
        });
        let scan_arity = a.alloc(Term::Prim {
            prim: Prim::PrefixScan,
            args: vec![seq12, flag0, lam1],
        });
        assert_eq!(
            eval(&a, scan_arity, &mut BTreeMap::new(), atoms),
            Err(KernelError::ArityMismatch {
                expected: 1,
                got: 2
            })
        );
    }

    // Real LazyFamilyNode::PMap (MapSet) Slice with interner + empty & cached sparse Slice lookups.
    {
        let mut a = TermArena::new();
        let z0 = a.alloc(Term::Lit(iv(0)));
        let z1 = a.alloc(Term::Lit(iv(1)));
        let z2 = a.alloc(Term::Lit(iv(2)));
        let z3 = a.alloc(Term::Lit(iv(3)));
        let z4 = a.alloc(Term::Lit(iv(4)));
        let z10 = a.alloc(Term::Lit(iv(10)));
        let m_empty = a.alloc(Term::Prim {
            prim: Prim::MapMake,
            args: vec![],
        });
        let pm1 = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![m_empty, z0, z1],
        });
        let pm2 = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![pm1, z2, z3],
        });
        let pm3 = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![pm2, z4, z10],
        });
        let sl_pm_int = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![pm3, z1, z3],
        });
        let ck_pm_int = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z2, sl_pm_int],
        });
        assert_eq!(
            eval_with_interner(&a, ck_pm_int, &mut BTreeMap::new(), atoms, &interner),
            Ok(Value::Bool(true))
        );
        let t01 = a.alloc(Term::Lit(Value::Tuple(vec![iv(0), iv(1)])));
        let t12 = a.alloc(Term::Lit(Value::Tuple(vec![iv(1), iv(2)])));
        let pmt1 = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![m_empty, t01, z1],
        });
        let pmt2 = a.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![pmt1, t12, z2],
        });
        let sl_pm_tup = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![pmt2, z0, z1],
        });
        let ck_pm_tup = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![t01, sl_pm_tup],
        });
        assert_eq!(
            eval_with_interner(&a, ck_pm_tup, &mut BTreeMap::new(), atoms, &interner),
            Ok(Value::Bool(true))
        );
        let sparse = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
            (iv(0), iv(10)),
            (iv(2), iv(20)),
            (iv(4), iv(30)),
            (iv(6), iv(40)),
        ]))));
        let sl_mid = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![sparse, z1, z3],
        });
        let sl_empty = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![sparse, z0, z0],
        });
        let ck_empty = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z0, sl_empty],
        });
        let sl_s = interner.intern("sl_cached");
        let sl_v = a.alloc(Term::Var(sl_s));
        let ck_first = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z2, sl_v],
        });
        let ck_second = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z2, sl_v],
        });
        let pair_cached = a.alloc(Term::Tuple(vec![ck_empty, ck_first, ck_second]));
        let let_cached = a.alloc(Term::Let {
            name: sl_s,
            value: sl_mid,
            body: pair_cached,
        });
        assert_eq!(
            eval(&a, let_cached, &mut BTreeMap::new(), atoms),
            Ok(Value::Tuple(vec![
                Value::Bool(false),
                Value::Bool(true),
                Value::Bool(true),
            ]))
        );
    }
}
