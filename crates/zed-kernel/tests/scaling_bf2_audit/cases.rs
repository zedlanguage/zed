//! Additional BF-2 kernel audit scaling cases (split from `scaling_bf2_audit.rs`).

use super::*;

pub(super) fn kernel_take_slice_pmap_rank_of_logn() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_take_slice_pmap_rank_of_logn",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let p_sym = interner.intern("p");
            let s_sym = interner.intern("s");
            let i_sym = interner.intern("i");
            let (pmap_val, families) = build_prepopulated_pmap(n, 2, 1, atoms);
            let mut env = BTreeMap::new();
            env.insert(p_sym, pmap_val);

            let mut arena = TermArena::new();
            let pv = arena.alloc(Term::Var(p_sym));
            let lo = n / 4;
            let hi = (3 * n) / 4;
            let lo_t = arena.alloc(Term::Lit(Value::Int(Int::from(lo as i64))));
            let hi_t = arena.alloc(Term::Lit(Value::Int(Int::from(hi as i64))));
            let slice = arena.alloc(Term::Prim {
                prim: Prim::Slice,
                args: vec![pv, lo_t, hi_t],
            });
            let sv = arena.alloc(Term::Var(s_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let two = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
            let idx = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![lo_t, iv],
            });
            let key = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![idx, two],
            });
            let at_v = arena.alloc(Term::Prim {
                prim: Prim::At,
                args: vec![sv, key],
            });
            let probe_dom = alloc_range(&mut arena, 0, 64);
            let probes = arena.alloc(Term::Fam {
                domain: probe_dom,
                key_var: i_sym,
                body: at_v,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let root = arena.alloc(Term::Let {
                name: s_sym,
                value: slice,
                body: fold,
            });
            let expected: i64 = (0..64i64).map(|x| lo as i64 + x).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families,
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_sublinear(&rep, 2.0, BytesExpectation::MustAllocate);
    Ok(())
}

pub(super) fn kernel_has_eager_port_push_shared_dag() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_has_eager_port_push_shared_dag",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let f_sym = interner.intern("f");
            let x_sym = interner.intern("x");
            let mut arena = TermArena::new();
            let mut cur = arena.alloc(Term::Var(x_sym));
            for _ in 0..n {
                cur = arena.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![cur, cur],
                });
            }
            let lam = arena.alloc(Term::Lambda {
                params: vec![x_sym],
                body: cur,
            });
            let fv = arena.alloc(Term::Var(f_sym));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let call = arena.alloc(Term::App {
                callee: fv,
                args: vec![one],
            });
            let root = arena.alloc(Term::Let {
                name: f_sym,
                value: lam,
                body: call,
            });
            (arena, root, MemoryPorts::new())
        },
        |(arena, root, ports)| {
            let res = has_eager_port_push(arena, *root, ports);
            assert!(!res);
            black_box(res)
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}

pub(super) fn kernel_lazy_fam_count_and_last_o1() -> Result<(), BenchError> {
    let rep_count = check_scaling(
        "kernel_lazy_fam_count_o1",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k = interner.intern("k");
            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mul = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![mul, one],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k,
                body,
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::Count,
                args: vec![fam],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(n as i64)),
            }
        },
        run_eval_shared,
    )?;
    assert_sublinear(&rep_count, 1.5, BytesExpectation::MustAllocate);

    let rep_last = check_scaling(
        "kernel_lazy_fam_last_o1",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k = interner.intern("k");
            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mul = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let body = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![mul, one],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k,
                body,
            });
            let root = arena.alloc(Term::Prim {
                prim: Prim::Last,
                args: vec![fam],
            });
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(3 * ((n as i64) - 1) + 1)),
            }
        },
        run_eval_shared,
    )?;
    assert_sublinear(&rep_last, 1.5, BytesExpectation::MustAllocate);
    Ok(())
}

pub(super) fn kernel_lazy_pmap_fam_map_get_sublinear() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "kernel_lazy_pmap_fam_map_get_sublinear",
        1_000,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let p_sym = interner.intern("p");
            let f_sym = interner.intern("f");
            let k_sym = interner.intern("k");
            let i_sym = interner.intern("i");
            let (pmap_val, families) = build_prepopulated_pmap(n, 1, 2, atoms);
            let mut env = BTreeMap::new();
            env.insert(p_sym, pmap_val);

            let mut arena = TermArena::new();
            let dom = alloc_range(&mut arena, 0, n as i64);
            let kv = arena.alloc(Term::Var(k_sym));
            let three = arena.alloc(Term::Lit(Value::Int(Int::from(3))));
            let f_body = arena.alloc(Term::Prim {
                prim: Prim::Mul,
                args: vec![kv, three],
            });
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k_sym,
                body: f_body,
            });
            let pv = arena.alloc(Term::Var(p_sym));
            let fv = arena.alloc(Term::Var(f_sym));
            let iv = arena.alloc(Term::Var(i_sym));
            let off = arena.alloc(Term::Lit(Value::Int(Int::from((n / 2) as i64))));
            let key = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![off, iv],
            });
            let pg = arena.alloc(Term::Prim {
                prim: Prim::MapGet,
                args: vec![pv, key],
            });
            let fg = arena.alloc(Term::Prim {
                prim: Prim::MapGet,
                args: vec![fv, key],
            });
            let sum_pair = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![pg, fg],
            });
            let probe_dom = alloc_range(&mut arena, 0, 64);
            let probes = arena.alloc(Term::Fam {
                domain: probe_dom,
                key_var: i_sym,
                body: sum_pair,
            });
            let fold = alloc_sum_fold(&mut arena, probes);
            let root = arena.alloc(Term::Let {
                name: f_sym,
                value: fam,
                body: fold,
            });
            let base = (n / 2) as i64;
            let expected: i64 = (0..64i64).map(|x| 5 * (base + x)).sum();
            EvalFixture {
                arena,
                root,
                atoms,
                env,
                families,
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_fresh,
    )?;
    assert_sublinear(&rep, 2.0, BytesExpectation::MustAllocate);
    Ok(())
}

pub(super) fn kernel_lambda_intrinsic_fv_cache_linear() -> Result<(), BenchError> {
    let rep = check_scaling(
        "kernel_lambda_intrinsic_fv_cache_linear",
        256,
        3,
        |n| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k_sym = interner.intern("k");
            let x_sym = interner.intern("x");
            let mut arena = TermArena::new();

            let xv = arena.alloc(Term::Var(x_sym));
            let kv = arena.alloc(Term::Var(k_sym));
            let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
            let mut dead = xv;
            for _ in 0..n {
                dead = arena.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![dead, one],
                });
            }
            let fls = arena.alloc(Term::Lit(Value::Bool(false)));
            let live = arena.alloc(Term::Prim {
                prim: Prim::Add,
                args: vec![xv, kv],
            });
            let body = arena.alloc(Term::If {
                cond: fls,
                then_br: dead,
                else_br: live,
            });
            let lam = arena.alloc(Term::Lambda {
                params: vec![x_sym],
                body,
            });
            let call = arena.alloc(Term::App {
                callee: lam,
                args: vec![one],
            });
            let dom = alloc_range(&mut arena, 0, n as i64);
            let fam = arena.alloc(Term::Fam {
                domain: dom,
                key_var: k_sym,
                body: call,
            });
            let root = alloc_sum_fold(&mut arena, fam);
            let expected = (n as i64) * ((n as i64) + 1) / 2;
            EvalFixture {
                arena,
                root,
                atoms,
                env: BTreeMap::new(),
                families: FamilyArena::new(),
                expected: Value::Int(Int::from(expected)),
            }
        },
        run_eval_shared,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate);
    Ok(())
}
