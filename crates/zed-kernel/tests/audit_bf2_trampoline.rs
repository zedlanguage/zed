//! Small-stack (128 KiB) deep trampoline and iterative traversal regressions
//! for Off-DAG `BF-2` (`S2-11`):
//! - 50,000-deep re-entrant higher-order calls via `Refine`, `Fold`, `Group`, `Find`
//! - 50,000-deep `materialize_finite_lazy_deep` and `fold_nested_map` (`Prim` & `Func`)
//! - 2,500-deep `discard_top_down_subtree` (>10x native stack overflow depth on 128 KiB)

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, DiscardMode, EvalConfig, EvalSession, FamilyArena, FixKind, FixSchedule, FoldOp,
    FoldPolicy, KernelError, LazyFamilyNode, MemoryPorts, Prim, ReindexWitness, Term, TermArena,
    Value, eval, eval_with_ports,
};
use zed_num::Int;

fn iv(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[test]
fn s2_11_small_stack_128kib_deep_trampoline_reentry() {
    let handle = std::thread::Builder::new()
        .name("bf2-trampoline-deep".to_owned())
        .stack_size(128 * 1024)
        .spawn(|| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let f_s = interner.intern("f");
            let n_s = interner.intern("n");
            let x_s = interner.intern("x");
            let a_s = interner.intern("a");
            let b_s = interner.intern("b");

            // 1. 50,000-deep recursive closure re-entering through Prim::Refine.
            {
                let mut a = TermArena::new();
                let vf = a.alloc(Term::Var(f_s));
                let vn = a.alloc(Term::Var(n_s));
                let vx = a.alloc(Term::Var(x_s));
                let z0 = a.alloc(Term::Lit(iv(0)));
                let z1 = a.alloc(Term::Lit(iv(1)));
                let btrue = a.alloc(Term::Lit(Value::Bool(true)));
                let is_zero = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![vn, z0],
                });
                let n_sub1 = a.alloc(Term::Prim {
                    prim: Prim::Sub,
                    args: vec![vn, z1],
                });
                let rec_call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, vx],
                });
                let pred_lam = a.alloc(Term::Lambda {
                    params: vec![x_s],
                    body: rec_call,
                });
                let refined = a.alloc(Term::Prim {
                    prim: Prim::Refine,
                    args: vec![n_sub1, pred_lam],
                });
                let check_eq = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![refined, n_sub1],
                });
                let body = a.alloc(Term::If {
                    cond: is_zero,
                    then_br: btrue,
                    else_br: check_eq,
                });
                let lam = a.alloc(Term::Lambda {
                    params: vec![f_s, n_s],
                    body,
                });
                let depth = a.alloc(Term::Lit(iv(50_000)));
                let call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, depth],
                });
                let root = a.alloc(Term::Let {
                    name: f_s,
                    value: lam,
                    body: call,
                });
                assert_eq!(
                    eval(&a, root, &mut BTreeMap::new(), atoms),
                    Ok(Value::Bool(true))
                );
            }

            // 2. 50,000-deep recursive closure re-entering through Term::Fold (FoldOp::Func).
            {
                let mut a = TermArena::new();
                let vf = a.alloc(Term::Var(f_s));
                let vn = a.alloc(Term::Var(n_s));
                let vb = a.alloc(Term::Var(b_s));
                let z0 = a.alloc(Term::Lit(iv(0)));
                let z1 = a.alloc(Term::Lit(iv(1)));
                let is_zero = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![vn, z0],
                });
                let n_sub1 = a.alloc(Term::Prim {
                    prim: Prim::Sub,
                    args: vec![vn, z1],
                });
                let pair_map = a.alloc(Term::Prim {
                    prim: Prim::MapMake,
                    args: vec![z0, z0, z1, n_sub1],
                });
                let rec_call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, vb],
                });
                let plus1 = a.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![rec_call, z1],
                });
                let fold_fn = a.alloc(Term::Lambda {
                    params: vec![a_s, b_s],
                    body: plus1,
                });
                let folded = a.alloc(Term::Fold {
                    source: pair_map,
                    op: FoldOp::Func {
                        func: fold_fn,
                        consumes_atoms: false,
                    },
                    identity: None,
                    depth: 1,
                    policy: FoldPolicy::Default,
                });
                let body = a.alloc(Term::If {
                    cond: is_zero,
                    then_br: z0,
                    else_br: folded,
                });
                let lam = a.alloc(Term::Lambda {
                    params: vec![f_s, n_s],
                    body,
                });
                let depth = a.alloc(Term::Lit(iv(50_000)));
                let call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, depth],
                });
                let root = a.alloc(Term::Let {
                    name: f_s,
                    value: lam,
                    body: call,
                });
                assert_eq!(eval(&a, root, &mut BTreeMap::new(), atoms), Ok(iv(50_000)));
            }

            // 3. 50,000-deep recursive closure re-entering through Prim::Group.
            {
                let mut a = TermArena::new();
                let vf = a.alloc(Term::Var(f_s));
                let vn = a.alloc(Term::Var(n_s));
                let vx = a.alloc(Term::Var(x_s));
                let z0 = a.alloc(Term::Lit(iv(0)));
                let z1 = a.alloc(Term::Lit(iv(1)));
                let is_zero = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![vn, z0],
                });
                let n_sub1 = a.alloc(Term::Prim {
                    prim: Prim::Sub,
                    args: vec![vn, z1],
                });
                let one_map = a.alloc(Term::Prim {
                    prim: Prim::MapMake,
                    args: vec![z0, n_sub1],
                });
                let rec_call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, vx],
                });
                let key_fn = a.alloc(Term::Lambda {
                    params: vec![x_s],
                    body: rec_call,
                });
                let grp = a.alloc(Term::Prim {
                    prim: Prim::Group,
                    args: vec![one_map, key_fn],
                });
                let cnt = a.alloc(Term::Prim {
                    prim: Prim::Count,
                    args: vec![grp],
                });
                let step_val = a.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![cnt, n_sub1],
                });
                let body = a.alloc(Term::If {
                    cond: is_zero,
                    then_br: z0,
                    else_br: step_val,
                });
                let lam = a.alloc(Term::Lambda {
                    params: vec![f_s, n_s],
                    body,
                });
                let depth = a.alloc(Term::Lit(iv(50_000)));
                let call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, depth],
                });
                let root = a.alloc(Term::Let {
                    name: f_s,
                    value: lam,
                    body: call,
                });
                assert_eq!(eval(&a, root, &mut BTreeMap::new(), atoms), Ok(iv(50_000)));
            }

            // 4. 50,000-deep recursive closure re-entering through Prim::Find.
            {
                let mut a = TermArena::new();
                let vf = a.alloc(Term::Var(f_s));
                let vn = a.alloc(Term::Var(n_s));
                let z0 = a.alloc(Term::Lit(iv(0)));
                let z1 = a.alloc(Term::Lit(iv(1)));
                let btrue = a.alloc(Term::Lit(Value::Bool(true)));
                let r01 = a.alloc(Term::Range {
                    start: z0,
                    end: Some(z1),
                    inclusive: false,
                });
                let is_zero = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![vn, z0],
                });
                let n_sub1 = a.alloc(Term::Prim {
                    prim: Prim::Sub,
                    args: vec![vn, z1],
                });
                let rec_call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, n_sub1],
                });
                let pred_lam = a.alloc(Term::Lambda {
                    params: vec![x_s],
                    body: rec_call,
                });
                let found = a.alloc(Term::Prim {
                    prim: Prim::Find,
                    args: vec![r01, pred_lam],
                });
                let is_hit = a.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![found, z0],
                });
                let body = a.alloc(Term::If {
                    cond: is_zero,
                    then_br: btrue,
                    else_br: is_hit,
                });
                let lam = a.alloc(Term::Lambda {
                    params: vec![f_s, n_s],
                    body,
                });
                let depth = a.alloc(Term::Lit(iv(50_000)));
                let call = a.alloc(Term::App {
                    callee: vf,
                    args: vec![vf, depth],
                });
                let root = a.alloc(Term::Let {
                    name: f_s,
                    value: lam,
                    body: call,
                });
                assert_eq!(
                    eval(&a, root, &mut BTreeMap::new(), atoms),
                    Ok(Value::Bool(true))
                );
            }
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn s2_11_small_stack_128kib_deep_materialize_fold_nested_and_discard() {
    let handle = std::thread::Builder::new()
        .name("bf2-iter-deep".to_owned())
        .stack_size(128 * 1024)
        .spawn(|| {
            let mut interner = Interner::new();
            let atoms = BuiltinAtoms::from_interner(&mut interner);
            let k_s = interner.intern("k");
            let v_s = interner.intern("v");
            let a_s = interner.intern("a");
            let b_s = interner.intern("b");

            // 1. materialize_finite_lazy_deep at 50,000 nesting depth (`==` on deep Tuple containing Lazy).
            {
                let mut a2 = TermArena::new();
                let z0 = a2.alloc(Term::Lit(iv(0)));
                let z2 = a2.alloc(Term::Lit(iv(2)));
                let r02 = a2.alloc(Term::Range {
                    start: z0,
                    end: Some(z2),
                    inclusive: false,
                });
                let vk = a2.alloc(Term::Var(k_s));
                let mut t1 = a2.alloc(Term::Fam {
                    domain: r02,
                    key_var: k_s,
                    body: vk,
                });
                let mut t2 = a2.alloc(Term::Fam {
                    domain: r02,
                    key_var: k_s,
                    body: vk,
                });
                for _ in 0..50_000 {
                    t1 = a2.alloc(Term::Tuple(vec![t1]));
                    t2 = a2.alloc(Term::Tuple(vec![t2]));
                }
                let eq_deep = a2.alloc(Term::Prim {
                    prim: Prim::Eq,
                    args: vec![t1, t2],
                });
                assert_eq!(
                    eval(&a2, eq_deep, &mut BTreeMap::new(), atoms),
                    Ok(Value::Bool(true))
                );
            }

            // 2. fold_nested_map at depth 50,000 (Prim) and depth 5,000 (Closure) on 128 KiB stack.
            {
                let mut deep_map =
                    Value::Family(BTreeMap::from([(iv(0), iv(10)), (iv(1), iv(32))]));
                for _ in 1..50_000 {
                    deep_map = Value::Family(BTreeMap::from([(iv(0), deep_map)]));
                }
                let mut a = TermArena::new();
                let m_lit = a.alloc(Term::Lit(deep_map));
                let folded_prim = a.alloc(Term::Fold {
                    source: m_lit,
                    op: FoldOp::Prim(Prim::Add),
                    identity: None,
                    depth: 50_000,
                    policy: FoldPolicy::Default,
                });
                let mut out = eval(&a, folded_prim, &mut BTreeMap::new(), atoms).unwrap();
                for _ in 1..50_000 {
                    assert!(matches!(out, Value::Family(_)));
                    if let Value::Family(ref mut m) = out {
                        out = m.remove(&iv(0)).unwrap();
                    }
                }
                assert_eq!(out, iv(42));

                let mut deep_cl = Value::Family(BTreeMap::from([(iv(0), iv(19)), (iv(1), iv(23))]));
                for _ in 1..5_000 {
                    deep_cl = Value::Family(BTreeMap::from([(iv(0), deep_cl)]));
                }
                let mut a2 = TermArena::new();
                let m2 = a2.alloc(Term::Lit(deep_cl));
                let va = a2.alloc(Term::Var(a_s));
                let vb = a2.alloc(Term::Var(b_s));
                let add_ab = a2.alloc(Term::Prim {
                    prim: Prim::Add,
                    args: vec![va, vb],
                });
                let add_lam = a2.alloc(Term::Lambda {
                    params: vec![a_s, b_s],
                    body: add_ab,
                });
                let folded_cl = a2.alloc(Term::Fold {
                    source: m2,
                    op: FoldOp::Func {
                        func: add_lam,
                        consumes_atoms: false,
                    },
                    identity: None,
                    depth: 5_000,
                    policy: FoldPolicy::CanonicalTree,
                });
                let mut out2 = eval(&a2, folded_cl, &mut BTreeMap::new(), atoms).unwrap();
                for _ in 1..5_000 {
                    assert!(matches!(out2, Value::Family(_)));
                    if let Value::Family(ref mut m) = out2 {
                        out2 = m.remove(&iv(0)).unwrap();
                    }
                }
                assert_eq!(out2, iv(42));
            }

            // 3. discard_top_down_subtree on 128 KiB stack (depth 2,500 > 10x native stack limit).
            {
                let mut nested = iv(7);
                for _ in 0..2_500 {
                    nested = Value::Family(BTreeMap::from([(iv(0), nested)]));
                }
                let mut a = TermArena::new();
                let src = a.alloc(Term::Lit(nested));
                let btrue = a.alloc(Term::Lit(Value::Bool(true)));
                let disc = a.alloc(Term::Discard {
                    source: src,
                    key_var: k_s,
                    val_var: v_s,
                    pred: btrue,
                    mode: DiscardMode::TopDown,
                });
                let mut out = eval(&a, disc, &mut BTreeMap::new(), atoms).unwrap();
                for _ in 0..2_500 {
                    assert!(matches!(out, Value::Family(_)));
                    if let Value::Family(ref mut m) = out {
                        out = m.remove(&iv(0)).unwrap();
                    }
                }
                assert_eq!(out, iv(7));
            }
        })
        .unwrap();
    handle.join().unwrap();
}

#[test]
fn bf2_coverage_topup_trampoline_fold_demand_and_lineage() {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let a_s = interner.intern("a");
    let b_s = interner.intern("b");
    let f_s = interner.intern("f");
    let k_s = interner.intern("k");

    // 1. FoldOp::Func edge cases (depth 0, non-family, Compensated non-f64, 7-elem CanonicalTree,
    //    provenance flat + depth-3 + depth-3 InvalidDepth unwinds, and FixSchedule::Rounds pending).
    {
        let mut a = TermArena::new();
        let va = a.alloc(Term::Var(a_s));
        let vb = a.alloc(Term::Var(b_s));
        let vf = a.alloc(Term::Var(f_s));
        let vk = a.alloc(Term::Var(k_s));
        let z0 = a.alloc(Term::Lit(iv(0)));
        let z1 = a.alloc(Term::Lit(iv(1)));
        let z2 = a.alloc(Term::Lit(iv(2)));
        let z5 = a.alloc(Term::Lit(iv(5)));
        let z7 = a.alloc(Term::Lit(iv(7)));
        let add_ab = a.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![va, vb],
        });
        let add_fn = a.alloc(Term::Lambda {
            params: vec![a_s, b_s],
            body: add_ab,
        });
        let r07 = a.alloc(Term::Range {
            start: z0,
            end: Some(z7),
            inclusive: false,
        });
        let r02 = a.alloc(Term::Range {
            start: z0,
            end: Some(z2),
            inclusive: false,
        });
        let mk_ff = |a: &mut TermArena, source, depth, policy| {
            a.alloc(Term::Fold {
                source,
                op: FoldOp::Func {
                    func: add_fn,
                    consumes_atoms: false,
                },
                identity: None,
                depth,
                policy,
            })
        };
        let f_d0 = mk_ff(&mut a, r02, 0, FoldPolicy::Default);
        assert_eq!(
            eval(&a, f_d0, &mut BTreeMap::new(), atoms),
            Err(KernelError::InvalidDepth {
                expected: 0,
                actual: 0
            })
        );
        let f_nonfam = mk_ff(&mut a, z5, 1, FoldPolicy::Default);
        assert_eq!(
            eval(&a, f_nonfam, &mut BTreeMap::new(), atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
        let f_comp_int = mk_ff(&mut a, r02, 1, FoldPolicy::Compensated);
        assert_eq!(
            eval(&a, f_comp_int, &mut BTreeMap::new(), atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
        let f_tree7 = mk_ff(&mut a, r07, 1, FoldPolicy::CanonicalTree);
        assert_eq!(eval(&a, f_tree7, &mut BTreeMap::new(), atoms), Ok(iv(21)));

        // Provenance flat + nested depth 3 + InvalidDepth unwinds (both depth-1 and depth-2).
        let nested3 = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
            iv(0),
            Value::Family(BTreeMap::from([(
                iv(0),
                Value::Family(BTreeMap::from([(iv(0), iv(4)), (iv(1), iv(5))])),
            )])),
        )]))));
        let bad_d1 = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(iv(0), iv(1))]))));
        let bad_d2 = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
            iv(0),
            Value::Family(BTreeMap::from([(iv(0), iv(1))])),
        )]))));
        let f_n3 = mk_ff(&mut a, nested3, 3, FoldPolicy::Default);
        let f_bad1 = mk_ff(&mut a, bad_d1, 3, FoldPolicy::Default);
        let f_bad2 = mk_ff(&mut a, bad_d2, 3, FoldPolicy::Default);
        let one_f = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(iv(0), iv(42))]))));
        let f_one = mk_ff(&mut a, one_f, 1, FoldPolicy::Default);
        let mut ports = MemoryPorts::new();
        let mut sess = EvalSession::with_provenance(
            &a,
            BTreeMap::new(),
            &mut ports,
            atoms,
            EvalConfig::default(),
            Digest::from_bytes([1; 32]),
        );
        assert_eq!(sess.eval(f_tree7), Ok(iv(21)));
        assert_eq!(sess.eval(f_one), Ok(iv(42)));
        assert_eq!(
            sess.eval(f_n3),
            Ok(Value::Family(BTreeMap::from([(
                iv(0),
                Value::Family(BTreeMap::from([(iv(0), iv(9))]))
            )])))
        );
        assert_eq!(
            sess.eval(f_bad1),
            Err(KernelError::InvalidDepth {
                expected: 3,
                actual: 1
            })
        );
        assert_eq!(
            sess.eval(f_bad2),
            Err(KernelError::InvalidDepth {
                expected: 3,
                actual: 2
            })
        );
        assert!(!sess.take_lineage().unwrap().is_empty());

        // FoldOp::Func inside DefinednessFix under Rounds hitting fix_pending_atom.
        let is_k0 = a.alloc(Term::Prim {
            prim: Prim::Eq,
            args: vec![vk, z0],
        });
        let read_f1 = a.alloc(Term::Prim {
            prim: Prim::At,
            args: vec![vf, z1],
        });
        let pair_f = a.alloc(Term::Prim {
            prim: Prim::MapMake,
            args: vec![z0, read_f1, z1, z1],
        });
        let fold_in_fix = a.alloc(Term::Fold {
            source: pair_f,
            op: FoldOp::Func {
                func: add_fn,
                consumes_atoms: false,
            },
            identity: None,
            depth: 1,
            policy: FoldPolicy::Default,
        });
        let step_fix = a.alloc(Term::If {
            cond: is_k0,
            then_br: fold_in_fix,
            else_br: z5,
        });
        let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
        let fix_rounds = a.alloc(Term::Fix {
            self_var: f_s,
            init: empty_f,
            step: step_fix,
            kind: FixKind::Definedness {
                key_var: k_s,
                domain: Some(r02),
            },
        });
        let mut ports_r = MemoryPorts::new();
        assert_eq!(
            eval_with_ports(
                &a,
                fix_rounds,
                &mut BTreeMap::new(),
                &mut ports_r,
                atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: FixSchedule::Rounds,
                },
            ),
            Ok(Value::Family(BTreeMap::from([
                (iv(0), iv(6)),
                (iv(1), iv(5))
            ])))
        );
        let mut ports_c = MemoryPorts::new();
        assert_eq!(
            eval_with_ports(
                &a,
                fix_rounds,
                &mut BTreeMap::new(),
                &mut ports_c,
                atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: FixSchedule::Chaotic { seed: 7 },
                },
            ),
            Ok(Value::Family(BTreeMap::from([
                (iv(0), iv(6)),
                (iv(1), iv(5))
            ])))
        );
    }

    // 2. family_fold.rs: depth-3 Prim::Add with lazy child + InvalidDepth + lineage Slice producer.
    {
        let mut a = TermArena::new();
        let z0 = a.alloc(Term::Lit(iv(0)));
        let z1 = a.alloc(Term::Lit(iv(1)));
        let z2 = a.alloc(Term::Lit(iv(2)));
        let z3 = a.alloc(Term::Lit(iv(3)));
        let r01 = a.alloc(Term::Range {
            start: z0,
            end: Some(z1),
            inclusive: false,
        });
        let r03 = a.alloc(Term::Range {
            start: z0,
            end: Some(z3),
            inclusive: false,
        });
        let vk = a.alloc(Term::Var(k_s));
        let inner_leaf = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
            (iv(0), iv(10)),
            (iv(1), iv(20)),
        ]))));
        let lazy_mid = a.alloc(Term::Fam {
            domain: r01,
            key_var: k_s,
            body: inner_leaf,
        });
        let outer_lazy = a.alloc(Term::Fam {
            domain: r01,
            key_var: k_s,
            body: lazy_mid,
        });
        let f_lazy3 = a.alloc(Term::Fold {
            source: outer_lazy,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 3,
            policy: FoldPolicy::Default,
        });
        assert_eq!(
            eval(&a, f_lazy3, &mut BTreeMap::new(), atoms),
            Ok(Value::Family(BTreeMap::from([(
                iv(0),
                Value::Family(BTreeMap::from([(iv(0), iv(30))]))
            )])))
        );
        let bad_d2 = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
            iv(0),
            Value::Family(BTreeMap::from([(iv(0), iv(1))])),
        )]))));
        let f_bad_p = a.alloc(Term::Fold {
            source: bad_d2,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 3,
            policy: FoldPolicy::Default,
        });
        assert_eq!(
            eval(&a, f_bad_p, &mut BTreeMap::new(), atoms),
            Err(KernelError::InvalidDepth {
                expected: 3,
                actual: 2
            })
        );
        let fam3 = a.alloc(Term::Fam {
            domain: r03,
            key_var: k_s,
            body: vk,
        });
        let sl02 = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![fam3, z0, z2],
        });
        let fold_sl = a.alloc(Term::Fold {
            source: sl02,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 1,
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
        );
        assert_eq!(sess.eval(fold_sl), Ok(iv(1)));
        assert!(!sess.take_lineage().unwrap().is_empty());

        // Mixed-depth Reindex keypath ordering (`[0]` vs `[1, 2]`) + lazy child in depth-3 Prim Fold.
        let mixed_m = a.alloc(Term::Lit(Value::Family(BTreeMap::from([
            (iv(0), iv(1)),
            (iv(1), Value::Family(BTreeMap::from([(iv(2), iv(3))]))),
        ]))));
        let re_mixed = a.alloc(Term::Reindex {
            source: mixed_m,
            key_var: k_s,
            val_var: None,
            new_key: vk,
            new_val: None,
            witness: ReindexWitness::Residue,
        });
        assert_eq!(
            eval(&a, re_mixed, &mut BTreeMap::new(), atoms),
            Ok(Value::Family(BTreeMap::from([
                (iv(0), iv(1)),
                (iv(1), Value::Family(BTreeMap::from([(iv(2), iv(3))]))),
            ])))
        );
        let lz_sym = interner.intern("lz_outer");
        let lz_v = a.alloc(Term::Var(lz_sym));
        let f_lz3 = a.alloc(Term::Fold {
            source: lz_v,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 3,
            policy: FoldPolicy::Default,
        });
        let mut fams = FamilyArena::new();
        let inner_fid = fams.alloc(LazyFamilyNode::Concrete {
            entries: BTreeMap::from([(
                iv(0),
                Value::Family(BTreeMap::from([(iv(0), iv(11)), (iv(1), iv(12))])),
            )]),
            is_interval: true,
        });
        let mut env_lz = BTreeMap::new();
        env_lz.insert(
            lz_sym,
            Value::Family(BTreeMap::from([(iv(0), Value::Lazy(inner_fid))])),
        );
        let mut ports_lz = MemoryPorts::new();
        let mut sess_lz = EvalSession::new(&a, env_lz, &mut ports_lz, atoms, EvalConfig::default())
            .with_families(fams);
        assert_eq!(
            sess_lz.eval(f_lz3),
            Ok(Value::Family(BTreeMap::from([(
                iv(0),
                Value::Family(BTreeMap::from([(iv(0), iv(23))]))
            )])))
        );

        // Nested Range child at depth 2 of a depth-3 Fold hits extract_nested_child_map::materialize_family_id,
        // and Reindex new_key(unbounded) / new_val(error) + unbounded Fold(Func) cover error propagation branches.
        let r02 = a.alloc(Term::Range {
            start: z0,
            end: Some(z2),
            inclusive: false,
        });
        let rng_nested = a.alloc(Term::Lit(Value::Family(BTreeMap::from([(
            iv(0),
            Value::Range(zed_kernel::IntRange {
                start: Int::from(0),
                end: Some(Int::from(2)),
                inclusive: false,
            }),
        )]))));
        let f_rng3 = a.alloc(Term::Fold {
            source: rng_nested,
            op: FoldOp::Prim(Prim::Add),
            identity: None,
            depth: 3,
            policy: FoldPolicy::Default,
        });
        assert_eq!(
            eval(&a, f_rng3, &mut BTreeMap::new(), atoms),
            Err(KernelError::InvalidDepth {
                expected: 3,
                actual: 2
            })
        );
        let r_open = a.alloc(Term::Range {
            start: z0,
            end: None,
            inclusive: false,
        });
        let bad_s = a.alloc(Term::Lit(Value::Str("bad".to_owned())));
        let bad_add = a.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![z1, bad_s],
        });
        let fam_err_key = a.alloc(Term::Fam {
            domain: r02,
            key_var: k_s,
            body: bad_add,
        });
        let re_err_key = a.alloc(Term::Reindex {
            source: r02,
            key_var: k_s,
            val_var: None,
            new_key: fam_err_key,
            new_val: None,
            witness: ReindexWitness::Residue,
        });
        assert_eq!(
            eval(&a, re_err_key, &mut BTreeMap::new(), atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
        let k_plus1 = a.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![vk, z1],
        });
        let re_bad_val = a.alloc(Term::Reindex {
            source: r02,
            key_var: k_s,
            val_var: None,
            new_key: k_plus1,
            new_val: Some(bad_add),
            witness: ReindexWitness::Residue,
        });
        assert_eq!(
            eval(&a, re_bad_val, &mut BTreeMap::new(), atoms),
            Err(KernelError::TypeMismatch { prim: Prim::Add })
        );
        let va = a.alloc(Term::Var(a_s));
        let vb = a.alloc(Term::Var(b_s));
        let add_ab = a.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![va, vb],
        });
        let add_fn = a.alloc(Term::Lambda {
            params: vec![a_s, b_s],
            body: add_ab,
        });
        for depth in [1u32, 2u32] {
            let f_unb = a.alloc(Term::Fold {
                source: r_open,
                op: FoldOp::Func {
                    func: add_fn,
                    consumes_atoms: false,
                },
                identity: None,
                depth,
                policy: FoldPolicy::Default,
            });
            assert!(matches!(
                eval(&a, f_unb, &mut BTreeMap::new(), atoms),
                Err(KernelError::UnboundedFamily(_))
            ));
        }
    }

    // 3. family_demand_ops.rs: scan_take_slice_uncached under Rounds + PMap rank_of with interner.
    {
        let mut a = TermArena::new();
        let z0 = a.alloc(Term::Lit(iv(0)));
        let z1 = a.alloc(Term::Lit(iv(1)));
        let z2 = a.alloc(Term::Lit(iv(2)));
        let z3 = a.alloc(Term::Lit(iv(3)));
        let z10 = a.alloc(Term::Lit(iv(10)));
        let z20 = a.alloc(Term::Lit(iv(20)));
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
        let sl_past = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![sparse, z10, z20],
        });
        let sl_over = a.alloc(Term::Prim {
            prim: Prim::Slice,
            args: vec![sparse, z1, z20],
        });
        let c_hit = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z2, sl_mid],
        });
        let c_lt = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z0, sl_mid],
        });
        let c_gap = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z3, sl_mid],
        });
        let c_gt = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z10, sl_mid],
        });
        let c_past = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z2, sl_past],
        });
        let c_over = a.alloc(Term::Prim {
            prim: Prim::ContainsKey,
            args: vec![z10, sl_over],
        });
        let tup = a.alloc(Term::Tuple(vec![c_hit, c_lt, c_gap, c_gt, c_past, c_over]));
        let r01 = a.alloc(Term::Range {
            start: z0,
            end: Some(z1),
            inclusive: false,
        });
        let empty_f = a.alloc(Term::Lit(Value::Family(BTreeMap::new())));
        let fix_sl = a.alloc(Term::Fix {
            self_var: f_s,
            init: empty_f,
            step: tup,
            kind: FixKind::Definedness {
                key_var: k_s,
                domain: Some(r01),
            },
        });
        let mut ports = MemoryPorts::new();
        assert_eq!(
            eval_with_ports(
                &a,
                fix_sl,
                &mut BTreeMap::new(),
                &mut ports,
                atoms,
                EvalConfig {
                    fuel: None,
                    fix_schedule: FixSchedule::Rounds,
                },
            ),
            Ok(Value::Family(BTreeMap::from([(
                iv(0),
                Value::Tuple(vec![
                    Value::Bool(true),
                    Value::Bool(false),
                    Value::Bool(false),
                    Value::Bool(false),
                    Value::Bool(false),
                    Value::Bool(false),
                ])
            )])))
        );
    }
}
