//! Core-0 Hardware-PMU `1x -> 8x` scaling benchmarks and all 3 fail-closed negative
//! controls for `crates/zed-kernel` interpreter dispatch, scalar fast paths,
//! match/fold trampolines, and scratch-frame reuse.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, FoldOp, FoldPolicy, MatchArm, MemoryPorts, Pattern,
    Prim, Term, TermArena, TermId, Value, eval_with_ports,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn make_atoms() -> BuiltinAtoms {
    let mut interner = Interner::new();
    BuiltinAtoms::from_interner(&mut interner)
}

fn report_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    eprintln!(
        "[pmu-kernel] {}: n={}..{} metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.small_n,
        rep.large_n,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    assert!(
        !rep.above_preferred,
        "{} exceeded {PREFERRED_RATIO:.1}x preferred ratio: work={:.2}x, bytes={:?}",
        rep.name, rep.work_ratio, rep.bytes_ratio
    );
    Ok(())
}

/// Builds an `n`-step arithmetic + comparison + bitwise + match chain:
/// exercises binary/unary scalar primitives (`Add`, `BitXor`, `Lt`, `Eq`, `Not`),
/// `Let`, `If`, and `Match` without creating a heap `Vec<Value>` per op.
fn build_scalar_arith_match_chain(n: usize) -> (TermArena, TermId, BuiltinAtoms) {
    let atoms = make_atoms();
    let mut arena = TermArena::new();
    let acc = SymId(10);
    let tmp = SymId(11);
    let zero = arena.alloc(Term::Lit(Value::Int(Int::from(0))));
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let mask = arena.alloc(Term::Lit(Value::Int(Int::from(0xFF))));
    let mut body = arena.alloc(Term::Var(acc));

    for i in (0..n).rev() {
        let step_c = arena.alloc(Term::Lit(Value::Int(Int::from((i as i64) + 1))));
        let a_ref = arena.alloc(Term::Var(acc));
        let added = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![a_ref, step_c],
        });
        let xored = arena.alloc(Term::Prim {
            prim: Prim::BitXor,
            args: vec![added, mask],
        });
        let is_eq = arena.alloc(Term::Prim {
            prim: Prim::Eq,
            args: vec![xored, zero],
        });
        let not_eq = arena.alloc(Term::Prim {
            prim: Prim::Not,
            args: vec![is_eq],
        });
        let m_body_true = arena.alloc(Term::Var(tmp));
        let m_body_false = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![m_body_true, one],
        });
        let matched = arena.alloc(Term::Match {
            scrutinee: not_eq,
            arms: vec![
                MatchArm {
                    pattern: Pattern::Lit(Value::Bool(true)),
                    body: m_body_true,
                },
                MatchArm {
                    pattern: Pattern::Wildcard,
                    body: m_body_false,
                },
            ],
        });
        let bind_acc = arena.alloc(Term::Let {
            name: acc,
            value: matched,
            body,
        });
        body = arena.alloc(Term::Let {
            name: tmp,
            value: xored,
            body: bind_acc,
        });
    }
    let root = arena.alloc(Term::Let {
        name: acc,
        value: zero,
        body,
    });
    (arena, root, atoms)
}

/// Builds a closure-based flat `Term::Fold` over an `n`-element family:
/// exercises `FoldFlatState` box reuse, closure invocation, and scalar `Add`.
fn build_closure_fold_workload(n: usize) -> (TermArena, TermId, BuiltinAtoms) {
    let atoms = make_atoms();
    let mut arena = TermArena::new();
    let p_a = SymId(20);
    let p_b = SymId(21);
    let mut entries = BTreeMap::new();
    for i in 0..n {
        entries.insert(
            Value::Int(Int::from(i as i64)),
            Value::Int(Int::from((i as i64) * 3 + 1)),
        );
    }
    let src = arena.alloc(Term::Lit(Value::Family(entries)));
    let va = arena.alloc(Term::Var(p_a));
    let vb = arena.alloc(Term::Var(p_b));
    let add = arena.alloc(Term::Prim {
        prim: Prim::Add,
        args: vec![va, vb],
    });
    let lam = arena.alloc(Term::Lambda {
        params: vec![p_a, p_b],
        body: add,
    });
    let fold = arena.alloc(Term::Fold {
        source: src,
        op: FoldOp::Func {
            func: lam,
            consumes_atoms: false,
        },
        identity: None,
        depth: 1,
        policy: FoldPolicy::Default,
    });
    (arena, fold, atoms)
}

fn check_kernel_scalar_chain() -> TestRes {
    let rep = check_scaling(
        "kernel_scalar_arith_bitwise_match_chain",
        256,
        5,
        build_scalar_arith_match_chain,
        |(arena, root, atoms)| {
            let mut ports = MemoryPorts::new();
            let res = eval_with_ports(
                arena,
                *root,
                &mut BTreeMap::new(),
                &mut ports,
                *atoms,
                EvalConfig::default(),
            );
            assert!(res.is_ok(), "scalar chain eval failed: {res:?}");
            black_box(res.ok())
        },
    )?;
    report_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_kernel_closure_fold() -> TestRes {
    let rep = check_scaling(
        "kernel_closure_fold_trampoline",
        256,
        5,
        build_closure_fold_workload,
        |(arena, root, atoms)| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                arena,
                BTreeMap::new(),
                &mut ports,
                *atoms,
                EvalConfig::default(),
            );
            let res = sess.eval(*root);
            assert!(res.is_ok(), "closure fold eval failed: {res:?}");
            black_box(res.ok())
        },
    )?;
    report_linear(&rep, BytesExpectation::MustAllocate)
}

fn check_three_negative_controls() -> TestRes {
    // 1. Fail-closed quadratic work negative control.
    let neg_quad = check_scaling(
        "kernel_neg_quadratic_work",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_quad must fail closed with WorkLimitExceeded, got {neg_quad:?}"
    );

    // 2. Fail-closed unexpected heap allocation negative control.
    let neg_alloc = check_scaling(
        "kernel_neg_unexpected_alloc",
        256,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "neg_alloc must fail closed on ExpectZero"
    );

    // 3. Fail-closed sublinear negative control using LCG to defeat constant folding.
    let neg_sub = check_scaling(
        "kernel_neg_sub_lcg",
        2048,
        3,
        |n| n,
        |&n| {
            let mut state = 0x9E37_79B9_7F4A_7C15u64 ^ (n as u64);
            for _ in 0..n {
                state = state
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(1_442_695_040_888_963_407);
            }
            black_box(state)
        },
    )?;
    assert!(
        neg_sub
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "neg_sub (LCG linear loop) must fail closed on Sublinear(1.5)"
    );
    Ok(())
}

#[test]
fn perf_kernel_dispatch_and_trampoline_pmu_suite() -> TestRes {
    check_kernel_scalar_chain()?;
    check_kernel_closure_fold()?;
    check_three_negative_controls()?;
    Ok(())
}
