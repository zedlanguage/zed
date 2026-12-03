//! Output-sensitive `O((n + m) log m + k)` kernel interval join correctness and
//! hardware-PMU `1x -> 8x` scaling suite (`zed-benchkit`, `CountingAllocator`).
//!
//! Exercises the adversarial workload with one long spanning interval
//! `[0, 1_000_000]` plus `n` short non-overlapping expired intervals `[2*i, 2*i+1]`
//! that previously triggered `O(n^2)` rescans, verifying both `#closed` and
//! `#halfOpen` modes stay within `<= 9.0x` work and heap-byte ratios, alongside
//! a quadratic negative control proving the scaling harness catches `O(n^2)` regressions.

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, MemoryPorts, Prim, Term, TermArena, TermId, Value, eval,
    eval_with_ports,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct IntervalFixture {
    arena: TermArena,
    root: TermId,
    env: BTreeMap<zed_intern::SymId, Value>,
    atoms: BuiltinAtoms,
}

fn make_interval(lo: i64, hi: i64, payload: i64) -> Value {
    Value::Tuple(vec![
        Value::Int(Int::from(lo)),
        Value::Int(Int::from(hi)),
        Value::Int(Int::from(payload)),
    ])
}

/// Builds the adversarial interval-join fixture:
/// - `left`: `n` short non-overlapping query intervals `[4*i + 2, 4*i + 3]`
/// - `right`: 1 long spanning interval `[0, 10_000_000]` + `n` expired short
///   intervals `[4*i, 4*i + 1]` that do not overlap any query interval.
///
/// Exact output size is `k = n` (every query overlaps only the single long interval).
fn build_adversarial_interval_fixture(n: usize, mode: i64) -> IntervalFixture {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let ls = interner.intern("left");
    let rs = interner.intern("right");

    let mut left_items = Vec::with_capacity(n);
    let mut right_items = Vec::with_capacity(n + 1);
    right_items.push(make_interval(0, 10_000_000, -1));
    for i in 0..n {
        let base = (i as i64) * 4;
        left_items.push(make_interval(base + 2, base + 3, i as i64));
        right_items.push(make_interval(base, base + 1, i as i64));
    }

    let mut env = BTreeMap::new();
    env.insert(ls, Value::Tuple(left_items));
    env.insert(rs, Value::Tuple(right_items));

    let mut arena = TermArena::new();
    let m = arena.alloc(Term::Lit(Value::Int(Int::from(mode))));
    let lv = arena.alloc(Term::Var(ls));
    let rv = arena.alloc(Term::Var(rs));
    let root = arena.alloc(Term::Prim {
        prim: Prim::JoinNWay,
        args: vec![m, lv, rv],
    });
    IntervalFixture {
        arena,
        root,
        env,
        atoms,
    }
}

#[test]
fn kernel_interval_join_closed_half_open_unsorted_and_order_correctness()
-> Result<(), Box<dyn std::error::Error>> {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let ls = interner.intern("left");
    let rs = interner.intern("right");

    // Unsorted intervals with touching boundary at 5, overlapping long span, and ties.
    let left_vals = vec![
        make_interval(5, 8, 20),
        make_interval(0, 5, 10),
        make_interval(12, 14, 30),
    ];
    let right_vals = vec![
        make_interval(5, 6, 200),
        make_interval(0, 10, 100),
        make_interval(1, 3, 150),
    ];

    let run_mode = |mode: i64| -> Result<Value, zed_kernel::KernelError> {
        let mut env = BTreeMap::new();
        env.insert(ls, Value::Tuple(left_vals.clone()));
        env.insert(rs, Value::Tuple(right_vals.clone()));
        let mut arena = TermArena::new();
        let m = arena.alloc(Term::Lit(Value::Int(Int::from(mode))));
        let lv = arena.alloc(Term::Var(ls));
        let rv = arena.alloc(Term::Var(rs));
        let root = arena.alloc(Term::Prim {
            prim: Prim::JoinNWay,
            args: vec![m, lv, rv],
        });
        eval(&arena, root, &mut env, atoms)
    };

    // Closed mode (2): `[0, 5]` touches `[5, 6]` -> overlaps!
    let closed = run_mode(2)?;
    let Value::Tuple(ref closed_pairs) = closed else {
        return Err("expected tuple sequence from closed intervalJoin".into());
    };
    let expected_closed = vec![
        // [0, 5] (10) overlaps [0, 10] (100), [1, 3] (150), [5, 6] (200)
        Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(100))]),
        Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(150))]),
        Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(200))]),
        // [5, 8] (20) overlaps [0, 10] (100), [5, 6] (200)
        Value::Tuple(vec![Value::Int(Int::from(20)), Value::Int(Int::from(100))]),
        Value::Tuple(vec![Value::Int(Int::from(20)), Value::Int(Int::from(200))]),
    ];
    assert_eq!(*closed_pairs, expected_closed);

    // Half-open mode (3): `[0, 5)` does NOT overlap `[5, 6)`.
    let half_open = run_mode(3)?;
    let Value::Tuple(ref ho_pairs) = half_open else {
        return Err("expected tuple sequence from halfOpen intervalJoin".into());
    };
    let expected_ho = vec![
        Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(100))]),
        Value::Tuple(vec![Value::Int(Int::from(10)), Value::Int(Int::from(150))]),
        Value::Tuple(vec![Value::Int(Int::from(20)), Value::Int(Int::from(100))]),
        Value::Tuple(vec![Value::Int(Int::from(20)), Value::Int(Int::from(200))]),
    ];
    assert_eq!(*ho_pairs, expected_ho);

    // Adversarial fixture exact output count check (`n` matches, each paired with payload -1).
    let mut adv = build_adversarial_interval_fixture(32, 2);
    let adv_res = eval(&adv.arena, adv.root, &mut adv.env, adv.atoms)?;
    let Value::Tuple(ref adv_pairs) = adv_res else {
        return Err("expected tuple sequence from adversarial intervalJoin".into());
    };
    assert_eq!(adv_pairs.len(), 32);
    for (idx, pair) in adv_pairs.iter().enumerate() {
        assert_eq!(
            *pair,
            Value::Tuple(vec![
                Value::Int(Int::from(idx as i64)),
                Value::Int(Int::from(-1)),
            ])
        );
    }

    // Empty right / empty left return empty sequence cleanly.
    let mut empty_env = BTreeMap::new();
    empty_env.insert(ls, Value::Tuple(Vec::new()));
    empty_env.insert(rs, Value::Tuple(right_vals));
    let mut arena = TermArena::new();
    let m = arena.alloc(Term::Lit(Value::Int(Int::from(2))));
    let lv = arena.alloc(Term::Var(ls));
    let rv = arena.alloc(Term::Var(rs));
    let root = arena.alloc(Term::Prim {
        prim: Prim::JoinNWay,
        args: vec![m, lv, rv],
    });
    assert_eq!(
        eval(&arena, root, &mut empty_env, atoms)?,
        Value::Tuple(Vec::new())
    );
    Ok(())
}

#[test]
fn kernel_interval_join_adversarial_1x_vs_8x_pmu_scaling_and_negative_control()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Closed interval join on adversarial 1-long + n-expired-short workload (`n = 1024 -> 8192`).
    let closed_rep = check_scaling_fresh(
        "kernel_interval_join_closed_adversarial",
        1024,
        3,
        |n| build_adversarial_interval_fixture(n, 2),
        |mut fx| {
            let mut ports = MemoryPorts::new();
            let out = eval_with_ports(
                &fx.arena,
                fx.root,
                &mut fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            black_box((out, fx))
        },
    )?;
    eprintln!(
        "interval_join_closed: work={:.2}x bytes={:.2}x ({:?})",
        closed_rep.work_ratio,
        closed_rep.bytes_ratio.unwrap_or(0.0),
        closed_rep.metric
    );
    closed_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    closed_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        closed_rep.work_ratio <= PREFERRED_RATIO,
        "closed intervalJoin work ratio exceeded {PREFERRED_RATIO}x: {closed_rep:?}"
    );
    assert!(
        closed_rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "closed intervalJoin bytes ratio exceeded {PREFERRED_RATIO}x: {closed_rep:?}"
    );

    // 2. Half-open interval join on the same adversarial workload (`n = 1024 -> 8192`).
    let ho_rep = check_scaling_fresh(
        "kernel_interval_join_half_open_adversarial",
        1024,
        3,
        |n| build_adversarial_interval_fixture(n, 3),
        |mut fx| {
            let mut ports = MemoryPorts::new();
            let out = eval_with_ports(
                &fx.arena,
                fx.root,
                &mut fx.env,
                &mut ports,
                fx.atoms,
                EvalConfig::default(),
            );
            black_box((out, fx))
        },
    )?;
    eprintln!(
        "interval_join_half_open: work={:.2}x bytes={:.2}x ({:?})",
        ho_rep.work_ratio,
        ho_rep.bytes_ratio.unwrap_or(0.0),
        ho_rep.metric
    );
    ho_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    ho_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        ho_rep.work_ratio <= PREFERRED_RATIO,
        "halfOpen intervalJoin work ratio exceeded {PREFERRED_RATIO}x: {ho_rep:?}"
    );
    assert!(
        ho_rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "halfOpen intervalJoin bytes ratio exceeded {PREFERRED_RATIO}x: {ho_rep:?}"
    );

    // 3. Negative control: deliberate quadratic O(n^2) interval scan MUST fail with WorkLimitExceeded.
    let neg = check_scaling(
        "kernel_interval_join_quadratic_negative_control",
        64,
        3,
        |n| {
            let mut right = Vec::with_capacity(n + 1);
            right.push((0i64, 10_000_000i64));
            let mut left = Vec::with_capacity(n);
            for i in 0..n {
                let base = (i as i64) * 4;
                left.push((base + 2, base + 3));
                right.push((base, base + 1));
            }
            (left, right)
        },
        |(left, right)| {
            let mut hits = 0u64;
            for &(l_lo, l_hi) in left {
                for &(r_lo, r_hi) in right {
                    if r_lo <= l_hi && l_lo <= r_hi {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to trip WorkLimitExceeded, got {neg:?}"
    );
    Ok(())
}
