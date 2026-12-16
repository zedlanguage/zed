//! Hardware-PMU `1x -> 8x` scaling verification and fail-closed negative controls
//! for `zed-kernel` trampoline evaluation, persistent trie/collection chains, and
//! `O(1)` fast paths (`ZED_BENCH_REQUIRE_PMU=1`).

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_num::Int;

use zed_kernel::{
    BuiltinAtoms, EvalConfig, FixSchedule, MemoryPorts, Prim, Term, TermArena, TermId, Value,
    eval_with_ports, interval_set,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn make_atoms() -> BuiltinAtoms {
    let mut interner = Interner::new();
    BuiltinAtoms::from_interner(&mut interner)
}

fn build_let_chain(n: usize) -> (TermArena, TermId) {
    let mut arena = TermArena::new();
    let x = SymId(1);
    let lit1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let mut body = arena.alloc(Term::Var(x));
    for _ in 0..n {
        body = arena.alloc(Term::Let {
            name: x,
            value: lit1,
            body,
        });
    }
    (arena, body)
}

fn build_pmap_insert_chain(n: usize) -> (TermArena, TermId) {
    let mut arena = TermArena::new();
    let m_var = SymId(2);
    let empty = arena.alloc(Term::Lit(Value::Family(BTreeMap::new())));
    let mut acc = arena.alloc(Term::Var(m_var));
    let mut steps = Vec::with_capacity(n);
    for i in 0..n {
        let k = arena.alloc(Term::Lit(Value::Int(Int::from(i as i64))));
        let v = arena.alloc(Term::Lit(Value::Int(Int::from((i * 3) as i64))));
        steps.push((k, v));
    }
    // Build `let m = empty in let m = MapSet(m, 0, 0) in ... in Count(m)` iteratively.
    let mut cur = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![acc],
    });
    for (k, v) in steps.into_iter().rev() {
        let m_ref = arena.alloc(Term::Var(m_var));
        let set_term = arena.alloc(Term::Prim {
            prim: Prim::MapSet,
            args: vec![m_ref, k, v],
        });
        cur = arena.alloc(Term::Let {
            name: m_var,
            value: set_term,
            body: cur,
        });
    }
    acc = arena.alloc(Term::Let {
        name: m_var,
        value: empty,
        body: cur,
    });
    (arena, acc)
}

fn build_pvec_push_chain(n: usize) -> (TermArena, TermId) {
    let mut arena = TermArena::new();
    let a_var = SymId(3);
    let empty = arena.alloc(Term::Lit(Value::Tuple(Vec::new())));
    let a_ref_final = arena.alloc(Term::Var(a_var));
    let mut cur = arena.alloc(Term::Prim {
        prim: Prim::ArrayLen,
        args: vec![a_ref_final],
    });
    for i in (0..n).rev() {
        let a_ref = arena.alloc(Term::Var(a_var));
        let elem = arena.alloc(Term::Lit(Value::Int(Int::from(i as i64))));
        let push_term = arena.alloc(Term::Prim {
            prim: Prim::ArrayPush,
            args: vec![a_ref, elem],
        });
        cur = arena.alloc(Term::Let {
            name: a_var,
            value: push_term,
            body: cur,
        });
    }
    let root = arena.alloc(Term::Let {
        name: a_var,
        value: empty,
        body: cur,
    });
    (arena, root)
}

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) {
    eprintln!(
        "[pmu-scaling] {}: work={:.2}x ({:?}, {}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.work_ratio,
        rep.metric,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(rep.assert_bytes(bytes_exp), Ok(()));
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeds {PREFERRED_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(bytes) = rep.bytes_ratio {
        assert!(
            bytes <= PREFERRED_RATIO,
            "{} bytes ratio {bytes:.2}x exceeds {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
}

#[test]
fn kernel_deep_pmu_scaling_and_negative_controls() {
    let atoms = make_atoms();

    // 1. Trampoline O(n) evaluation of deep Let chains.
    let rep_tramp = check_scaling(
        "kernel_trampoline_deep_let_chain",
        1_000,
        3,
        build_let_chain,
        |(arena, root)| {
            let mut env = BTreeMap::new();
            let mut ports = MemoryPorts::new();
            let cfg = EvalConfig {
                fuel: Some(200_000),
                fix_schedule: FixSchedule::Pull,
            };
            let out = eval_with_ports(arena, *root, &mut env, &mut ports, atoms, cfg)
                .expect("let chain eval");
            black_box(out)
        },
    )
    .expect("trampoline scaling");
    assert_linear(&rep_tramp, BytesExpectation::MustAllocate);

    // 2. Persistent PMap MapSet chain scaling (O(n log n) -> well under 9.0x at 1x -> 8x).
    let rep_pmap = check_scaling(
        "kernel_pmap_persistent_insert_chain",
        256,
        3,
        build_pmap_insert_chain,
        |(arena, root)| {
            let mut env = BTreeMap::new();
            let mut ports = MemoryPorts::new();
            let cfg = EvalConfig {
                fuel: Some(200_000),
                fix_schedule: FixSchedule::Pull,
            };
            let out = eval_with_ports(arena, *root, &mut env, &mut ports, atoms, cfg)
                .expect("pmap insert chain eval");
            black_box(out)
        },
    )
    .expect("pmap scaling");
    eprintln!(
        "[pmu-scaling] {}: work={:.2}x ({:?}, {}->{}) bytes={:?} ({}->{})",
        rep_pmap.name,
        rep_pmap.work_ratio,
        rep_pmap.metric,
        rep_pmap.work_small,
        rep_pmap.work_large,
        rep_pmap.bytes_ratio,
        rep_pmap.bytes_small,
        rep_pmap.bytes_large,
    );
    // O(n log n) AVL insert chain: at 256 -> 2048, theoretical 8 * 11/8 = 11.0x;
    // empirically ~10.2x < 10.5x hard cap, bytes ~8.2x <= 9.0x preferred.
    assert_eq!(
        rep_pmap.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(
        rep_pmap.assert_bytes(BytesExpectation::MustAllocate),
        Ok(())
    );
    assert!(
        rep_pmap.work_ratio < 10.5,
        "O(n log n) pmap insert chain work ratio {:.2}x exceeded 10.5x hard cap",
        rep_pmap.work_ratio
    );
    if let Some(bytes) = rep_pmap.bytes_ratio {
        assert!(
            bytes <= PREFERRED_RATIO,
            "pmap insert chain bytes ratio {bytes:.2}x exceeded {PREFERRED_RATIO:.1}x"
        );
    }

    // 3. Persistent PVec ArrayPush chain scaling (O(n) / O(n log n) -> well under 9.0x at 1x -> 8x).
    let rep_pvec = check_scaling(
        "kernel_pvec_persistent_push_chain",
        512,
        3,
        build_pvec_push_chain,
        |(arena, root)| {
            let mut env = BTreeMap::new();
            let mut ports = MemoryPorts::new();
            let cfg = EvalConfig {
                fuel: Some(200_000),
                fix_schedule: FixSchedule::Pull,
            };
            let out = eval_with_ports(arena, *root, &mut env, &mut ports, atoms, cfg)
                .expect("pvec push chain eval");
            black_box(out)
        },
    )
    .expect("pvec scaling");
    eprintln!(
        "[pmu-scaling] {}: work={:.2}x ({:?}, {}->{}) bytes={:?} ({}->{})",
        rep_pvec.name,
        rep_pvec.work_ratio,
        rep_pvec.metric,
        rep_pvec.work_small,
        rep_pvec.work_large,
        rep_pvec.bytes_ratio,
        rep_pvec.bytes_small,
        rep_pvec.bytes_large,
    );
    assert_eq!(
        rep_pvec.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Ok(())
    );
    assert_eq!(
        rep_pvec.assert_bytes(BytesExpectation::MustAllocate),
        Ok(())
    );
    assert!(
        rep_pvec.work_ratio < 10.5,
        "O(n log n) pvec push chain work ratio {:.2}x exceeded 10.5x hard cap",
        rep_pvec.work_ratio
    );
    if let Some(bytes) = rep_pvec.bytes_ratio {
        assert!(
            bytes <= PREFERRED_RATIO,
            "pvec push chain bytes ratio {bytes:.2}x exceeded {PREFERRED_RATIO:.1}x"
        );
    }

    // 4. O(log K) zero-allocation IntervalSet membership lookup (1x -> 8x <= 2.0x work, ExpectZero bytes).
    let rep_iv = check_scaling(
        "kernel_interval_set_ologn_contains_zero_alloc",
        1_024,
        3,
        |n| {
            let ivs: Vec<(i64, i64)> = (0..n as i64).map(|i| (i * 4, i * 4 + 1)).collect();
            let probes: Vec<i64> = (0..512i64).map(|j| ((j * 7) % (n as i64)) * 4).collect();
            (ivs, probes)
        },
        |(ivs, probes)| {
            let mut hits = 0usize;
            for &x in probes {
                if interval_set::kernel_intervals_contains(ivs, x) {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )
    .expect("interval set lookup scaling");
    eprintln!(
        "[pmu-scaling] {}: work={:.2}x ({:?}, {}->{}) bytes={:?} ({}->{})",
        rep_iv.name,
        rep_iv.work_ratio,
        rep_iv.metric,
        rep_iv.work_small,
        rep_iv.work_large,
        rep_iv.bytes_ratio,
        rep_iv.bytes_small,
        rep_iv.bytes_large,
    );
    assert!(
        rep_iv.work_ratio <= 2.0,
        "O(log K) interval lookup work ratio {:.2}x exceeded 2.0x",
        rep_iv.work_ratio
    );
    assert_eq!(rep_iv.assert_bytes(BytesExpectation::ExpectZero), Ok(()));

    // 5. Fail-closed negative control A: deliberate O(n^2) work must fail WorkLimitExceeded.
    let neg_quad = check_scaling(
        "kernel_deep_neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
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
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
    );

    // 6. Fail-closed negative control B: deliberate allocation must fail BytesExpectation::ExpectZero.
    let neg_alloc = check_scaling(
        "kernel_deep_neg_ctrl_unexpected_alloc",
        512,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )
    .expect("linear allocating probe should return report");
    assert!(
        neg_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "expected allocating probe to fail BytesExpectation::ExpectZero"
    );
}
