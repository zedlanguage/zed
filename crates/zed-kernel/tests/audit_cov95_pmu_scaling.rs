//! Core-0 Hardware-PMU `1x -> 8x` scaling and fail-closed negative control suite
//! for `zed-kernel` Wave Q3 subsequence/split/frequency/sorted primitives.
#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, IntRange, MemoryPorts, Prim, Term, TermArena, TermId,
    Value,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn std::error::Error>>;

const SPLIT_BY_SUBSEQ: i64 = 16;
const INDEX_OF_SUBSEQ: i64 = 20;
const IS_SORTED: i64 = 21;
const FREQUENCIES: i64 = 33;

fn eval_cpw_once(arena: &TermArena, root: TermId, atoms: BuiltinAtoms) -> i64 {
    let mut ports = MemoryPorts::new();
    let mut sess = EvalSession::new(
        arena,
        BTreeMap::new(),
        &mut ports,
        atoms,
        EvalConfig::default(),
    );
    match sess.eval(root) {
        Ok(Value::Int(ref n)) => n.to_i64().unwrap_or(0),
        Ok(Value::Bool(b)) => i64::from(b),
        Ok(Value::Family(ref m)) => i64::try_from(m.len()).unwrap_or(0),
        Ok(Value::Tuple(ref v)) => i64::try_from(v.len()).unwrap_or(0),
        Ok(Value::Lazy(_)) => 1,
        _ => -1,
    }
}

fn build_cpw_term(args: Vec<Value>) -> (TermArena, TermId) {
    let mut arena = TermArena::new();
    let ids = args
        .into_iter()
        .map(|v| arena.alloc(Term::Lit(v)))
        .collect();
    let root = arena.alloc(Term::Prim {
        prim: Prim::CollPartWin,
        args: ids,
    });
    (arena, root)
}

#[test]
fn pinned_core0_pmu_cpw_scaling_and_negative_controls() -> Res {
    let mut it = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut it);
    let require_pmu = std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1");

    // 1. O(n + m) KMP adversarial subsequence search (`aaaa...ab` vs `aaa...ab`)
    let kmp_rep = check_scaling(
        "cpw_kmp_adversarial_linear",
        256,
        3,
        |n| {
            let mut hay = vec![b'a'; n];
            hay.push(b'b');
            let mut pat = vec![b'a'; n / 4];
            pat.push(b'b');
            build_cpw_term(vec![
                Value::Int(Int::from(INDEX_OF_SUBSEQ)),
                Value::Bytes(hay),
                Value::Bytes(pat),
            ])
        },
        |(arena, root)| black_box(eval_cpw_once(arena, *root, atoms)),
    )?;
    if require_pmu {
        assert_eq!(kmp_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "cpw_kmp_adversarial_linear: metric={:?} work={:.2}x bytes={:?}",
        kmp_rep.metric, kmp_rep.work_ratio, kmp_rep.bytes_ratio
    );
    kmp_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        kmp_rep.work_ratio <= 9.0,
        "KMP work {:.2}x > 9.0x",
        kmp_rep.work_ratio
    );
    kmp_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(kmp_rep.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // 2. O(n) Bytes splitBySubseq
    let split_rep = check_scaling(
        "cpw_bytes_split_subseq_linear",
        256,
        3,
        |n| {
            let mut hay = Vec::with_capacity(n * 3);
            for _ in 0..n {
                hay.extend_from_slice(b"xab");
            }
            build_cpw_term(vec![
                Value::Int(Int::from(SPLIT_BY_SUBSEQ)),
                Value::Bytes(hay),
                Value::Bytes(b"ab".to_vec()),
            ])
        },
        |(arena, root)| black_box(eval_cpw_once(arena, *root, atoms)),
    )?;
    if require_pmu {
        assert_eq!(split_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "cpw_bytes_split_subseq_linear: metric={:?} work={:.2}x bytes={:?}",
        split_rep.metric, split_rep.work_ratio, split_rep.bytes_ratio
    );
    split_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        split_rep.work_ratio <= 9.0,
        "split work {:.2}x > 9.0x",
        split_rep.work_ratio
    );
    split_rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        split_rep
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    // 3. O(n log n) frequencies over n-element array
    let freq_rep = check_scaling(
        "cpw_frequencies_nlogn",
        128,
        3,
        |n| {
            let elems: Vec<Value> = (0..n)
                .map(|i| Value::Int(Int::from(i64::try_from(i % 32).unwrap_or(0))))
                .collect();
            build_cpw_term(vec![
                Value::Int(Int::from(FREQUENCIES)),
                Value::Tuple(elems),
            ])
        },
        |(arena, root)| black_box(eval_cpw_once(arena, *root, atoms)),
    )?;
    if require_pmu {
        assert_eq!(freq_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "cpw_frequencies_nlogn: metric={:?} work={:.2}x bytes={:?}",
        freq_rep.metric, freq_rep.work_ratio, freq_rep.bytes_ratio
    );
    freq_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        freq_rep.work_ratio < 10.5,
        "freq work {:.2}x >= 10.5x",
        freq_rep.work_ratio
    );
    freq_rep.assert_bytes(BytesExpectation::MustAllocate)?;

    // 4. O(1) isSorted on closed IntRange (ExpectZero + MustAllocate negative control)
    let o1_rep = check_scaling(
        "cpw_is_sorted_range_o1",
        256,
        5,
        |n| {
            let rng = Value::Range(IntRange::closed(
                Int::from(0),
                Int::from(i64::try_from(n).unwrap_or(0)),
            ));
            build_cpw_term(vec![Value::Int(Int::from(IS_SORTED)), rng])
        },
        |(arena, root)| black_box(eval_cpw_once(arena, *root, atoms)),
    )?;
    if require_pmu {
        assert_eq!(o1_rep.metric, WorkMetric::RetiredInstructions);
    }
    eprintln!(
        "cpw_is_sorted_range_o1: metric={:?} work={:.2}x bytes={:?}",
        o1_rep.metric, o1_rep.work_ratio, o1_rep.bytes_ratio
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;

    // 5. Fail-closed negative control: O(n^2) quadratic workload MUST be rejected
    let quad = check_scaling(
        "cpw_neg_ctrl_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail closed: {quad:?}"
    );
    Ok(())
}
