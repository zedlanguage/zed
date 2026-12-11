//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for Phase C Chunk 2
//! `zed-kernel` fixes:
//! 1. Deep `Drop`/`Take`/`Slice` chain `count` over an infinite range (`O(n)` vs
//!    previously `O(n^2)` `is_infinite_interval_like` re-scans + stack overflow).
//! 2. Negative controls for both work ratio (`WorkLimitExceeded`) and
//!    `ExpectZero` (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating,
};
use zed_intern::Interner;
use zed_kernel::{
    BuiltinAtoms, EvalConfig, EvalSession, IntRange, MemoryPorts, Prim, Term, TermArena, Value,
};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct CountChainCase {
    arena: TermArena,
    atoms: BuiltinAtoms,
    root: zed_kernel::TermId,
}

fn build_infinite_drop_take_chain(n: usize) -> CountChainCase {
    let mut interner = Interner::new();
    let atoms = BuiltinAtoms::from_interner(&mut interner);
    let mut arena = TermArena::new();
    let mut cur = arena.alloc(Term::Lit(Value::Range(IntRange::open(Int::zero()))));
    let c1 = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    for _ in 0..n {
        cur = arena.alloc(Term::Prim {
            prim: Prim::Drop,
            args: vec![cur, c1],
        });
    }
    let c42 = arena.alloc(Term::Lit(Value::Int(Int::from(42))));
    cur = arena.alloc(Term::Prim {
        prim: Prim::Take,
        args: vec![cur, c42],
    });
    let root = arena.alloc(Term::Prim {
        prim: Prim::Count,
        args: vec![cur],
    });
    CountChainCase { arena, atoms, root }
}

#[test]
fn kernel_phase_c_chunk2_pmu_scaling_and_negative_controls()
-> Result<(), Box<dyn std::error::Error>> {
    // 1. Deep Drop^n + Take(42) over InfiniteRange: strictly O(n) work & bytes.
    let rep = check_scaling_allocating(
        "kernel_known_domain_len_drop_inf_chain_512_to_4096",
        512,
        3,
        build_infinite_drop_take_chain,
        |case| {
            let mut ports = MemoryPorts::new();
            let mut sess = EvalSession::new(
                &case.arena,
                BTreeMap::new(),
                &mut ports,
                case.atoms,
                EvalConfig::default(),
            );
            let out = sess.eval(black_box(case.root));
            assert_eq!(out, Ok(Value::Int(Int::from(42))));
            black_box(out.is_ok())
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "known_domain_len work ratio {:.2}x > {PREFERRED_RATIO}",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "known_domain_len bytes ratio {:.2}x > {PREFERRED_RATIO}",
            br
        );
    }

    // 2. Negative control: O(n^2) loop fails closed.
    let quad = check_scaling(
        "kernel_chunk2_quadratic_neg",
        128,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i + j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 3. Negative control: ExpectZero rejects allocating closure.
    let alloc = check_scaling(
        "kernel_chunk2_expect_zero_neg",
        64,
        3,
        |n| n,
        |&n| {
            let v = vec![0u64; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
