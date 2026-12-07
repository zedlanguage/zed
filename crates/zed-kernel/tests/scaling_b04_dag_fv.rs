//! Pinned hardware-PMU `1x -> 8x` scaling benchmark proving `free_vars` over
//! `Term::DagSchedule` chains scales in `O(C)` (not `O(C^2)`).

#![forbid(unsafe_code)]

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_intern::{Interner, SymId};
use zed_kernel::{KernelDagChunk, Prim, Term, TermArena, TermId, Value, free_vars};
use zed_num::Int;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct DagFvFixture {
    arena: TermArena,
    root: TermId,
    free_x: SymId,
}

fn build_dag_chain(c: usize) -> DagFvFixture {
    let mut interner = Interner::new();
    let free_x = interner.intern("x");
    let mut arena = TermArena::new();
    let one = arena.alloc(Term::Lit(Value::Int(Int::from(1))));
    let mut prev_sym = free_x;
    let mut chunks = Vec::with_capacity(c);
    for i in 0..c {
        let bind = interner.intern(&format!("b_{i}"));
        let prev_ref = arena.alloc(Term::Var(prev_sym));
        let body = arena.alloc(Term::Prim {
            prim: Prim::Add,
            args: vec![prev_ref, one],
        });
        chunks.push(KernelDagChunk { bind, body });
        prev_sym = bind;
    }
    let root = arena.alloc(Term::DagSchedule {
        chunks,
        outputs: vec![prev_sym],
    });
    DagFvFixture {
        arena,
        root,
        free_x,
    }
}

#[test]
fn kernel_dag_free_vars_linear_scaling() -> Result<(), Box<dyn std::error::Error>> {
    let rep = check_scaling(
        "kernel_dag_free_vars_500_to_4000",
        500,
        3,
        build_dag_chain,
        |fx| {
            let fv = free_vars(black_box(&fx.arena), fx.root, &[]);
            assert_eq!(fv.len(), 1);
            assert!(fv.contains(&fx.free_x));
            black_box(fv)
        },
    )?;
    eprintln!(
        "[scaling_b04_dag_fv] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio <= PREFERRED_RATIO);
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    Ok(())
}

#[test]
fn dag_free_vars_negative_controls() -> Result<(), Box<dyn std::error::Error>> {
    // Negative control 1: quadratic `Vec::contains` exclusion scan (pre-fix) fails WorkLimitExceeded.
    let neg_quad = check_scaling(
        "kernel_dag_fv_quadratic_neg",
        128,
        3,
        |n| (0..n).map(|i| i as u32).collect::<Vec<u32>>(),
        |xs| {
            let mut excl = Vec::with_capacity(xs.len());
            let mut hits = 0usize;
            for &x in xs {
                if excl.contains(&x) {
                    hits += 1;
                }
                excl.push(x);
            }
            black_box((hits, excl.len()))
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Negative control 2: constant-work closure fails `WorkExpectation::Linear`.
    let const_rep = check_scaling(
        "kernel_dag_fv_const_neg",
        128,
        3,
        |n| n,
        |&n| black_box(n.wrapping_mul(3) ^ 7),
    )?;
    assert!(matches!(
        const_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    Ok(())
}
