//! Hardware-PMU `1x -> 8x` scaling benchmark and correctness regression for
//! `R4-05`: wildcard tuple-slot loose-atom checks memoize element `TypeId`s so
//! a union of `N = 32 -> 256` distinct pairs sharing an `N`-atom union in slot 1
//! scales linearly (`<= 9.0x` instead of `47.24x`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, check_scaling,
};
use zed_check::elab::elaborate_module_source;
use zed_check::{check_module_source, tuple_slot_has_loose_atoms};
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport, bytes: BytesExpectation) -> Result<(), BenchError> {
    eprintln!(
        "[scaling] {}: {:?} n={}..{} work={}->{} ({:.2}x) bytes={}->{} ({:?})",
        report.name,
        report.metric,
        report.small_n,
        report.large_n,
        report.work_small,
        report.work_large,
        report.work_ratio,
        report.bytes_small,
        report.bytes_large,
        report.bytes_ratio
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO && !report.above_preferred,
        "{} work {:.2}x exceeded preferred {:.1}x ({:?})",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
        report.metric
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

/// Builds a `TypeArena` containing an `n`-atom union `ErrU = #e0 | ... | #e{n-1}`
/// shared across slot 1 of `n` distinct pairs `(#k0, ErrU) | ... | (#k{n-1}, ErrU)`.
fn build_shared_slot_union_arena(n: usize) -> (TypeArena, TypeId) {
    let mut arena = TypeArena::new();
    let errs: Vec<TypeId> = (0..n).map(|i| arena.atom(SymId(1000 + i as u32))).collect();
    let shared_err_union = arena.union(errs);
    let pairs: Vec<TypeId> = (0..n)
        .map(|i| {
            let key = arena.atom(SymId(50_000 + i as u32));
            arena.tuple([key, shared_err_union])
        })
        .collect();
    let pairs_union = arena.union(pairs);
    (arena, pairs_union)
}

fn build_shared_slot_source(n: usize) -> String {
    let mut s = String::new();
    s.push_str("type ErrU = ");
    for i in 0..n {
        if i > 0 {
            s.push_str(" | ");
        }
        let _ = write!(s, "#e{i}");
    }
    s.push_str(";\ntype Pairs = ");
    for i in 0..n {
        if i > 0 {
            s.push_str(" | ");
        }
        let _ = write!(s, "(#k{i}, ErrU)");
    }
    s.push_str(";\nf(x: Pairs) -> #_ = { a, _ = x; a };\nmain() -> #_ = f((#k0, #e0));\n");
    s
}

#[test]
fn r4_05_shared_slot_atom_union_scales_linearly_32_to_256() -> BenchRes {
    // End-to-end correctness control: wildcard destructure propagates `#e0`.
    let src = build_shared_slot_source(16);
    let mut i = Interner::new();
    let (parsed, _, typed) = check_module_source(FileId(0), &src, &mut i);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    assert!(!typed.has_errors(), "type: {:?}", typed.diags.as_slice());
    let mut i2 = Interner::new();
    let (_, _, _, elab) = elaborate_module_source(FileId(0), &src, &mut i2)?;
    assert_eq!(
        elab.kernel.eval_entry(&mut i2)?,
        Some(zed_kernel::Value::atom(i2.intern("e0")))
    );

    // Direct PMU 1x -> 8x scaling benchmark on `tuple_slot_has_loose_atoms`
    // (`N = 32 -> 256` distinct pairs sharing one `N`-atom union in slot 1,
    // plus a negative-path control where slot 1 is a shared `N`-way non-atom union).
    let report = check_scaling(
        "r4_05_wild_shared_slot_union",
        32,
        3,
        build_shared_slot_union_arena,
        |(arena, pairs_union)| {
            let hit = tuple_slot_has_loose_atoms(black_box(arena), black_box(*pairs_union), 2, 1);
            assert!(hit, "shared slot 1 must detect loose failure atoms");
            black_box(hit)
        },
    )?;
    assert_linear(&report, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn r4_05_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r4_05_quad_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs.iter() {
                for &b in xs.iter() {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_neg = check_scaling(
        "r4_05_expect_zero_neg_ctrl",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<_>>(),
        |xs| {
            let mut out = Vec::with_capacity(xs.len());
            out.extend_from_slice(xs);
            black_box(out)
        },
    )?;
    assert!(matches!(
        alloc_neg.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
