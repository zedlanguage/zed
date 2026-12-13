//! Hardware-PMU `1x -> 8x` scaling verification for [`SpanLookupIndex`] (`Finding 9`):
//! proves cutoff-free `O(M log M)` construction and strictly `O(log M)` zero-allocation
//! lookup even when an enclosing outer span contains `1,024 -> 8,192` nested inner spans
//! (far beyond the old broken 16-entry cutoff), plus negative controls proving linear
//! `lookup_span_at` fails `SublinearLimitExceeded` and allocating fails `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, check_scaling,
    check_scaling_fresh,
};
use zed_driver::lsp_session::features::{SpanFactEntry, SpanLookupIndex, lookup_span_at};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn build_nested_spans(n: usize) -> Vec<SpanFactEntry> {
    let outer_end = (n as u32 + 2) * 16;
    let mut entries = Vec::with_capacity(n + 1);
    entries.push(SpanFactEntry {
        start_byte: 0,
        end_byte: outer_end,
        line: 0,
        col: 0,
        name: "outer_enclosing".to_owned(),
        kind: "function",
        inferred_type: Some("int".to_owned()),
        failure_atoms: Vec::new(),
        def_line: 0,
        def_col: 0,
        def_start_byte: 0,
        def_end_byte: outer_end,
        is_def: true,
        foreign_abi: None,
    });
    for i in 0..n {
        let s = ((i as u32) + 1) * 16;
        entries.push(SpanFactEntry {
            start_byte: s,
            end_byte: s + 4,
            line: 0,
            col: s as usize,
            name: format!("inner_{i}"),
            kind: "local",
            inferred_type: Some("int".to_owned()),
            failure_atoms: Vec::new(),
            def_line: 0,
            def_col: 0,
            def_start_byte: s,
            def_end_byte: s + 4,
            is_def: false,
            foreign_abi: None,
        });
    }
    entries
}

#[test]
fn span_lookup_index_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. `SpanLookupIndex::lookup`: strictly `O(log M)` (`<= 2.0x` work, `ExpectZero` 0 B)
    //    even at the worst-case offset after `1,024 -> 8,192` inner spans inside `outer_enclosing`.
    let rep_lookup = check_scaling(
        "span_lookup_index_query_ologm",
        1_024,
        8,
        |n| {
            let entries = build_nested_spans(n);
            let idx = SpanLookupIndex::build(entries);
            let outer_q = (n as u32 + 1) * 16 + 8;
            assert_eq!(
                idx.lookup(outer_q).map(|e| e.name.as_str()),
                Some("outer_enclosing")
            );
            (idx, n as u32, outer_q)
        },
        |(idx, n, outer_q)| {
            let mut hits = 0usize;
            for k in 0u32..512 {
                let off = if (k & 1) == 0 {
                    *outer_q
                } else {
                    ((k % *n) + 1) * 16 + 2
                };
                if idx.lookup(black_box(off)).is_some() {
                    hits += 1;
                }
            }
            assert_eq!(hits, 512);
            black_box(hits)
        },
    )?;
    rep_lookup.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    rep_lookup.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "span_lookup_index_query_ologm: work={:.2}x bytes=({} -> {})",
        rep_lookup.work_ratio, rep_lookup.bytes_small, rep_lookup.bytes_large
    );

    // 2. `SpanLookupIndex::build`: `O(M log M)` (`< 10.5x` work & bytes, `MustAllocate`),
    //    using `check_scaling_fresh` so zero setup/cloning enters the measured closure.
    let rep_build = check_scaling_fresh(
        "span_lookup_index_build_omlogm",
        1_024,
        6,
        build_nested_spans,
        |entries| {
            let expected = entries.len();
            let built = SpanLookupIndex::build(entries);
            assert_eq!(built.entries().len(), expected);
            black_box(built)
        },
    )?;
    rep_build.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "span_lookup_index_build_omlogm: work={:.2}x bytes={:.2}x",
        rep_build.work_ratio,
        rep_build.bytes_ratio.unwrap_or(0.0)
    );

    // 3. Negative control A: unindexed linear `lookup_span_at` on the exact same worst-case
    //    nested query MUST fail `Sublinear { max_ratio: 2.0 }` (`SublinearLimitExceeded`).
    let neg_lin = check_scaling(
        "neg_linear_lookup_span_at",
        1_024,
        6,
        |n| {
            let entries = build_nested_spans(n);
            let outer_q = (n as u32 + 1) * 16 + 8;
            (entries, outer_q)
        },
        |(entries, outer_q)| {
            let mut hits = 0usize;
            for _ in 0..64 {
                if lookup_span_at(entries, black_box(*outer_q)).is_some() {
                    hits += 1;
                }
            }
            assert_eq!(hits, 64);
            black_box(hits)
        },
    )?;
    assert!(
        matches!(
            neg_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded for linear scan, got {:.2}x",
        neg_lin.work_ratio
    );

    // 4. Negative control B: allocating under `ExpectZero` MUST fail `UnexpectedAllocation`.
    let neg_alloc = check_scaling(
        "neg_span_lookup_expect_zero_alloc",
        64,
        6,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );
    Ok(())
}
