//! 1x-vs-8x `O(n log n)` scaling benchmarks for `zed-span`.
//!
//! Benchmarks execute sequentially in a single test entrypoint so the global
//! [`CountingAllocator`] measures exact per-benchmark heap allocations with
//! zero cross-thread interference.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, check_scaling};
use zed_span::{BytePos, LineIndex, SourceMap, Span};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn make_ascii_source(lines: usize) -> String {
    let mut out = String::with_capacity(lines * 28);
    for i in 0..lines {
        let _ = writeln!(out, "let var_{i:06} = {i} + 1;");
    }
    out
}

fn make_utf8_source(lines: usize) -> String {
    let mut out = String::with_capacity(lines * 36);
    for i in 0..lines {
        let _ = writeln!(out, "let α_{i:06} = \"λ_{i}\" + 1;");
    }
    out
}

#[test]
fn zed_span_scaling_suite() {
    // 1. LineIndex::new build on ASCII source (O(n) time and bytes).
    let build_ascii = check_scaling(
        "line_index_build_ascii",
        4_096,
        3,
        make_ascii_source,
        |src| {
            let idx = LineIndex::new(src);
            black_box(idx.line_count());
        },
    )
    .expect("line_index_build_ascii must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        build_ascii.name, build_ascii.metric, build_ascii.work_ratio, build_ascii.bytes_ratio
    );
    assert!(
        !build_ascii.above_preferred && build_ascii.work_ratio <= PREFERRED_RATIO,
        "build_ascii exceeded 9.0x preferred target: {build_ascii:?}"
    );
    assert!(
        build_ascii
            .bytes_ratio
            .is_some_and(|r| r <= PREFERRED_RATIO)
    );

    // 2. LineIndex::new build on multi-byte UTF-8 source (O(n) time and bytes).
    let build_utf8 = check_scaling("line_index_build_utf8", 4_096, 3, make_utf8_source, |src| {
        let idx = LineIndex::new(src);
        black_box(idx.line_count());
    })
    .expect("line_index_build_utf8 must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        build_utf8.name, build_utf8.metric, build_utf8.work_ratio, build_utf8.bytes_ratio
    );
    assert!(
        !build_utf8.above_preferred && build_utf8.work_ratio <= PREFERRED_RATIO,
        "build_utf8 exceeded 9.0x preferred target: {build_utf8:?}"
    );
    assert!(build_utf8.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));

    // 3. Batch O(1) line_col lookups on ASCII source (0 bytes allocated).
    let lookup_ascii = check_scaling(
        "line_index_lookup_ascii",
        8_192,
        3,
        |n| {
            let src = make_ascii_source(n);
            let len = src.len();
            let idx = LineIndex::new(&src);
            let queries: Vec<BytePos> = (0..n)
                .map(|i| BytePos(((i.wrapping_mul(1_047_293)) % len.max(1)) as u32))
                .collect();
            (idx, queries)
        },
        |(idx, queries)| {
            let mut acc = 0u64;
            for &pos in queries {
                let lc = idx.line_col(pos);
                acc = acc
                    .wrapping_add(u64::from(lc.line))
                    .wrapping_add(u64::from(lc.col));
            }
            black_box(acc);
        },
    )
    .expect("line_index_lookup_ascii must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        lookup_ascii.name, lookup_ascii.metric, lookup_ascii.work_ratio, lookup_ascii.bytes_ratio
    );
    assert!(
        !lookup_ascii.above_preferred && lookup_ascii.work_ratio <= PREFERRED_RATIO,
        "lookup_ascii exceeded 9.0x preferred target: {lookup_ascii:?}"
    );
    assert_eq!(lookup_ascii.bytes_ratio, None);

    // 4. Batch O(1) line_col lookups on UTF-8 source (0 bytes allocated).
    let lookup_utf8 = check_scaling(
        "line_index_lookup_utf8",
        8_192,
        3,
        |n| {
            let src = make_utf8_source(n);
            let len = src.len();
            let idx = LineIndex::new(&src);
            let queries: Vec<BytePos> = (0..n)
                .map(|i| BytePos(((i.wrapping_mul(1_047_293)) % len.max(1)) as u32))
                .collect();
            (idx, queries)
        },
        |(idx, queries)| {
            let mut acc = 0u64;
            for &pos in queries {
                let lc = idx.line_col(pos);
                acc = acc
                    .wrapping_add(u64::from(lc.line))
                    .wrapping_add(u64::from(lc.col));
            }
            black_box(acc);
        },
    )
    .expect("line_index_lookup_utf8 must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        lookup_utf8.name, lookup_utf8.metric, lookup_utf8.work_ratio, lookup_utf8.bytes_ratio
    );
    assert!(
        !lookup_utf8.above_preferred && lookup_utf8.work_ratio <= PREFERRED_RATIO,
        "lookup_utf8 exceeded 9.0x preferred target: {lookup_utf8:?}"
    );
    assert_eq!(lookup_utf8.bytes_ratio, None);

    // 5. SourceMap batch ingest + O(1) slice/line_text lookup (O(n) time and bytes).
    let sm_report = check_scaling(
        "source_map_ingest_and_slice",
        1_024,
        3,
        |n| {
            (0..n)
                .map(|i| (format!("unit_{i:05}.zed"), format!("x_{i} = {i} + 1;\n")))
                .collect::<Vec<_>>()
        },
        |files| {
            let mut map = SourceMap::new();
            let mut total = 0usize;
            for (name, body) in files {
                let id = map.add_file(name.as_str(), body.as_str()).expect("valid");
                let span = Span::new(id, BytePos(0), BytePos(4));
                total += map.slice_clamped(span).len();
                total += map.line_text(id, 1).map_or(0, str::len);
            }
            black_box(total);
        },
    )
    .expect("source_map_ingest_and_slice must scale within < 10.5x");
    println!(
        "SCALE {} ({:?}): work={:.2}x bytes={:?}",
        sm_report.name, sm_report.metric, sm_report.work_ratio, sm_report.bytes_ratio
    );
    assert!(
        !sm_report.above_preferred && sm_report.work_ratio <= PREFERRED_RATIO,
        "source_map_ingest_and_slice exceeded 9.0x preferred target: {sm_report:?}"
    );
    assert!(sm_report.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO));
}
