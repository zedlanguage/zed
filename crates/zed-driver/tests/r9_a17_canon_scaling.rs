//! Hardware-PMU `1x -> 8x` scaling benchmark for `A17` WP-F (`P1-12`):
//! Measures `format_source_canonical` (including comment-anchor verification) on
//! `n * {1..8}` declarations containing comments inside types and at declaration level,
//! requiring `RetiredInstructions <= 9.0x` and `MustAllocate` bytes `<= 9.0x`,
//! plus a quadratic negative control (`> 10.5x`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_span::FileId;
use zed_syntax::{CanonicalFormatError, format_source_canonical};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

fn synth_type_comment_decls(n: usize) -> String {
    let mut out = String::with_capacity(n * 40);
    for i in 0..n {
        let _ = writeln!(out, "x_{i:04}: /* unit_{i} */ int = {i};");
    }
    out
}

fn synth_clean_comment_decls(n: usize) -> String {
    let mut out = String::with_capacity(n * 48);
    for i in 0..n {
        let _ = writeln!(out, "// note {i}\nf_{i:04}(a: int) -> int = a + {i};");
    }
    out
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_a17_canon_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.work_ratio < HARD_LIMIT_RATIO);
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > preferred {:.1}x",
            rep.name,
            rep.work_ratio,
            PREFERRED_RATIO
        );
        let br = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {br:.2}x > preferred {PREFERRED_RATIO:.1}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn canon_format_comment_anchors_scale_linearly_with_negative_control() -> BenchRes {
    let r_type = check_scaling(
        "r9_a17_canon_type_comment_64_to_512",
        64,
        5,
        synth_type_comment_decls,
        |src| {
            let len = match format_source_canonical(FileId(0), black_box(src)) {
                Ok(out) => out.formatted.len(),
                Err(CanonicalFormatError::CommentRelocated { formatted, .. }) => formatted.len(),
                Err(other) => {
                    assert!(other.to_string().is_empty(), "unexpected error: {other:?}");
                    0
                }
            };
            assert!(len > 0);
            black_box(len)
        },
    )?;
    assert_linear(&r_type)?;

    let r_ok = check_scaling(
        "r9_a17_canon_ok_comment_64_to_512",
        64,
        5,
        synth_clean_comment_decls,
        |src| {
            let res = format_source_canonical(FileId(0), black_box(src));
            assert!(res.is_ok(), "clean commented decls must pass anchor check");
            black_box(res.map_or(0, |o| o.formatted.len()))
        },
    )?;
    assert_linear(&r_ok)?;

    let neg = check_scaling(
        "neg_ctrl_quadratic_canon_a17",
        96,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(((i ^ j) & 15) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(neg, Err(BenchError::WorkLimitExceeded { .. })));
    Ok(())
}
