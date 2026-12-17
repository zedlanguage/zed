//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! `completion_dot.rs`, `completion.rs`, and `member_spans.rs`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test`).
//!
//! Covers:
//! 1. `O(N)` struct-field dot completion (`16 -> 128` fields);
//! 2. `O(A + U + D)` upstream-import completion (`4 -> 32` upstream units + aliases,
//!    verifying the quadratic `O(A * U + U * S)` fix in `completion_dot.rs`);
//! 3. `O(log M)` zero-allocation member-span lookup (`64 -> 512` spans, `0 -> 0 B`);
//! 4. `O(N log N)` scope completion ranking & dedup (`16 -> 128` symbols);
//! 5. Three fail-closed negative controls (`WorkLimitExceeded`,
//!    `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_driver::lsp_session::{SpanFactEntry, SpanLookupIndex};
use zed_driver::{LspSessionConfig, LspWorkspaceSession};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r10_lsp_completion_pmu] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport, min_ratio: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio })?;
    assert!(
        rep.work_ratio < HARD_LIMIT_RATIO,
        "{} work {:.2}x >= {HARD_LIMIT_RATIO:.1}x",
        rep.name,
        rep.work_ratio
    );
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", rep.name))?;
    assert!(
        br < HARD_LIMIT_RATIO,
        "{} bytes {:.2}x >= {HARD_LIMIT_RATIO:.1}x",
        rep.name,
        br
    );
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name,
            rep.work_ratio
        );
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > {PREFERRED_RATIO:.1}x",
            rep.name,
            br
        );
    }
    Ok(())
}

fn make_session() -> LspWorkspaceSession {
    LspWorkspaceSession::new(LspSessionConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..LspSessionConfig::default()
    })
}

fn build_record_session(n_fields: usize) -> (LspWorkspaceSession, usize, usize, usize) {
    let mut src = String::from("struct BigRec {\n");
    for i in 0..n_fields {
        let _ = writeln!(src, "  f{i:03}: int,");
    }
    src.push_str("}\nprobe(r: BigRec) -> int = r.f000;\n");
    let mut sess = make_session();
    let _ = sess.open_unit("mem://pmu/rec.zed", &src, &[]);
    let line = n_fields + 2;
    let col = "probe(r: BigRec) -> int = r.".len();
    (sess, line, col, n_fields)
}

#[test]
fn pmu_dot_completion_record_fields_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "dot_completion_record_fields_16_to_128",
        16,
        128,
        build_record_session,
        |(sess, ln, col, n)| {
            let items = sess.complete("mem://pmu/rec.zed", *ln, *col);
            assert!(items.len() >= *n);
            black_box(items.len());
        },
    )?;
    assert_linear(&rep, 2.0)
}

fn build_upstream_session(n_units: usize) -> (LspWorkspaceSession, usize, usize, usize) {
    let mut sess = make_session();
    let mut dep_uris = Vec::with_capacity(n_units);
    let mut user_src = String::new();
    for i in 0..n_units {
        let uri = format!("mem://pmu/up_{i:02}.zed");
        let src = format!("pub_fn_{i:02}(x: int) -> int = x + {i};\npub_val_{i:02} = {i};\n");
        let _ = sess.open_unit(&uri, &src, &[]);
        dep_uris.push(uri);
        let _ = writeln!(user_src, "import up_{i:02} as u{i:02};");
        let _ = writeln!(
            user_src,
            "import up_{i:02}.{{ pub_fn_{i:02}, pub_val_{i:02} }};"
        );
    }
    user_src.push_str("run(a: int) -> int = pub_fn_00(a);\n");
    let dep_refs: Vec<&str> = dep_uris.iter().map(String::as_str).collect();
    let _ = sess.open_unit("mem://pmu/consumer.zed", &user_src, &dep_refs);
    let line = n_units * 2;
    let col = "run(a: int) -> int = pub_".len();
    (sess, line, col, n_units)
}

#[test]
fn pmu_upstream_import_completion_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "upstream_import_completion_4_to_32_units",
        4,
        32,
        build_upstream_session,
        |(sess, ln, col, n)| {
            let items = sess.complete("mem://pmu/consumer.zed", *ln, *col);
            assert!(items.len() >= *n);
            black_box(items.len());
        },
    )?;
    assert_linear(&rep, 2.0)
}

fn gen_member_span_entries(n: usize) -> Vec<SpanFactEntry> {
    (0..n)
        .map(|i| {
            let start = (i as u32) * 16;
            SpanFactEntry {
                start_byte: start,
                end_byte: start + 12,
                line: i,
                col: 2,
                name: format!("m_{i:04}"),
                kind: "field",
                inferred_type: Some("int".to_owned()),
                failure_atoms: Vec::new(),
                def_line: i,
                def_col: 2,
                def_start_byte: start,
                def_end_byte: start + 12,
                is_def: false,
                foreign_abi: None,
            }
        })
        .collect()
}

#[test]
fn pmu_member_span_lookup_scales_ologn_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "member_span_lookup_ologn_64_to_512",
        64,
        512,
        |n| {
            let idx = SpanLookupIndex::build(gen_member_span_entries(n));
            let queries: Vec<u32> = (0..256).map(|q| ((q * 37) % n) as u32 * 16 + 4).collect();
            (idx, queries)
        },
        |(idx, queries)| {
            let mut hits = 0usize;
            for &off in queries {
                if idx.lookup(off).is_some() {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    log_report(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
    Ok(())
}

fn build_ranking_session(n_fns: usize) -> (LspWorkspaceSession, usize, usize, usize) {
    let mut src = String::new();
    for i in 0..n_fns {
        let _ = writeln!(src, "fn_item_{i:03}() -> int = {i};");
    }
    src.push_str("target_hole() -> int { ? }\n");
    let mut sess = make_session();
    let _ = sess.open_unit("mem://pmu/rank.zed", &src, &[]);
    let line = n_fns;
    let col = "target_hole() -> int { ".len();
    (sess, line, col, n_fns)
}

#[test]
fn pmu_completion_ranking_and_dedup_scales_nlogn() -> TestRes {
    let rep = check_scaling(
        "completion_ranking_and_dedup_16_to_128",
        16,
        128,
        build_ranking_session,
        |(sess, ln, col, n)| {
            let items = sess.complete("mem://pmu/rank.zed", *ln, *col);
            assert!(items.len() >= *n);
            black_box(items.len());
        },
    )?;
    assert_linear(&rep, 2.0)
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic O(N^2) workload must trip WorkLimitExceeded on 1x -> 8x (~64x work).
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_closed",
        64,
        512,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // 2. Hidden heap allocation under ExpectZero must trip UnexpectedAllocation.
    let alloc = check_scaling(
        "neg_ctrl_hidden_alloc_fails_closed",
        32,
        256,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Zero-allocation work under MustAllocate must trip UnexpectedZeroBytes.
    let zero = check_scaling(
        "neg_ctrl_zero_alloc_under_must_allocate",
        32,
        256,
        |n| n,
        |&n| {
            let mut s = 0usize;
            for i in 0..n {
                s = s.wrapping_add(i);
            }
            black_box(s);
        },
    )?;
    assert!(matches!(
        zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
