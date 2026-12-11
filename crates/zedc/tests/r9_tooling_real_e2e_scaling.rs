//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for real `zedc` tooling
//! (`R9-01b/tooling-suite` + `R9-01c`):
//! 1. Linear `O(N)` scaling (`<= 9.0x` preferred, `< 10.5x` hard cap, `MustAllocate`)
//!    for `format_source_verified`, alpha-ZIR verdict-cache indexing, `zedc` doc
//!    extraction + cover probing, and 3-way semantic merge driver across `N -> 8N`.
//! 2. Constant `O(1)` `ExpectZero` (`<= 1.5x`, `0 -> 0 B`) in-memory verdict-cache
//!    hit path across `64 -> 512` cached entries + `O(1)` on-disk verdict lookup.
//! 3. Fail-closed negative controls proving `WorkLimitExceeded`,
//!    `UnexpectedAllocation`, and `SublinearLimitExceeded` all fail loudly.

#![forbid(unsafe_code)]

use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;

use anyhow::{Context, Result};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, keep,
};
use zed_driver::{CompiledUnit, SyntaxMode, compile_source, format_source_verified};
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::Interner;
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn gen_unformatted_source(fn_count: usize) -> String {
    let mut src = String::with_capacity(fn_count * 72);
    for i in 0..fn_count {
        let _ = writeln!(
            src,
            "f{i}(x:int)->int={{local v=if x>{i}{{x+1}}else{{x-1}};v}};"
        );
    }
    src
}

fn gen_documented_source(fn_count: usize) -> String {
    let mut src = String::with_capacity(fn_count * 96);
    for i in 0..fn_count {
        let _ = writeln!(
            src,
            "/// Computes branch {i}.\nf{i}(x: int) -> int = if x > {i} {{ x + 1 }} else {{ x - 1 }};"
        );
    }
    src
}

fn build_compiled_unit(fn_count: usize) -> Result<CompiledUnit> {
    let src = gen_documented_source(fn_count);
    Ok(compile_source(
        "scale_tooling.zed",
        &src,
        Default::default(),
    )?)
}

fn gen_three_way_merge_inputs(decl_count: usize) -> (String, String, String) {
    let mut base = String::with_capacity(decl_count * 48);
    let mut ours = String::with_capacity(decl_count * 52);
    let mut theirs = String::with_capacity(decl_count * 52);
    for i in 0..decl_count {
        let _ = writeln!(base, "fn_{i}(x: int) -> int = x+{i};");
        if i % 2 == 0 {
            let _ = writeln!(ours, "fn_{i}(x: int) -> int = x   +   {i};");
            let _ = writeln!(theirs, "fn_{i}(x: int) -> int = x + {};", i + 100);
        } else {
            let _ = writeln!(ours, "fn_{i}(x: int) -> int = x + {};", i + 50);
            let _ = writeln!(theirs, "fn_{i}(x: int) -> int = x+{i};");
        }
    }
    (base, ours, theirs)
}

fn build_verdict_mem_cache(entry_count: usize) -> (FastHashMap<Digest, u8>, Vec<Digest>) {
    let mut table = FastHashMap::default();
    table.reserve(entry_count);
    let mut probes = Vec::with_capacity(64);
    for i in 0..entry_count {
        let mut h = Hasher::new(Domain::Cert);
        h.write_str("zedc.tooling.verdict.hit.v1");
        h.write_u64(i as u64);
        let digest = h.finish();
        table.insert(digest, (i & 3) as u8);
        if i < 64 {
            probes.push(digest);
        }
    }
    (table, probes)
}

fn assert_linear_report(rep: &ScalingReport) -> Result<()> {
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {} ({:?})",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {PREFERRED_RATIO}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {br:.2}x exceeded preferred {PREFERRED_RATIO}x",
            rep.name
        );
    }
    Ok(())
}

#[test]
fn linear_tooling_pipelines_scale_within_preferred_budget() -> Result<()> {
    // 1. Real `format_source_verified` (Wadler-Lindig + reparse + AST-equality) across 32 -> 256 fns.
    let fmt_rep = check_scaling(
        "r9_real_format_source_verified_32_to_256",
        32,
        5,
        gen_unformatted_source,
        |src| {
            let out = format_source_verified("fmt_scale.zed", black_box(src))
                .expect("valid source formats cleanly");
            black_box(out.formatted.len())
        },
    )?;
    assert_linear_report(&fmt_rep)?;

    // 2. Real alpha-ZIR verdict-cache indexing across 32 -> 256 compiled functions.
    let verdict_rep = check_scaling(
        "r9_real_alpha_zir_verdict_index_32_to_256",
        32,
        5,
        |n| build_compiled_unit(n).expect("valid scaling unit"),
        |unit| {
            let idx = zedc::bench_verdict_index(black_box(unit)).expect("verdict index succeeds");
            black_box(idx)
        },
    )?;
    assert_linear_report(&verdict_rep)?;

    // 3. Real `zedc` doc-item extraction + cover probe instrumentation across 32 -> 256 functions.
    let doc_rep = check_scaling(
        "r9_real_doc_extract_32_to_256",
        32,
        5,
        |n| {
            let src = gen_documented_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::Legacy);
            (src, parsed, interner)
        },
        |(src, parsed, interner)| {
            let count = zedc::bench_a9_collect_public_doc_items(
                black_box(src),
                &parsed.arena,
                &parsed.top_decls,
                interner,
            );
            black_box(count)
        },
    )?;
    assert_linear_report(&doc_rep)?;

    let cover_rep = check_scaling(
        "r9_real_cover_probes_32_to_256",
        32,
        5,
        |n| build_compiled_unit(n).expect("valid cover unit"),
        |unit| {
            let sites = zedc::bench_cover_probes(black_box(unit)).expect("cover probes succeed");
            black_box(sites)
        },
    )?;
    assert_linear_report(&cover_rep)?;

    // 4. Real 3-way semantic merge driver (with formatting noise) across 32 -> 256 decls.
    let merge_rep = check_scaling(
        "r9_real_merge_three_way_32_to_256",
        32,
        5,
        gen_three_way_merge_inputs,
        |(base, ours, theirs)| {
            let merged = zedc::bench_a9_merge_three_way(
                black_box(base),
                black_box(ours),
                black_box(theirs),
                SyntaxMode::DotAssign,
            );
            black_box(merged)
        },
    )?;
    assert_linear_report(&merge_rep)?;
    Ok(())
}

#[test]
fn verdict_cache_o1_memory_and_disk_hits_scale_sublinearly() -> Result<()> {
    // 1. O(1) zero-allocation in-memory verdict-cache hit across 64 -> 512 entries.
    let mem_rep = check_scaling(
        "r9_real_verdict_mem_hit_64_to_512",
        64,
        7,
        build_verdict_mem_cache,
        |(table, probes)| {
            let mut acc = 0u64;
            for key in probes {
                if let Some(&v) = table.get(black_box(key)) {
                    acc = acc.wrapping_add(u64::from(v));
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {}",
        mem_rep.name,
        mem_rep.work_ratio,
        mem_rep.work_small,
        mem_rep.work_large,
        mem_rep.metric,
        mem_rep.bytes_small,
        mem_rep.bytes_large
    );
    mem_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    mem_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2. O(1) on-disk verdict lookup across 32 -> 256 persisted files.
    let dir: PathBuf =
        std::env::temp_dir().join(format!("zedc-real-e2e-verdict-pmu-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let disk_res = check_scaling(
        "r9_real_verdict_disk_hit_32_to_256",
        32,
        7,
        |n| {
            zedc::bench_verdict_lookup(dir.join(format!("s{n:04}")), n)
                .context("setup on-disk verdict cache")
                .expect("verdict disk setup")
        },
        |lookup| black_box(lookup().expect("cached disk hit")),
    );
    let _ = fs::remove_dir_all(&dir);
    let disk_rep = disk_res?;
    eprintln!(
        "[{}] work={:.2}x ({} -> {} {:?}), bytes={} -> {}",
        disk_rep.name,
        disk_rep.work_ratio,
        disk_rep.work_small,
        disk_rep.work_large,
        disk_rep.metric,
        disk_rep.bytes_small,
        disk_rep.bytes_large
    );
    assert_eq!(disk_rep.bytes_small, disk_rep.bytes_large);
    disk_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn scaling_negative_controls_fail_closed() -> Result<()> {
    // Control 1: Quadratic O(N^2) loop with `black_box` MUST fail `WorkLimitExceeded`.
    let quad = check_scaling(
        "r9_real_neg_quadratic",
        64,
        4,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..n {
                for j in 0..n {
                    sum = sum.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    // Control 2: Heap allocation under `ExpectZero` MUST fail `UnexpectedAllocation`.
    let alloc = check_scaling(
        "r9_real_neg_expect_zero",
        64,
        4,
        |n| n,
        |&n| {
            let mut buf = Vec::with_capacity(n);
            for i in 0..n {
                buf.push(black_box(i as u64));
            }
            keep(&buf);
            black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // Control 3: Linear O(N) loop checked against `Sublinear { max_ratio: 1.5 }` MUST fail `SublinearLimitExceeded`.
    let lin = check_scaling(
        "r9_real_neg_sublinear",
        1024,
        4,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                acc = acc.wrapping_add(black_box(i as u64).wrapping_mul(31));
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded, got {lin:?}"
    );
    Ok(())
}
