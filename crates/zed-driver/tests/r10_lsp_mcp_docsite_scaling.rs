//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! LSP span-index queries, LSP compilation/semantic tokens, Agent/MCP queries,
//! and Doc-Site HTML rendering (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test`).
//!
//! Covers:
//! 1. `O(log M)` zero-allocation `SpanLookupIndex::lookup` (`128 -> 1,024` spans,
//!    `BytesExpectation::ExpectZero`, `<= 2.0x` work & `0 -> 0 B`);
//! 2. `O(N)` LSP unit compilation + semantic token + span-index build (`16 -> 128`
//!    functions, `BytesExpectation::MustAllocate`, `<= 9.0x` preferred / `< 10.5x`);
//! 3. `O(N)` Agent/MCP `query_source` + JSON render (`16 -> 128` functions,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred / `< 10.5x`);
//! 4. `O(N)` Doc-Site static HTML build & `O(1)` `LinkIndex::lookup_exact`
//!    (`16 -> 128` / `32 -> 256` modules);
//! 5. Three fail-closed negative controls (`WorkLimitExceeded`,
//!    `UnexpectedAllocation`, `UnexpectedZeroBytes`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_driver::lsp_session::{SpanFactEntry, SpanLookupIndex};
use zed_driver::{
    DocModule, DocSiteConfig, DocWorkspace, LspSessionConfig, LspWorkspaceSession, QueryMode,
    build_doc_site_from_workspace, extract_doc_module_source, query_source, render_query,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

static SEQ: AtomicU64 = AtomicU64::new(0);

struct SiteBenchInput {
    ws: DocWorkspace,
    out_dir: PathBuf,
    cfg: DocSiteConfig,
}

impl Drop for SiteBenchInput {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.out_dir);
    }
}

fn tmp_dir(tag: &str) -> PathBuf {
    let n = SEQ.fetch_add(1, Ordering::Relaxed);
    let d = std::env::temp_dir().join(format!(
        "zed-r10-lsp-docsite-scale-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    let _ = fs::create_dir_all(&d);
    d
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r10_lsp_mcp_docsite_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn assert_linear(rep: &ScalingReport) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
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

fn gen_zed_functions(n: usize) -> String {
    let mut s = String::with_capacity(n * 48);
    for i in 0..n {
        let _ = writeln!(s, "f_{i:04}(x: int) -> int = x + {i};");
    }
    s
}

fn gen_span_entries(n: usize) -> Vec<SpanFactEntry> {
    let mut v = Vec::with_capacity(n);
    for i in 0..n {
        let s = (i as u32) * 16;
        v.push(SpanFactEntry {
            start_byte: s,
            end_byte: s + 8,
            line: i,
            col: 0,
            name: format!("sym_{i:04}"),
            kind: "function",
            inferred_type: Some("int -> int".to_owned()),
            failure_atoms: Vec::new(),
            def_line: i,
            def_col: 0,
            def_start_byte: s,
            def_end_byte: s + 8,
            is_def: true,
            foreign_abi: None,
        });
    }
    v
}

fn gen_doc_modules(n: usize) -> Vec<DocModule> {
    let mut mods = Vec::with_capacity(n);
    for i in 0..n {
        let mname = format!("mod_{i:04}");
        let src = format!(
            "//! Module `{mname}`.\n\n\
             /// Adds `{i}` to `x`.\n\
             add_{i:04}(x: int) -> int = x + {i};\n"
        );
        let cfg = DocSiteConfig {
            strict_links: false,
            ..DocSiteConfig::default()
        };
        if let Ok(m) =
            extract_doc_module_source("scale_pkg", &mname, &format!("{mname}.zed"), &src, cfg)
        {
            mods.push(m);
        }
    }
    mods
}

#[test]
fn pmu_lsp_span_lookup_is_sublinear_zero_alloc() -> TestRes {
    let rep = check_scaling(
        "lsp_span_lookup_ologm",
        128,
        1024,
        |n| {
            let idx = SpanLookupIndex::build(gen_span_entries(n));
            let queries: Vec<u32> = (0..256).map(|q| ((q * 37) % n) as u32 * 16 + 2).collect();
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

#[test]
fn pmu_lsp_open_unit_and_semantic_tokens_scale_linearly() -> TestRes {
    let rep = check_scaling(
        "lsp_open_and_semantic_tokens",
        16,
        128,
        gen_zed_functions,
        |src| {
            let mut session = LspWorkspaceSession::new(LspSessionConfig::default());
            if let Ok(r) = session.open_unit("file:///scale_lsp.zed", src, &[]) {
                let toks = session.semantic_tokens("file:///scale_lsp.zed");
                black_box((r.units_recompiled, toks.len()));
            }
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn pmu_agent_mcp_query_source_scales_linearly() -> TestRes {
    let rep = check_scaling(
        "agent_mcp_query_source",
        16,
        128,
        gen_zed_functions,
        |src| {
            if let Ok(out) = query_source("scale_mcp.zed", src, &QueryMode::Duplicates) {
                let json = render_query(&out, true);
                black_box(json.len());
            }
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn pmu_doc_site_render_scales_linearly_and_link_lookup_is_o1_zero_alloc() -> TestRes {
    let render_rep = check_scaling(
        "doc_site_static_html_render",
        16,
        128,
        |n| SiteBenchInput {
            ws: DocWorkspace::from_modules(gen_doc_modules(n)),
            out_dir: tmp_dir("render"),
            cfg: DocSiteConfig {
                strict_links: false,
                ..DocSiteConfig::default()
            },
        },
        |inp| {
            if let Ok(r) = build_doc_site_from_workspace(&inp.ws, &inp.out_dir, inp.cfg) {
                black_box(r.files_written.len());
            }
        },
    )?;
    assert_linear(&render_rep)?;

    let lookup_rep = check_scaling(
        "doc_site_link_lookup_o1",
        32,
        256,
        |n| {
            let ws = DocWorkspace::from_modules(gen_doc_modules(n));
            let keys: Vec<String> = (0..128)
                .map(|q| {
                    let i = (q * 19) % n;
                    format!("mod_{i:04}.add_{i:04}")
                })
                .collect();
            (ws, keys)
        },
        |(ws, keys)| {
            let mut hits = 0usize;
            for k in keys {
                if ws.index.lookup_exact(k).is_some() {
                    hits += 1;
                }
            }
            black_box(hits);
        },
    )?;
    log_report(&lookup_rep);
    lookup_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    lookup_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic O(N^2) must fail WorkLimitExceeded.
    let quad = check_scaling(
        "neg_quadratic",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Allocating under ExpectZero must fail UnexpectedAllocation.
    let alloc = check_scaling(
        "neg_unexpected_alloc",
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

    // 3. Zero allocation under MustAllocate must fail UnexpectedZeroBytes.
    let zero = check_scaling(
        "neg_unexpected_zero",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                acc = acc.wrapping_add(i);
            }
            black_box(acc);
        },
    )?;
    assert!(matches!(
        zero.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
