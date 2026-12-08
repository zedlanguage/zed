//! Hardware-PMU & heap-allocation `1x -> 8x` scaling verification suite for
//! the `ZedDoc` static documentation site compiler (`R9-04c`):
//!
//! 1. Multi-module static HTML documentation site build (`16 -> 128` modules,
//!    `BytesExpectation::MustAllocate`, linear `<= 9.0x`).
//! 2. Offline LaTeX-to-MathML rendering (`64 -> 512` equations,
//!    `BytesExpectation::MustAllocate`, linear `<= 9.0x`).
//! 3. CommonMark + Zed syntax highlighting (`64 -> 512` docs,
//!    `BytesExpectation::MustAllocate`, linear `<= 9.0x`).
//! 4. `O(1)` symbol cross-link index lookup (`32 -> 256` modules / 256 -> 2048
//!    symbols, `BytesExpectation::ExpectZero`, `<= 1.5x` work & `0 -> 0 B`).
//! 5. Three negative controls proving `WorkLimitExceeded`,
//!    `UnexpectedAllocation`, and `UnexpectedZeroBytes` all reject.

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
use zed_driver::{
    DocModule, DocSiteConfig, DocWorkspace, SyntaxMode, build_doc_site_from_workspace,
    extract_doc_module_source, highlight_zed_code, parse_commonmark, parse_inlines,
    render_latex_to_mathml,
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
        "zed-docsite-scale-{tag}-{}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&d);
    let _ = fs::create_dir_all(&d);
    d
}

fn log_report(rep: &ScalingReport) {
    eprintln!(
        "[r9_doc_site_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn gen_doc_modules(n: usize) -> Vec<DocModule> {
    let cfg = DocSiteConfig::default();
    let mut mods = Vec::with_capacity(n);
    for i in 0..n {
        let mname = format!("mod_{i:04}");
        let src = format!(
            "//! Module `{mname}` computing $f(x) = \\frac{{x^2 + {i}}}{{2}}$.\n\n\
             /// Record for `{mname}`.\n\
             struct Item{i} {{\n\
                 /// Primary value.\n\
                 val: int,\n\
             }}\n\
             /// Evaluates [x] with [Item{i}].\n\
             /// ## Params\n\
             /// - [x]: input scalar.\n\
             /// ## Examples\n\
             /// ```zed,no-run\n\
             /// compute_{i}(x: int) -> int = x + {i};\n\
             /// ```\n\
             compute_{i}(x: int) -> int = x + {i};\n"
        );
        if let Ok(m) = extract_doc_module_source("benchpkg", &mname, &mname, &src, cfg) {
            mods.push(m);
        }
    }
    mods
}

#[test]
fn doc_site_multi_module_build_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "doc_site_multi_module_build_16_to_128",
        16,
        3,
        |sz| SiteBenchInput {
            ws: DocWorkspace::from_modules(gen_doc_modules(sz)),
            out_dir: tmp_dir(&format!("build_{sz}")),
            cfg: DocSiteConfig::default(),
        },
        |inp| {
            let r = build_doc_site_from_workspace(&inp.ws, &inp.out_dir, inp.cfg);
            black_box(r.map(|b| b.files_written.len()).unwrap_or(0))
        },
    )?;
    assert_linear(&rep)
}

#[test]
fn doc_site_latex_and_markdown_1x_to_8x() -> TestRes {
    let latex_rep = check_scaling(
        "doc_site_latex_mathml_64_to_512",
        64,
        3,
        |sz| {
            let mut eq = String::with_capacity(sz * 48);
            for i in 0..sz {
                let _ = write!(eq, r"\frac{{x_{i}^2 + \alpha}}{{\sqrt{{{i} + 1}}}} + ");
            }
            eq
        },
        |eq| black_box(render_latex_to_mathml(eq, true).len()),
    )?;
    assert_linear(&latex_rep)?;

    let md_rep = check_scaling(
        "doc_site_commonmark_highlight_64_to_512",
        64,
        3,
        |sz| {
            let mut md = String::with_capacity(sz * 64);
            for i in 0..sz {
                let _ = writeln!(md, "## Sec {i}\nParagraph *em* `code` $x_{i} + 1$.\n");
            }
            md
        },
        |md| {
            let b = parse_commonmark(md);
            let h = highlight_zed_code(md, SyntaxMode::Legacy);
            black_box(b.len() + h.len())
        },
    )?;
    assert_linear(&md_rep)
}

#[test]
fn doc_site_link_lookup_o1_zero_alloc() -> TestRes {
    let o1_rep = check_scaling(
        "doc_site_link_lookup_o1_32_to_256",
        32,
        5,
        |sz| {
            let ws = DocWorkspace::from_modules(gen_doc_modules(sz));
            let keys: Vec<String> = (0..32).map(|i| format!("mod_{i:04}.compute_{i}")).collect();
            (ws, keys)
        },
        |(ws, keys)| {
            let mut hits = 0usize;
            for _ in 0..128 {
                for k in keys {
                    if ws.index.lookup_exact(k).is_some() {
                        hits += 1;
                    }
                }
            }
            black_box(hits)
        },
    )?;
    log_report(&o1_rep);
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    // Negative control 3: zero-alloc work on MustAllocate must be rejected.
    assert!(matches!(
        o1_rep.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}

#[test]
fn doc_site_scaling_negative_controls() -> TestRes {
    // Negative control 1: quadratic O(n^2) work must be rejected.
    let quad = check_scaling(
        "doc_site_neg_quadratic",
        64,
        3,
        |sz| sz as u64,
        |&n| {
            let mut acc = 0u64;
            for a in 0..n {
                for b in 0..n {
                    acc = acc.wrapping_add(black_box(a).wrapping_mul(black_box(b)));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // Negative control 2: unexpected allocation on ExpectZero must be rejected.
    let alloc_rep = check_scaling(
        "doc_site_neg_unexpected_alloc",
        16,
        3,
        |sz| sz,
        |&n| {
            let v: Vec<u8> = vec![1; n];
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

#[test]
fn doc_site_adversarial_unmatched_inlines_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "doc_site_adversarial_unmatched_inlines_256_to_2048",
        256,
        3,
        |sz| {
            let mut s = String::with_capacity(sz * 40);
            for i in 0..sz {
                let _ = write!(s, "[a]( [x *u{i} ```` {{@dir ");
            }
            s.push_str("\n}");
            for _ in 0..sz {
                s.push_str("{@x\n");
            }
            s.push('}');
            s
        },
        |s| black_box(parse_inlines(s).len()),
    )?;
    assert_linear(&rep)
}
