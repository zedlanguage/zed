//! Dedicated hardware-PMU `1x -> 8x` scaling benchmarks and negative controls
//! for `BF-4-CHK` (`S4-22` multi-tag `else` shared thunk lowering & `R3-N02`
//! single-buffer multi-hole `Expr::StringInterp` checking).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, allocated_bytes, check_scaling, check_scaling_fresh,
};
use zed_check::check_unit;
use zed_check::elab::lower_unit_to_zir;
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(report: &ScalingReport) -> TestRes {
    eprintln!(
        "[bf4_scale] {}: work={:.2}x ({} -> {}), bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(
        !report.above_preferred,
        "{} exceeded preferred {:.1}x ratio",
        report.name, PREFERRED_RATIO
    );
    Ok(())
}

struct PreparedCheck {
    source: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn prepare_check(source: String) -> PreparedCheck {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &source, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let prelude = PreludeConfig::standard(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    PreparedCheck {
        source,
        parsed,
        resolved,
        interner,
    }
}

struct PreparedElab {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
    n: usize,
}

fn build_multi_tag_else_src(n: usize, with_payload: bool) -> String {
    let mut src = String::with_capacity(n * 32 + 256);
    src.push_str("handle_many(val: int");
    for i in 0..n {
        if with_payload {
            let _ = write!(src, " | #e{i}(int)");
        } else {
            let _ = write!(src, " | #e{i}");
        }
    }
    src.push_str(", x: int) -> int = val else (");
    for i in 0..n {
        if i > 0 {
            src.push_str(" | ");
        }
        if with_payload {
            let _ = write!(src, "#e{i}(v)");
        } else {
            let _ = write!(src, "#e{i}");
        }
    }
    src.push_str(") -> ");
    if with_payload {
        src.push('v');
    } else {
        src.push('x');
    }
    // `O(n)` handler body: duplicating this `n` times produces `Theta(n^2)` ZIR nodes!
    for i in 0..n {
        let _ = write!(src, " + {}", (i % 7) + 1);
    }
    src.push_str(";\n");
    src
}

fn prepare_multi_tag_else(n: usize, with_payload: bool) -> PreparedElab {
    let src = build_multi_tag_else_src(n, with_payload);
    let mut prep = prepare_check(src);
    let typed = check_unit(
        &prep.parsed.arena,
        &prep.parsed.top_decls,
        &prep.resolved,
        &mut prep.interner,
        Some(&prep.source),
    );
    assert!(
        !typed.has_errors(),
        "multi-tag else check errors: {:?}",
        typed.diags.as_slice()
    );
    PreparedElab {
        parsed: prep.parsed,
        resolved: prep.resolved,
        typed,
        interner: prep.interner,
        n,
    }
}

#[test]
fn s4_22_and_r3_n02_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. `S4-22` bare multi-tag `else (#e0 | ... | #e{n-1}) -> O(n)_body` (`32 -> 256`).
    let bare_else_rep = check_scaling_fresh(
        "s4_22_multi_tag_else_bare_lower_32_to_256",
        32,
        3,
        |n| prepare_multi_tag_else(n, false),
        |fx| {
            let (module, fids) = lower_unit_to_zir(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &fx.typed,
                &fx.interner,
            )
            .expect("lower_unit_to_zir succeeds");
            // With shared handler thunk, total ZIR nodes scale O(n) (~8n), never O(n^2).
            assert!(
                module.nodes.len() <= fx.n * 24 + 64,
                "multi-tag else duplicated handler body: nodes={} for n={}",
                module.nodes.len(),
                fx.n
            );
            black_box((fx, module, fids))
        },
    )
    .map_err(|e| format!("s4_22 bare else scaling failed: {e:?}"))?;
    assert_linear(&bare_else_rep)?;

    // 2. `S4-22` payload-binding multi-tag `else (#e0(v) | ... | #e{n-1}(v)) -> O(n)_body(v)` (`32 -> 256`).
    let payload_else_rep = check_scaling_fresh(
        "s4_22_multi_tag_else_payload_lower_32_to_256",
        32,
        3,
        |n| prepare_multi_tag_else(n, true),
        |fx| {
            let (module, fids) = lower_unit_to_zir(
                &fx.parsed.arena,
                &fx.parsed.top_decls,
                &fx.resolved,
                &fx.typed,
                &fx.interner,
            )
            .expect("lower_unit_to_zir succeeds");
            assert!(
                module.nodes.len() <= fx.n * 28 + 64,
                "payload multi-tag else duplicated handler body: nodes={} for n={}",
                module.nodes.len(),
                fx.n
            );
            black_box((fx, module, fids))
        },
    )
    .map_err(|e| format!("s4_22 payload else scaling failed: {e:?}"))?;
    assert_linear(&payload_else_rep)?;

    // 3. `R3-N02`: Wide single multi-hole `Expr::StringInterp` (`256 -> 2,048` holes).
    let build_wide_interp = |holes: usize| {
        let mut src = String::with_capacity(holes * 8 + 128);
        src.push_str("wide_interp(s: Utf8String) -> Utf8String = \"");
        for i in 0..holes {
            if i > 0 {
                src.push(':');
            }
            src.push_str("${s}");
        }
        src.push_str("\";\n");
        prepare_check(src)
    };
    let interp_rep = check_scaling_fresh(
        "r3_n02_wide_single_string_interp_256_to_2048_holes",
        256,
        3,
        build_wide_interp,
        |mut prep| {
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut prep.interner,
                Some(&prep.source),
            );
            assert!(!typed.has_errors());
            black_box((prep, typed))
        },
    )
    .map_err(|e| format!("r3_n02 wide string interp scaling failed: {e:?}"))?;
    assert_linear(&interp_rep)?;

    // Exact per-hole byte budget check on `N = 4,096` holes so restoring a duplicate
    // `holes.clone()` buffer (`+16,384` B) is immediately detected alongside PMU scaling.
    let mut wide_small = build_wide_interp(512);
    let b0 = allocated_bytes();
    let t_small = check_unit(
        &wide_small.parsed.arena,
        &wide_small.parsed.top_decls,
        &wide_small.resolved,
        &mut wide_small.interner,
        Some(&wide_small.source),
    );
    let bytes_512 = allocated_bytes().saturating_sub(b0);
    assert!(!t_small.has_errors());
    let mut wide_large = build_wide_interp(4_096);
    let b1 = allocated_bytes();
    let t_large = check_unit(
        &wide_large.parsed.arena,
        &wide_large.parsed.top_decls,
        &wide_large.resolved,
        &mut wide_large.interner,
        Some(&wide_large.source),
    );
    let bytes_4096 = allocated_bytes().saturating_sub(b1);
    assert!(!t_large.has_errors());
    let delta_per_hole = (bytes_4096.saturating_sub(bytes_512)) as f64 / (4_096.0 - 512.0);
    eprintln!(
        "[bf4_scale] r3_n02_interp_bytes_per_hole: bytes_512={bytes_512}, bytes_4096={bytes_4096}, delta/hole={delta_per_hole:.1} B"
    );
    assert!(
        bytes_4096 as f64 / (bytes_512 as f64) <= PREFERRED_RATIO,
        "string interp byte scaling exceeded preferred ratio"
    );
    assert!(
        delta_per_hole <= 2106.0,
        "per-hole allocation {delta_per_hole:.1} B exceeded single-buffer ceiling (2106.0 B); duplicate holes.clone() regression?"
    );
    black_box((t_small, t_large));

    // 4. Negative controls proving the harness catches BOTH quadratic work and unexpected allocs.
    let quad_neg = check_scaling(
        "neg_ctrl_quadratic_bf4",
        128,
        2,
        |n| vec![3u64; n],
        |xs| {
            let mut sum = 0u64;
            for i in 0..xs.len() {
                for &v in xs {
                    sum = sum.wrapping_add(v.wrapping_mul(i as u64 + 1));
                }
            }
            black_box(sum)
        },
    );
    assert!(matches!(
        quad_neg,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_bf4",
        64,
        2,
        |n| n,
        |&n| black_box(vec![1u64; n]),
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
