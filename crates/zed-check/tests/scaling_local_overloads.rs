//! Hardware-PMU `1x -> 8x` scaling regressions for block-local function
//! pre-pass registration, two-chain sibling-block UFCS resolution, and
//! single-pass forward-referencing local-function lowering (kernel + ZIR),
//! each paired with a quadratic negative control.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation,
    assert_bytes_ratio, assert_work_expectation, check_scaling, check_scaling_fresh,
};
use zed_check::check_unit;
use zed_check::elab::{lower_unit_to_kernel, lower_unit_to_zir};
use zed_intern::Interner;
use zed_resolve::{PreludeConfig, resolve_unit};
use zed_span::FileId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn make_distinct_local_fns_src(k: usize) -> String {
    let mut src = String::with_capacity(k * 44 + 64);
    src.push_str("main() -> int = {\n");
    for i in 0..k {
        let _ = writeln!(src, "    local f{i}(x: int) -> int = x + 1;");
    }
    src.push_str("    f0(0)");
    for i in 1..k {
        let _ = write!(src, " + f{i}({i})");
    }
    src.push_str("\n};\n");
    src
}

fn make_two_chain_sibling_ufcs_src(k: usize) -> String {
    let mut src = String::with_capacity(k * 128 + 128);
    for i in 0..k {
        let _ = writeln!(src, "type T{i} = #t{i};");
        let _ = writeln!(src, "T{i}.m() -> int = {i};");
    }
    src.push_str("main() -> int = {\n");
    for i in 0..k {
        let _ = writeln!(
            src,
            "    _ = {{ local m(flag: bool) -> int = if flag {{ {i} }} else {{ 0 }}; (#t{i}).m() + m(true) }};"
        );
    }
    src.push_str("    0\n};\n");
    src
}

fn make_forward_local_pairs_src(k: usize) -> String {
    let mut src = String::with_capacity(k * 110 + 96);
    src.push_str("main() -> int = {\n    local k = 1;\n");
    for i in 0..k {
        let _ = writeln!(src, "    local a{i}(x: int) -> int = b{i}(x) + k;");
        let _ = writeln!(src, "    local b{i}(x: int) -> int = x + k;");
        let _ = writeln!(src, "    _ = a{i}({i});");
    }
    src.push_str("    a0(0)\n};\n");
    src
}

fn assert_quadratic_negative_control(name: &'static str) {
    let neg = check_scaling(
        name,
        256,
        3,
        |k| k,
        |&k| {
            let mut acc = 0u64;
            for i in 0..k {
                for j in i..k {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(neg, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {neg:?}"
    );
}

#[test]
fn zed_check_distinct_local_fns_one_block_scaling_1x_8x() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "zed_check_distinct_local_fns_one_block",
        512,
        3,
        |k| {
            let src = make_distinct_local_fns_src(k);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let prelude = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
            let _ = interner.intern("divByZero");
            let _ = interner.intern("outOfBounds");
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((typed, src, parsed, resolved, interner))
        },
    )?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "work ratio {:.2}x exceeded preferred {:.1}x",
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "bytes ratio {:?} exceeded preferred {:.1}x",
        rep.bytes_ratio,
        PREFERRED_RATIO
    );
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    assert_work_expectation(&rep, WorkExpectation::Linear { min_ratio: 5.0 })?;
    eprintln!(
        "zed_check_distinct_local_fns_one_block: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {}) metric={:?}",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
    assert_quadratic_negative_control("zed_check_local_fns_quadratic_negative_control");
    Ok(())
}

#[test]
fn zed_check_two_chain_sibling_blocks_ufcs_scaling_1x_8x() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "zed_check_two_chain_sibling_blocks_ufcs",
        128,
        3,
        |k| {
            let src = make_two_chain_sibling_ufcs_src(k);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let prelude = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
            let _ = interner.intern("divByZero");
            let _ = interner.intern("outOfBounds");
            (src, parsed, resolved, interner)
        },
        |(src, parsed, resolved, mut interner)| {
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            black_box((typed, src, parsed, resolved, interner))
        },
    )?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "two-chain UFCS work ratio {:.2}x exceeded preferred {:.1}x ({} -> {})",
        rep.work_ratio,
        PREFERRED_RATIO,
        rep.work_small,
        rep.work_large
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "two-chain UFCS bytes ratio {:?} exceeded preferred {:.1}x",
        rep.bytes_ratio,
        PREFERRED_RATIO
    );
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    assert_work_expectation(&rep, WorkExpectation::Linear { min_ratio: 5.0 })?;
    eprintln!(
        "zed_check_two_chain_sibling_blocks_ufcs: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {}) metric={:?}",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
    assert_quadratic_negative_control("zed_check_two_chain_ufcs_quadratic_negative_control");
    Ok(())
}

#[test]
fn zed_check_forward_local_pairs_lowering_scaling_1x_8x() -> Result<(), BenchError> {
    let rep = check_scaling_fresh(
        "zed_check_forward_local_pairs_lowering",
        32,
        3,
        |k| {
            let src = make_forward_local_pairs_src(k);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
            let prelude = PreludeConfig::standard(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            assert!(resolved.errors.is_empty(), "{:?}", resolved.errors);
            let typed = check_unit(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                Some(&src),
            );
            assert!(!typed.has_errors(), "{:?}", typed.diags.as_slice());
            (parsed, resolved, typed, interner)
        },
        |(parsed, resolved, typed, interner)| {
            let kprog = lower_unit_to_kernel(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .expect("kernel lowering");
            let zmod = lower_unit_to_zir(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &typed,
                &interner,
            )
            .expect("zir lowering");
            black_box((kprog, zmod, parsed, resolved, typed, interner))
        },
    )?;
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "forward local pairs lowering work ratio {:.2}x exceeded preferred {:.1}x ({} -> {})",
        rep.work_ratio,
        PREFERRED_RATIO,
        rep.work_small,
        rep.work_large
    );
    assert!(
        rep.bytes_ratio.is_some_and(|r| r <= PREFERRED_RATIO),
        "forward local pairs lowering bytes ratio {:?} exceeded preferred {:.1}x",
        rep.bytes_ratio,
        PREFERRED_RATIO
    );
    assert_bytes_ratio(&rep, BytesExpectation::MustAllocate)?;
    assert_work_expectation(&rep, WorkExpectation::Linear { min_ratio: 5.0 })?;
    eprintln!(
        "zed_check_forward_local_pairs_lowering: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {}) metric={:?}",
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio.unwrap_or(0.0),
        rep.bytes_small,
        rep.bytes_large,
        rep.metric
    );
    assert_quadratic_negative_control("zed_check_forward_pairs_quadratic_negative_control");
    Ok(())
}
