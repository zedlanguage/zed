//! Hardware-PMU `1x -> 8x` scaling benchmarks and active negative controls for
//! `PB22` W2 `P1-8`:
//! 1. `single_body_scopes`: nested blocks inside one function body (`O(D)` undo log).
//! 2. `distinct_denied_caps`: star `main -> f_1..f_n` with `n` distinct denied capabilities
//!    (`O(n log n)` SCC merge + stamped reverse BFS).
//! 3. `reverse_alias_chain`: reverse-order alias chain `a1 = a2; ...; aN = println;`
//!    (`O(n)` reverse-dependency worklist).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_check::order_facet::{
    CapabilityPolicy, OrderCapConfig, analyze_unit_order_cap_with_config,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    assert_work_expectation(rep, WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_bytes_ratio(rep, bytes_exp)?;
    if rep.work_ratio > PREFERRED_RATIO {
        return Err(format!(
            "{} work ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, rep.work_ratio, PREFERRED_RATIO
        )
        .into());
    }
    if let Some(br) = rep.bytes_ratio
        && br > PREFERRED_RATIO
    {
        return Err(format!(
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name, br, PREFERRED_RATIO
        )
        .into());
    }
    Ok(())
}

struct PreparedUnit {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
    cfg: OrderCapConfig,
}

fn prepare_unit(src: &str, enforce_empty_caps: bool) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::default(),
    );
    let cfg = if enforce_empty_caps {
        OrderCapConfig {
            capability_policy: CapabilityPolicy::allow_only("app", []),
            strict_nonblocking: false,
        }
    } else {
        OrderCapConfig::default()
    };
    PreparedUnit {
        parsed,
        resolved,
        typed,
        interner,
        cfg,
    }
}

fn build_single_body_scopes(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 48 + 128);
    src.push_str("nested_scopes(x: int) -> int = ");
    for i in 0..n {
        let _ = write!(src, "{{ local p{i} = {i}; ");
    }
    src.push('x');
    for _ in 0..n {
        src.push_str(" }");
    }
    src.push_str(";\n");
    prepare_unit(&src, false)
}

fn build_distinct_denied_caps(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 96 + 128);
    for i in 0..n {
        let _ = writeln!(src, "@store(\"s_{i}\")\nf_{i}() -> int = {i};");
    }
    src.push_str("entry() -> int = {\n");
    for i in 0..n {
        let _ = writeln!(src, "    local _v{i} = f_{i}();");
    }
    src.push_str("    0\n};\n");
    prepare_unit(&src, true)
}

fn build_reverse_alias_chain(n: usize) -> PreparedUnit {
    let mut src = String::with_capacity(n * 24 + 128);
    for i in 1..n {
        let _ = writeln!(src, "a{i} = a{};", i + 1);
    }
    let _ = writeln!(src, "a{n} = println;");
    src.push_str("@nonblocking\nrun_alias() -> int = { a1(\"x\"); 0 };\n");
    prepare_unit(&src, true)
}

fn run_order_cap(u: &PreparedUnit) {
    let tab = analyze_unit_order_cap_with_config(
        &u.parsed.arena,
        &u.parsed.top_decls,
        &u.resolved,
        Some(&u.typed),
        &u.typed.effects,
        &u.interner,
        &u.cfg,
    );
    black_box((
        tab.def_summaries.len(),
        tab.nonblocking_violations.len(),
        tab.capability_violations.len(),
    ));
}

#[test]
fn b22_single_body_scopes_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b22_single_body_scopes_32_to_256",
        32,
        3,
        build_single_body_scopes,
        run_order_cap,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b22_distinct_denied_caps_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b22_distinct_denied_caps_32_to_256",
        32,
        3,
        build_distinct_denied_caps,
        run_order_cap,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b22_reverse_alias_chain_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "b22_reverse_alias_chain_32_to_256",
        32,
        3,
        build_reverse_alias_chain,
        run_order_cap,
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn b22_order_cap_scaling_negative_controls_must_fail() -> TestRes {
    let rep_quad = check_scaling(
        "b22_order_cap_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 17 + j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(rep_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail WorkLimitExceeded check: {rep_quad:?}"
    );

    let rep_alloc = check_scaling(
        "b22_order_cap_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            assert_bytes_ratio(&rep_alloc, BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating negative control must fail ExpectZero check: {rep_alloc:?}"
    );
    Ok(())
}
