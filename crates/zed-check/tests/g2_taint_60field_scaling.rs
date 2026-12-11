//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed-check::taint` 60-field struct pipelines WITH active taint
//! (`taint_param_flow_o_n2.md`, `ZED_BENCH_REQUIRE_PMU=1`).
//!
//! Workloads:
//! 1. 60-field self-updating `CompilerState` pipeline (`N = 4 -> 32` stages) WITH
//!    active `#untrusted` taint flow & `sqlQuery` sink (`<= 9.0x`, `MustAllocate`).
//! 2. Struct-field width scaling (`N = 16 -> 128` fields with `with`-updates and
//!    constructors) WITH active taint (`<= 9.0x`, `MustAllocate`).
//! 3. Pure-unit fast-path (`N = 8 -> 64` 60-field pure stages, zero sources/sinks/annots,
//!    `<= 9.0x`, `MustAllocate`).
//! 4. Mandatory negative controls: quadratic `O(n^2)` work rejection AND `ExpectZero`
//!    allocation rejection.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::taint::{E_TAINT_SINK_VIOLATION, TaintConfig, analyze_unit_taint_with_config};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::{SyntaxMode, parse_module_with_mode};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
type PreparedUnit = (
    zed_syntax::ParseOutput,
    zed_resolve::ResolvedUnit,
    zed_check::TypedUnit,
    Interner,
);

fn assert_linear(rep: &ScalingReport) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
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

fn prepare_dot_unit(src: &str) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), src, &mut interner, SyntaxMode::DotAssign);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    let typed = check_unit_with_config(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        None,
        CheckConfig::UNIFORM_BLOCKS,
    );
    (parsed, resolved, typed, interner)
}

/// Generates a 60-field `CompilerState` struct with `n` chained pipeline stages
/// updating fields via `with` and propagating active `#untrusted` taint into `sqlQuery`.
fn gen_60field_tainted_pipeline(n_stages: usize) -> String {
    let mut src = String::with_capacity(n_stages * 360 + 2048);
    src.push_str("sqlQuery(q: Utf8String) -> Utf8String = q;\nstruct CompilerState {\n");
    for f in 0..59 {
        let _ = writeln!(src, "    f{f}: int,");
    }
    src.push_str("    payload: Utf8String,\n}\n");
    src.push_str(
        "init_state(u: Utf8String with taint(#untrusted)) -> CompilerState = CompilerState(\n",
    );
    for f in 0..59 {
        let _ = writeln!(src, "    f{f}: {f},");
    }
    src.push_str("    payload: u,\n);\n");
    for i in 0..n_stages {
        let f_a = i % 59;
        let f_b = (i + 17) % 59;
        let f_c = (i + 37) % 59;
        if i == 0 {
            let _ = writeln!(
                src,
                "stage_0(st: CompilerState) -> CompilerState = st with {{ f{f_a} = st.f{f_b} + 1, f{f_c} = st.f{f_a} }};"
            );
        } else {
            let prev = i - 1;
            let _ = writeln!(
                src,
                "stage_{i}(st: CompilerState) -> CompilerState {{ s1 = stage_{prev}(st); s1 with {{ f{f_a} = s1.f{f_b} + 1, f{f_c} = s1.f{f_a} }} }}"
            );
        }
    }
    let last = n_stages.saturating_sub(1);
    let _ = writeln!(
        src,
        "wrap_sink() -> ((Utf8String) -> Utf8String) = (s: Utf8String) -> sqlQuery(s);"
    );
    let _ = writeln!(
        src,
        "driver(u: Utf8String with taint(#untrusted)) -> Utf8String {{ st = stage_{last}(init_state(u)); cb = wrap_sink(); cb(st.payload) }}"
    );
    src
}

/// Generates a single wide struct with `n_fields` fields updated via `with` + active taint.
fn gen_wide_struct_tainted(n_fields: usize) -> String {
    let mut src = String::with_capacity(n_fields * 120 + 512);
    src.push_str("sqlQuery(q: Utf8String) -> Utf8String = q;\nstruct Wide {\n");
    for f in 0..n_fields {
        let _ = writeln!(src, "    f{f}: int,");
    }
    src.push_str("    tag: Utf8String,\n}\n");
    src.push_str("mk(u: Utf8String with taint(#untrusted)) -> Wide = Wide(");
    for f in 0..n_fields {
        let _ = write!(src, "f{f}: {f}, ");
    }
    src.push_str("tag: u);\n");
    src.push_str("upd(w: Wide) -> Wide = w with { ");
    for f in 0..n_fields {
        let _ = write!(src, "f{f} = w.f{f} + 1, ");
    }
    src.push_str("};\n");
    src.push_str(
        "run_wide(u: Utf8String with taint(#untrusted)) -> Utf8String = sqlQuery(upd(mk(u)).tag);\n",
    );
    src
}

/// Generates a 60-field pure pipeline (zero taint sources, zero sinks, zero annotations)
/// exercising the sound `unit_has_taint_relevance == false` fast-path.
fn gen_60field_pure_pipeline(n_stages: usize) -> String {
    let mut src = String::with_capacity(n_stages * 260 + 1800);
    src.push_str("struct PureState {\n");
    for f in 0..60 {
        let _ = writeln!(src, "    f{f}: int,");
    }
    src.push_str("}\ninit_pure() -> PureState = PureState(");
    for f in 0..60 {
        let _ = write!(src, "f{f}: {f}, ");
    }
    src.push_str(");\n");
    for i in 0..n_stages {
        let f_a = i % 60;
        let f_b = (i + 11) % 60;
        if i == 0 {
            let _ = writeln!(
                src,
                "pstage_0(st: PureState) -> PureState = st with {{ f{f_a} = st.f{f_b} + 1 }};"
            );
        } else {
            let prev = i - 1;
            let _ = writeln!(
                src,
                "pstage_{i}(st: PureState) -> PureState = pstage_{prev}(st) with {{ f{f_a} = st.f{f_b} + 1 }};"
            );
        }
    }
    let last = n_stages.saturating_sub(1);
    let _ = writeln!(src, "main() -> int = pstage_{last}(init_pure()).f0;");
    src
}

#[test]
fn taint_60field_active_pipeline_and_wide_struct_scale_linearly_1x_to_8x() -> TestRes {
    let cfg = TaintConfig::standard();

    // Non-vacuous check: 60-field pipeline MUST catch the active taint violation!
    {
        let (parsed, resolved, typed, interner) =
            prepare_dot_unit(&gen_60field_tainted_pipeline(4));
        let tbl = analyze_unit_taint_with_config(
            &parsed.arena,
            &parsed.top_decls,
            &resolved,
            Some(&typed.selected_calls),
            &typed.effects,
            &interner,
            &cfg,
        );
        let hits = tbl
            .violations
            .iter()
            .filter(|v| v.diag.code.as_str() == E_TAINT_SINK_VIOLATION)
            .count();
        assert_eq!(
            hits, 1,
            "60-field active taint pipeline must catch sqlQuery"
        );
    }

    // 1. 60-field active-taint pipeline: 16 -> 128 stages (`1x -> 8x`)
    let rep_pipe = check_scaling_fresh(
        "taint_60field_active_pipeline_16_to_128",
        16,
        3,
        |n| prepare_dot_unit(&gen_60field_tainted_pipeline(n)),
        |(parsed, resolved, typed, interner)| {
            let tbl = analyze_unit_taint_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed.selected_calls),
                &typed.effects,
                &interner,
                &cfg,
            );
            black_box((tbl, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{rep_pipe:?}");
    assert_linear(&rep_pipe)?;

    // 2. Wide struct `with`-update + ctor width scaling: 16 -> 128 fields (`1x -> 8x`)
    let rep_wide = check_scaling_fresh(
        "taint_wide_struct_with_16_to_128",
        16,
        3,
        |n| prepare_dot_unit(&gen_wide_struct_tainted(n)),
        |(parsed, resolved, typed, interner)| {
            let tbl = analyze_unit_taint_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed.selected_calls),
                &typed.effects,
                &interner,
                &cfg,
            );
            black_box((tbl, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{rep_wide:?}");
    assert_linear(&rep_wide)?;

    // 3. Pure 60-field pipeline (fast-path skip): 16 -> 128 stages (`1x -> 8x`)
    let rep_pure = check_scaling_fresh(
        "taint_60field_pure_fastpath_16_to_128",
        16,
        3,
        |n| prepare_dot_unit(&gen_60field_pure_pipeline(n)),
        |(parsed, resolved, typed, interner)| {
            let tbl = analyze_unit_taint_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                Some(&typed.selected_calls),
                &typed.effects,
                &interner,
                &cfg,
            );
            black_box((tbl, parsed, resolved, typed, interner))
        },
    )?;
    eprintln!("{rep_pure:?}");
    assert_linear(&rep_pure)?;

    // 4. Mandatory negative control A: quadratic `O(n^2)` loop fails closed.
    let quad = check_scaling(
        "taint_60field_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail closed, got {quad:?}"
    );

    // 5. Mandatory negative control B: `ExpectZero` rejects allocation.
    let alloc_rep = check_scaling(
        "taint_60field_neg_ctrl_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected ExpectZero negative control to fail closed, got {alloc_rep:?}"
    );
    Ok(())
}
