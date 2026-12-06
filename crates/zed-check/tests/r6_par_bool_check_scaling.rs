//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `R6-00b/par-bool-syntax-check` (`design/03-02 §2.6`, `design/03-06 §6.1`):
//! 1. `O(V + E)` chained `@after(...)` bindings + demand-cone causal-chain
//!    verification + cancellable `&&&` barrier check (`64 -> 512`, `<= 9.0x`, `MustAllocate`).
//! 2. `O(n)` wide flat N-ary `&&&` / `|||` parsing + resolution + typechecking +
//!    demand-cone checking (`64 -> 512`, `<= 9.0x`, `MustAllocate`).
//! 3. `O(1)` steady-state `EffectTable` / `TypedUnit` queries
//!    (`expr_reads_order_dependent_external`, `expr_is_order_independent_read`,
//!    `is_cryptosafe_full_scan_par_bool`: `<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 4. Quadratic work negative control (`WorkLimitExceeded`) AND `ExpectZero`
//!    allocation negative control (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_check::{CheckConfig, check_unit_with_config, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::resolve_unit;
use zed_span::FileId;
use zed_syntax::ast::ExprId;
use zed_syntax::parse_module;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_linear(rep: &ScalingReport, bytes_exp: BytesExpectation) -> TestRes {
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(bytes_exp)?;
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

fn gen_chained_after_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(96).saturating_add(256));
    src.push_str("@foreign(readsExternal: true)\nreadPort: () -> int;\n");
    src.push_str("chained() -> bool {\n");
    src.push_str("    local b_0 = readPort();\n");
    for i in 1..n {
        let prev = i - 1;
        let _ = writeln!(src, "    local b_{i} = @after(b_{prev}) readPort();");
    }
    let last = n - 1;
    let _ = write!(src, "    @after(b_{last}) (");
    for i in 0..n {
        if i > 0 {
            src.push_str(" &&& ");
        }
        let _ = write!(src, "(b_{i} > 0)");
    }
    src.push_str(")\n}\n");
    src
}

fn gen_wide_par_bool_source(n: usize) -> String {
    let mut src = String::with_capacity(n.saturating_mul(64).saturating_add(256));
    src.push_str(
        "@foreign(readsExternal: true, orderIndependent: true)\nrand_ok: (int) -> bool;\n",
    );
    src.push_str("@cryptosafe\nwide_cs(s: bool with taint(#secret)) -> bool =\n    ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" &&& ");
        }
        let _ = write!(src, "(s ||| rand_ok({i}))");
    }
    src.push_str(";\nwide_pure(x: int) -> bool =\n    ");
    for i in 0..n {
        if i > 0 {
            src.push_str(" &&& ");
        }
        let _ = write!(src, "(x != {i})");
    }
    src.push_str(";\n");
    src
}

#[test]
fn r6_par_bool_check_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(V + E) chained @after bindings + backward demand-cone + forced-barrier par-bool (64 -> 512).
    let chain_rep = check_scaling_fresh(
        "r6_par_bool_demand_cone_chained_after_64_to_512",
        64,
        3,
        |n| {
            let src = gen_chained_after_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);
            black_box((typed, parsed, resolved, interner))
        },
    )?;
    eprintln!("{chain_rep:?}");
    assert_linear(&chain_rep, BytesExpectation::MustAllocate)?;

    // 2. O(n) wide flat N-ary &&& / ||| + @cryptosafe full-scan checking (64 -> 512).
    let wide_rep = check_scaling_fresh(
        "r6_par_bool_wide_nary_64_to_512",
        64,
        3,
        |n| {
            let src = gen_wide_par_bool_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            (parsed, resolved, interner)
        },
        |(parsed, resolved, mut interner)| {
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);
            black_box((typed, parsed, resolved, interner))
        },
    )?;
    eprintln!("{wide_rep:?}");
    assert_linear(&wide_rep, BytesExpectation::MustAllocate)?;

    // 3. O(1) steady-state EffectTable / TypedUnit queries (`<= 1.5x` work, `ExpectZero` 0 -> 0 B).
    let query_rep = check_scaling(
        "r6_par_bool_o1_effect_queries_64_to_512",
        64,
        5,
        |n| {
            let src = gen_wide_par_bool_source(n);
            let mut interner = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut interner);
            let prelude = standard_prelude_with_collections(&mut interner);
            let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
            let typed = check_unit_with_config(
                &parsed.arena,
                &parsed.top_decls,
                &resolved,
                &mut interner,
                None,
                CheckConfig::UNIFORM_BLOCKS,
            );
            let total = parsed.arena.expr_count();
            let step = (total / 16).max(1);
            let sample: Vec<ExprId> = (0..16)
                .map(|i| ExprId(((i * step) % total.max(1)) as u32))
                .collect();
            (typed, sample)
        },
        |(typed, sample)| {
            let mut acc = 0u64;
            for _ in 0..64 {
                for &eid in sample {
                    if typed.expr_reads_order_dependent_external(eid) {
                        acc += 1;
                    }
                    if typed.expr_is_order_independent_read(eid) {
                        acc += 2;
                    }
                    if typed.is_cryptosafe_full_scan_par_bool(eid) {
                        acc += 4;
                    }
                }
            }
            black_box(acc);
        },
    )?;
    eprintln!("{query_rep:?}");
    query_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    query_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // 4. Negative controls: prove BOTH quadratic work and unexpected allocation fail loudly!
    let quad_res = check_scaling(
        "r6_par_bool_neg_quadratic",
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
            black_box(acc);
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { .. }) => {}
        other => {
            return Err(
                format!("expected WorkLimitExceeded negative control, got {other:?}").into(),
            );
        }
    }

    let alloc_rep = check_scaling(
        "r6_par_bool_neg_unexpected_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len());
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => {
            return Err(
                format!("expected UnexpectedAllocation negative control, got {other:?}").into(),
            );
        }
    }
    Ok(())
}
