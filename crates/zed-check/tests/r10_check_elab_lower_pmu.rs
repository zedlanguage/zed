//! Hardware-PMU `1x -> 8x` scaling & fail-closed negative-control suite for
//! `crates/zed-check` Slice D1 (`elab/lower_*` ZIR lowering subsystems).
//!
//! Verifies:
//! 1. Block-local method lowering (`lower_local_decl/local_method.rs`) scales
//!    linearly (`<= 9.0x` preferred, `< 10.5x` hard cap) with `N` outer locals
//!    and `N` local methods without `$O(n^2)` `outer_defs.clone()`.
//! 2. Multi-primed conditional `loop` lowering (`lower_gen/for_theta.rs`,
//!    `lower_gen_branch.rs`) scales linearly with `FastHashSet<usize>` dedup.
//! 3. Chained `else` + collection/reduce lowering (`lower_expr_else/shared.rs`,
//!    `lower_reduce.rs`) scales linearly.
//! 4. `O(1)` zero-allocation hot lookup (`BytesExpectation::ExpectZero`, `<= 1.5x`
//!    work) plus fail-closed negative controls (`WorkLimitExceeded` and
//!    `UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling_fresh,
};
use zed_check::elab::lower_unit_to_zir;
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};
use zed_types::{TypeArena, TypeId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct PreparedChecked {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: zed_check::TypedUnit,
    interner: Interner,
}

fn prepare_checked(src: &str) -> PreparedChecked {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse failed: {:?}",
        parsed.errors
    );
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    let err_count = typed
        .diags
        .as_slice()
        .iter()
        .filter(|d| matches!(d.severity, zed_diag::Severity::Error))
        .count();
    assert_eq!(err_count, 0, "typecheck failed on benchmark input");
    PreparedChecked {
        parsed,
        resolved,
        typed,
        interner,
    }
}

fn prepare_local_methods(n: usize) -> PreparedChecked {
    let mut src = String::with_capacity(n * 160 + 256);
    src.push_str("run_local_methods(seed: int) -> int {\n");
    for i in 0..n {
        let _ = writeln!(src, "    v_{i} = seed + {i};");
    }
    for i in 0..n {
        let _ = writeln!(src, "    int.lm_{i}(d: int) -> int = this + d + v_{i};");
    }
    src.push_str("    acc = 0;\n");
    for i in 0..n {
        let _ = writeln!(src, "    r_{i} = acc.lm_{i}({i});");
    }
    let last = n.saturating_sub(1);
    let _ = writeln!(src, "    r_{last}\n}}\n");
    prepare_checked(&src)
}

fn prepare_primed_cond_loop(n: usize) -> PreparedChecked {
    let mut src = String::with_capacity(n * 180 + 256);
    src.push_str("run_primed_cond(flag: bool) -> int = loop i {\n");
    src.push_str("    initial s = 0;\n");
    for k in 0..n {
        let _ = writeln!(src, "    initial a_{k} = {k};");
    }
    for k in 0..n {
        let _ = writeln!(
            src,
            "    if flag {{ a_{k}' = a_{k} + 1; }} else {{ a_{k}' = a_{k} + 2; }};"
        );
    }
    src.push_str("    s' = s + a_0';\n");
    src.push_str("    until i >= 3;\n");
    src.push_str("    s'\n};\n");
    prepare_checked(&src)
}

fn prepare_chained_else_and_reduce(n: usize) -> PreparedChecked {
    let mut src = String::with_capacity(n * 180 + 256);
    src.push_str("maybe_val(x: int) -> int | #miss | #err = if x < 0 then #miss else if x == 0 then #err else x;\n");
    src.push_str("run_else_reduce(xs: [int], seed: int) -> int {\n");
    src.push_str("    a_0 = seed;\n");
    for i in 0..n {
        let next = i + 1;
        let _ = writeln!(
            src,
            "    a_{next} = (maybe_val(a_{i} + {i}) else #miss -> a_{i} + 1, #err -> a_{i} + 1) + ((xs >< (+)) else #empty -> 0);"
        );
    }
    let _ = writeln!(src, "    a_{n}\n}}\n");
    prepare_checked(&src)
}

fn assert_linear(rep: &ScalingReport) {
    eprintln!(
        "[pmu-scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })
            .is_ok(),
        "{} work {:.2}x failed Linear(min=3.5)",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        rep.name
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work {:.2}x > preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes {:.2}x > preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn pmu_local_method_zero_clone_scaling_16_to_128() -> TestRes {
    let rep = check_scaling_fresh(
        "d1_local_method_zero_clone_16_to_128",
        16,
        3,
        prepare_local_methods,
        |prep| {
            let zir = lower_unit_to_zir(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            )
            .expect("lower_unit_to_zir");
            black_box(zir.0.funcs.len())
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_primed_conditional_tree_batch_scaling_16_to_128() -> TestRes {
    let rep = check_scaling_fresh(
        "d1_primed_cond_tree_16_to_128",
        16,
        3,
        prepare_primed_cond_loop,
        |prep| {
            let zir = lower_unit_to_zir(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            )
            .expect("lower_unit_to_zir");
            black_box(zir.0.funcs.len())
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_chained_else_and_reduce_scaling_16_to_128() -> TestRes {
    let rep = check_scaling_fresh(
        "d1_chained_else_reduce_16_to_128",
        16,
        3,
        prepare_chained_else_and_reduce,
        |prep| {
            let zir = lower_unit_to_zir(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
            )
            .expect("lower_unit_to_zir");
            black_box(zir.0.funcs.len())
        },
    )?;
    assert_linear(&rep);
    Ok(())
}

#[test]
fn pmu_o1_expect_zero_and_fail_closed_negative_controls() -> TestRes {
    struct TypeLookupPrep {
        arena: TypeArena,
        target: TypeId,
    }
    let o1_rep = check_scaling_fresh(
        "d1_o1_type_arena_lookup_64_to_512",
        64,
        3,
        |n| {
            let mut arena = TypeArena::new();
            let mut target = arena.any;
            for _ in 0..n {
                target = arena.array(target);
            }
            TypeLookupPrep { arena, target }
        },
        |prep| {
            let mut acc = 0usize;
            for _ in 0..2048 {
                if prep.arena.get(black_box(prep.target)).is_some() {
                    acc = acc.wrapping_add(1);
                }
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[pmu-o1] {}: work={:.2}x bytes={:?}",
        o1_rep.name, o1_rep.work_ratio, o1_rep.bytes_large
    );
    o1_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1_rep.assert_bytes(BytesExpectation::ExpectZero)?;

    // Negative control 1: quadratic workload must fail with WorkLimitExceeded.
    let quad = check_scaling_fresh(
        "d1_neg_ctrl_quadratic",
        64,
        3,
        |n| n,
        |n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio >= HARD_LIMIT_RATIO),
        "quadratic negative control must fail with WorkLimitExceeded (>= {HARD_LIMIT_RATIO:.1}x), got {quad:?}"
    );

    // Negative control 2: unexpected allocation under ExpectZero must fail with UnexpectedAllocation.
    let alloc_rep = check_scaling_fresh(
        "d1_neg_ctrl_unexpected_alloc",
        32,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let zero_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(zero_err, Err(BenchError::UnexpectedAllocation { .. })),
        "allocating workload must fail ExpectZero with UnexpectedAllocation, got {zero_err:?}"
    );
    Ok(())
}
