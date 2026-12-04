#![forbid(unsafe_code)]
//! Hardware-PMU `1x`-vs-`8x` scaling benchmarks for `zed_stage::rec_effects`:
//! 1. `publish_rec_effects_from_typed` over growing modules of SCCs + recursive
//!    `.fold`/`.map` Euler-tour plans (`O(n)`, `MustAllocate`).
//! 2. `publish_rec_effects_from_typed` over `s = 64 -> 512` small SCCs each
//!    containing a negative-recursive call site (`O(s + q)` hoisted `neg_defs`).
//! 3. `compile_and_publish_rec_effects` full single-pass pipeline (`O(n)`, `MustAllocate`).
//! 4. `BytesExpectation::ExpectZero` and quadratic `O(n^2)` negative controls.

use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_check::{TypedUnit, check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    CompileDag, StageLimits, compile_and_publish_rec_effects, compile_unit_interleaved,
    publish_rec_effects_from_typed,
};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

struct PreparedUnit {
    interner: Interner,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
}

fn generate_rec_module_source(n: usize) -> String {
    let mut src = String::with_capacity(n * 220 + 256);
    src.push_str("type List = #nil | #cons(int, List);\n");
    src.push_str("type Tree(A) = #leaf(A) | #branch(Tree(A), Tree(A));\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "@total @preallocated tail_rec_{i}(n: int[0..], acc: int) -> int = \
             if n == 0 {{ acc }} else {{ tail_rec_{i}(n - 1, acc + 1) }};"
        );
        let _ = writeln!(
            src,
            "@total struct_rec_{i}(xs: List) -> int = match xs {{ #nil -> 0, #cons(_, t) -> 1 + struct_rec_{i}(t) }};"
        );
        let _ = writeln!(
            src,
            "fold_tree_{i}(t: Tree(int)) -> int = \
             t.map(A: (x: int) -> x + 1).fold((node: #leaf(int) | #branch(int, int)) -> match node {{ #leaf(v) -> v, #branch(a, b) -> a + b }});"
        );
    }
    src
}

fn generate_neg_rec_sccs_source(s: usize) -> String {
    let mut src = String::with_capacity(s * 64 + 64);
    src.push_str("type Loop = (Loop) -> int;\n");
    for i in 0..s {
        let _ = writeln!(src, "neg_scc_{i}(f: Loop) -> int = f(f);");
    }
    src
}

fn prepare_unit_from_source(src: &str) -> PreparedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty());
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let typed = check_unit(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &mut interner,
        Some(src),
    );
    assert!(!typed.has_errors());
    PreparedUnit {
        interner,
        parsed,
        resolved,
        typed,
    }
}

fn prepare_typed_unit(n: usize) -> PreparedUnit {
    prepare_unit_from_source(&generate_rec_module_source(n))
}

fn prepare_neg_rec_unit(s: usize) -> PreparedUnit {
    let prep = prepare_unit_from_source(&generate_neg_rec_sccs_source(s));
    assert_eq!(prep.typed.rec_summary().non_total_calls.len(), s);
    prep
}

fn assert_linear_scaling(report: &ScalingReport) {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({:?} -> {:?}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    assert!(
        report
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed linear work expectation (min 4.0x, got {:.2}x)",
        report.name,
        report.work_ratio,
    );
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    assert!(
        report.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must observe heap allocations",
        report.name,
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
            report.name,
            br,
            PREFERRED_RATIO,
        );
    }
}

#[test]
fn rec_effects_publish_linear_scaling_and_negative_control()
-> Result<(), Box<dyn std::error::Error>> {
    let pub_rep = check_scaling(
        "rec_effects_publish_from_typed",
        24,
        3,
        prepare_typed_unit,
        |prep| {
            let mut dag = CompileDag::new();
            let table = publish_rec_effects_from_typed(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
                &mut dag,
            );
            assert_eq!(table.len(), prep.typed.termination_table().len());
            assert!(table.euler_ops.len() >= table.len() / 3);
            black_box((table, dag))
        },
    )?;
    assert_linear_scaling(&pub_rep);

    // Regression benchmark: s = 64 -> 512 small SCCs each with a negative-recursive call.
    // Must scale O(s + q) (<= 9.0x) instead of O(s * q) (~64x).
    let neg_rep = check_scaling(
        "rec_effects_neg_defs_sccs_64_to_512",
        64,
        3,
        prepare_neg_rec_unit,
        |prep| {
            let mut dag = CompileDag::new();
            let table = publish_rec_effects_from_typed(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &prep.typed,
                &prep.interner,
                &mut dag,
            );
            assert_eq!(table.len(), prep.typed.termination_table().len());
            black_box((table, dag))
        },
    )?;
    assert_linear_scaling(&neg_rep);

    let e2e_rep = check_scaling(
        "rec_effects_compile_and_publish_e2e",
        16,
        3,
        generate_rec_module_source,
        |src| {
            let mut interner = Interner::new();
            let staged = compile_and_publish_rec_effects(FileId(0), src, &mut interner);
            assert_eq!(staged.max_check_executions, 1);
            assert!(!staged.typed.has_errors());
            black_box((staged, interner))
        },
    )?;
    assert_linear_scaling(&e2e_rep);

    let interleaved_rep = check_scaling(
        "compile_unit_interleaved_rec_effects_16_to_128",
        16,
        3,
        generate_rec_module_source,
        |src| {
            let mut interner = Interner::new();
            let staged =
                compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())
                    .expect("valid rec module compiles interleaved");
            assert!(staged.metrics.max_check_executions <= 1);
            assert!(!staged.typed.has_errors(), "{:?}", staged.typed.diags);
            assert_eq!(
                staged.rec_effects.len(),
                staged.typed.termination_table().len()
            );
            black_box((staged, interner))
        },
    )?;
    assert_linear_scaling(&interleaved_rep);

    // Explicit ExpectZero negative control: allocating reports MUST fail ExpectZero.
    assert!(
        neg_rep.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject allocating rec_effects publication"
    );

    // Explicit quadratic negative control: verifies check_scaling rejects O(n^2) (~64x).
    let quad_res = check_scaling(
        "rec_effects_quadratic_negative_control",
        120,
        3,
        |n| vec![1u64; n],
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a.wrapping_mul(b));
                }
            }
            black_box(acc)
        },
    );
    match quad_res {
        Err(err) => {
            eprintln!("quadratic negative control rejected as expected: {err}");
        }
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "expected quadratic negative control to exceed hard cap {:.1}x, got {:.2}x",
                HARD_LIMIT_RATIO,
                rep.work_ratio,
            );
        }
    }
    Ok(())
}
