//! Strict `O(n log n)` 1x-vs-8x scaling verification (`zed-benchkit`: CPU work
//! AND allocated heap bytes `<= 9.0x`) for `check_unit`,
//! `elaborate_unit_checked` (ZIR + Perceus RC + `KernelOracle`), and kernel
//! execution across remap/group/discard/classes pipelines (`R3-02a`).

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::{check_unit, elaborate_unit_checked, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct Prepared {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn generate_remap_module(n: usize) -> String {
    let mut src = String::with_capacity(n * 260);
    for i in 0..n {
        let _ = writeln!(
            src,
            "fn_{i}() -> int = {{\n\
             \tlocal m = Map((1, {v1}), (2, {v2}), (3, {v3}));\n\
             \tlocal r = m.rekey(k -> k * 2 + {i});\n\
             \tlocal g = r.group(v -> v mod 2);\n\
             \tlocal f = m.where(v -> v > 10).map(v -> v + 1);\n\
             \tlocal p = classes([(1, 2), (2, 3)]);\n\
             \tlocal a = f[2] else #notFound -> 0;\n\
             \tlocal b = (g[0] else #notFound -> Map()).count;\n\
             \tlocal c = (p[1] else #notFound -> Map()).count;\n\
             \ta + b + c\n\
             }};",
            v1 = 10 + (i % 7),
            v2 = 20 + (i % 5),
            v3 = 30 + (i % 3),
        );
    }
    src.push_str("main() -> int = fn_0();\n");
    src
}

fn prepare(n: usize) -> Prepared {
    let src = generate_remap_module(n);
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    let _ = interner.intern("divByZero");
    let _ = interner.intern("outOfBounds");
    let _ = interner.intern("notFound");
    let _ = interner.intern("collision");
    Prepared {
        parsed,
        resolved,
        interner,
    }
}

fn assert_scaling(rep: &ScalingReport) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(zed_benchkit::BytesExpectation::MustAllocate)
            .is_ok()
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
}

#[test]
fn remap_check_group_and_zir_pipeline_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling("remap_check_group_and_zir", 25, 3, prepare, |prep| {
        let mut interner = prep.interner.clone();
        let typed = check_unit(
            &prep.parsed.arena,
            &prep.parsed.top_decls,
            &prep.resolved,
            &mut interner,
            None,
        );
        assert!(!typed.has_errors(), "scaling workload had type errors");
        let elab = elaborate_unit_checked(
            &prep.parsed.arena,
            &prep.parsed.top_decls,
            &prep.resolved,
            &typed,
            &interner,
        );
        assert!(elab.is_ok(), "elaboration failed: {:?}", elab.err());
        if let Ok(unit) = elab {
            black_box((unit.module.remaps.len(), unit.kernel.arena.len()));
        }
    })?;
    assert_scaling(&rep);
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    let neg_quad = zed_benchkit::check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(zed_benchkit::black_box(i ^ j));
                }
            }
            zed_benchkit::black_box(acc)
        },
    );
    assert!(
        matches!(
            neg_quad,
            Err(zed_benchkit::BenchError::WorkLimitExceeded { .. })
        ),
        "expected quadratic negative control to fail WorkLimitExceeded, got {neg_quad:?}"
    );
    let neg_alloc = zed_benchkit::check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            zed_benchkit::black_box(buf.len())
        },
    )?;
    assert!(
        matches!(
            neg_alloc.assert_bytes(zed_benchkit::BytesExpectation::ExpectZero),
            Err(zed_benchkit::BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating closure to fail ExpectZero"
    );
    Ok(())
}
