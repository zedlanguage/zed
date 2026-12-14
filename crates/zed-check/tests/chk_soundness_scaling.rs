//! Hardware-PMU `1x -> 8x` scaling benchmark and active negative controls for
//! the `zed-check` soundness fixes (`CHK-M-B-01..04`, `CHK-M-01/02/04/05`,
//! `CHK-I-1`, `CHK-S-11`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, assert_bytes_ratio, assert_work_expectation, black_box, check_scaling,
};
use zed_check::{check_unit, standard_prelude_with_collections};
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_syntax::{ParseOutput, SyntaxMode, parse_module_with_mode};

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

struct ParsedFixture {
    src: String,
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

fn build_soundness_fixture(n: usize) -> ParsedFixture {
    let mut src = String::with_capacity(n * 220);
    for i in 0..n {
        src.push_str(&format!(
            "rekey_{i}(m: Map(int, int)) -> Map(int, int) = \
                m.rekey(k -> {{ return (@note k) + {i}; }});\n\
             pow_{i}(x: int, y: int[0..]) -> int = x ^ y;\n\
             sc_{i}(c: bool) -> false | #nope = c && #nope;\n\
             sp_{i}(xs: [int]) -> [int | Utf8String] | #outOfBounds = \
                xs.splice({{ 0 -> [#insert(\"a\"), #update((v: int | Utf8String) -> v)] }});\n"
        ));
    }
    let mut interner = Interner::new();
    let parsed = parse_module_with_mode(FileId(0), &src, &mut interner, SyntaxMode::Legacy);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(
        resolved.errors.is_empty(),
        "fixture resolve errors: {:?}",
        resolved.errors
    );
    ParsedFixture {
        src,
        parsed,
        resolved,
        interner,
    }
}

#[test]
fn chk_soundness_check_unit_scales_linearly_1x_to_8x() -> TestRes {
    let rep = check_scaling(
        "chk_soundness_check_unit_8_to_64",
        8,
        64,
        build_soundness_fixture,
        |f| {
            let mut syms = f.interner.clone();
            let typed = check_unit(
                &f.parsed.arena,
                &f.parsed.top_decls,
                &f.resolved,
                &mut syms,
                Some(&f.src),
            );
            black_box(typed.diags.as_slice().len())
        },
    )?;
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    assert_linear(&rep, BytesExpectation::MustAllocate)?;
    Ok(())
}

#[test]
fn chk_soundness_scaling_negative_controls_must_fail() -> TestRes {
    // 1. Quadratic CPU work (64x at 8x input) must fail linear work gate.
    let quad_work = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        512,
        |n| n,
        |n| {
            let mut acc: u64 = 0;
            for i in 0..*n as u64 {
                for j in 0..*n as u64 {
                    acc = acc.wrapping_add(black_box(i).wrapping_mul(j));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_work, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic work must fail linear work gate, got {quad_work:?}"
    );

    // 2. Quadratic heap allocation (64x at 8x input) must fail linear bytes gate.
    let quad_bytes = check_scaling(
        "neg_ctrl_quadratic_bytes",
        64,
        512,
        |n| n,
        |n| {
            let v: Vec<u64> = vec![1; n * n];
            black_box(v.len())
        },
    );
    let failed_bytes = match quad_bytes {
        Err(BenchError::BytesLimitExceeded { .. } | BenchError::WorkLimitExceeded { .. }) => true,
        Ok(rep) => assert_bytes_ratio(&rep, BytesExpectation::MustAllocate).is_err(),
        Err(other) => return Err(other.into()),
    };
    assert!(failed_bytes, "quadratic allocation must fail scaling check");
    Ok(())
}
