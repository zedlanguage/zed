//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for
//! `zed_check::layout` (`R6-02a/layout-facet`: `O(|AST|)` `#hint layout(...)`
//! auditing, Entry 10 `zed-domains` swizzle cross-verification, zero-allocation
//! `is_affine` / prelude hint queries, and negative controls).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_check::layout::{
    LayoutDim, LayoutMode, LayoutSwizzle, SwizzleSpec, ZirLayout, check_ast_layouts,
    check_flat_axis_layout, check_layout_hint_registered, check_linear_stride_pass_allowed,
};
use zed_check::tensor::{ShapeAxis, SizeExpr, TensorShape};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::parse_module;
use zed_types::FacetRegistry;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn print_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

fn assert_linear_alloc(rep: &ScalingReport) {
    assert!(
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} work ratio {:.2}x fell below 4.0x",
        rep.name,
        rep.work_ratio
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x exceeded preferred {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        rep.assert_bytes(BytesExpectation::MustAllocate).is_ok(),
        "{} must record heap allocations",
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x exceeded preferred {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    assert!(!rep.above_preferred, "{} above preferred", rep.name);
}

#[test]
fn r6_layout_pmu_scaling_and_negative_controls() -> Result<(), Box<dyn Error>> {
    // 1. `O(|AST|)` `check_ast_layouts` across `n` declarations with NHWC/NCHW/swizzled facets:
    let r_ast = check_scaling_allocating(
        "r6_layout_ast_audit_32_to_256",
        32,
        5,
        |n| {
            let mut src = String::with_capacity(n * 80);
            for i in 0..n {
                if i % 2 == 0 {
                    src.push_str(&format!(
                        "type T{i} = [f32; n: _, h: 16, w: 16, c: 4] with layout(n, c, h, w);\n"
                    ));
                } else {
                    src.push_str(&format!(
                        "type T{i} = [f32; r: 8, c: 8] with layout(r, c, swizzle(3, 0, 3, 6));\n"
                    ));
                }
            }
            let mut int = Interner::new();
            let parsed = parse_module(FileId(0), &src, &mut int);
            (parsed, int)
        },
        |(parsed, int)| {
            let rep = check_ast_layouts(&parsed.arena, &parsed.top_decls, int);
            black_box((rep.layouts.len(), rep.diagnostics.len()));
        },
    )?;
    print_report(&r_ast);
    assert_linear_alloc(&r_ast);

    // 2. Flat axis layout checking + `zed-domains` Entry 10 swizzle cross-check across `n` tensors:
    let r_flat = check_scaling_allocating(
        "r6_layout_flat_and_domains_swizzle_32_to_256",
        32,
        5,
        |n| {
            let mut int = Interner::new();
            let sn = int.intern("n");
            let sh = int.intern("h");
            let sw = int.intern("w");
            let sc = int.intern("c");
            let shape = TensorShape::new(vec![
                ShapeAxis::named(sn, SizeExpr::from_usize(2)),
                ShapeAxis::named(sh, SizeExpr::from_usize(8)),
                ShapeAxis::named(sw, SizeExpr::from_usize(8)),
                ShapeAxis::named(sc, SizeExpr::from_usize(4)),
            ])
            .ok();
            let swz = LayoutSwizzle::from_spec(SwizzleSpec::new(2, 0, 2, 4).ok().unwrap_or(
                SwizzleSpec {
                    bits: 1,
                    base: 0,
                    shift: 1,
                    width_bits: 2,
                },
            ))
            .ok();
            (n, shape, [sn, sc, sh, sw], swz, int)
        },
        |(n, shape_opt, order, swz, int)| {
            let sp = Span::synthetic();
            let mut count = 0usize;
            if let Some(shape) = shape_opt {
                for _ in 0..*n {
                    if let Ok(info) = check_flat_axis_layout(shape, order, swz.clone(), int, sp) {
                        count += usize::from(!info.is_affine);
                    }
                }
            }
            black_box(count);
        },
    )?;
    print_report(&r_flat);
    assert_linear_alloc(&r_flat);

    // 3. Zero-allocation read queries (`is_affine`, `check_linear_stride_pass_allowed`, `check_layout_hint_registered`):
    let r_zero = check_scaling(
        "r6_layout_hint_and_affine_queries_zero_alloc_64_to_512",
        64,
        5,
        |n| {
            let reg = FacetRegistry::with_prelude();
            let lay = ZirLayout::new(LayoutMode::leaf(
                LayoutDim::from_usize(64),
                LayoutDim::from_usize(1),
            ));
            (n, reg, lay)
        },
        |(n, reg, lay)| {
            let sp = Span::synthetic();
            let mut ok_count = 0usize;
            for _ in 0..*n {
                if lay.is_affine()
                    && check_linear_stride_pass_allowed(lay, "vec", sp).is_ok()
                    && check_layout_hint_registered(reg, sp).is_ok()
                {
                    ok_count += 1;
                }
            }
            black_box(ok_count);
        },
    )?;
    print_report(&r_zero);
    assert!(
        r_zero
            .assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "zero-alloc query work ratio {:.2}x fell below 4.0x",
        r_zero.work_ratio
    );
    assert!(
        r_zero.work_ratio <= PREFERRED_RATIO,
        "zero-alloc query work ratio {:.2}x exceeded preferred {:.1}x",
        r_zero.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        r_zero.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "zero-alloc queries must allocate 0 bytes: {} -> {}",
        r_zero.bytes_small,
        r_zero.bytes_large
    );

    // 4. Negative control: quadratic `O(n^2)` loop MUST fail with `WorkLimitExceeded`:
    let quad_err = check_scaling(
        "r6_layout_negative_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |n| {
            let mut acc = 0usize;
            for i in 0..*n {
                for j in 0..*n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );

    // 5. Negative control: unexpected allocation MUST fail `BytesExpectation::ExpectZero`:
    let alloc_rep = check_scaling_allocating(
        "r6_layout_negative_expect_zero_64_to_512",
        64,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..(*n as u64)).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating closure must fail BytesExpectation::ExpectZero"
    );

    Ok(())
}
