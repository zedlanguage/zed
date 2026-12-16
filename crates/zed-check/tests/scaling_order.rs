//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling verification
//! (`ZED_BENCH_REQUIRE_PMU=1`: retired instructions AND heap bytes `<= 9.0x`)
//! for deep static order-relation, `chunkBy`, sort-pruning, and `sliceByKey`
//! pipelines (`R3-02b2/seq-order`).

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{CountingAllocator, PREFERRED_RATIO, ScalingReport, check_scaling};
use zed_check::{check_unit, standard_prelude_with_collections};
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

fn generate_order_pipeline_module(n: usize) -> String {
    let mut src = String::with_capacity(n * 340);
    src.push_str("struct Row { ts: int, score: int }\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "pipe_{i}(xs: [int], rows: [Row]) = {{\n\
             \tlocal a = xs.sortBy(x -> x);\n\
             \tlocal b = a.where(x -> x > {i});\n\
             \tlocal c = b.map(x -> x * 2 + {k});\n\
             \tlocal d = c.take(64).drop(1).slice(0..<32);\n\
             \tlocal e = d.sortBy(z -> z);\n\
             \tlocal f = e.chunkBy(w -> w div 16);\n\
             \tlocal g = e.sliceByKey(0..=100);\n\
             \tlocal r1 = rows.sortBy(r -> r.ts);\n\
             \tlocal r2 = r1.map(r -> r with {{ score = r.score + 1 }});\n\
             \tlocal r3 = r2.sortBy(q -> q.ts);\n\
             \tlocal r4 = r3.chunkBy(q -> q.ts div 60);\n\
             \tlocal r5 = r3.sliceByKey(q -> q.ts, 10..=200);\n\
             \tlocal rv = (0..<100).reverse().sortBy(u -> u);\n\
             \t(f, g, r4, r5, rv)\n\
             }};",
            k = (i % 7) + 1,
        );
    }
    src
}

fn generate_deep_order_chain(n: usize) -> String {
    let mut src = String::with_capacity(n * 96);
    src.push_str("deep_chain(xs: [int]) = {\n\tlocal s0 = xs.sortBy(x -> x);\n");
    for i in 0..n {
        let prev = i;
        let next = i + 1;
        match i % 5 {
            0 => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.where(x -> x > {i});");
            }
            1 => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.map(x -> x * 2 + 1);");
            }
            2 => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.take(1000).drop(0);");
            }
            3 => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.sortBy(x -> x);");
            }
            _ => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.sliceByKey(0..=500);");
            }
        }
    }
    let _ = writeln!(src, "\ts{n}.chunkBy(x -> x)\n}};");
    src
}

fn prepare(src: String) -> Prepared {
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
fn order_pipeline_module_and_deep_chain_scale_linearly_1x_to_8x() -> TestRes {
    let rep_mod = check_scaling(
        "order_pipeline_module",
        20,
        3,
        |n| prepare(generate_order_pipeline_module(n)),
        |prep| {
            let mut interner = prep.interner.clone();
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut interner,
                None,
            );
            assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);
            black_box(typed.expr_types.len());
        },
    )?;
    assert_scaling(&rep_mod);

    let rep_chain = check_scaling(
        "order_deep_chain",
        40,
        3,
        |n| prepare(generate_deep_order_chain(n)),
        |prep| {
            let mut interner = prep.interner.clone();
            let typed = check_unit(
                &prep.parsed.arena,
                &prep.parsed.top_decls,
                &prep.resolved,
                &mut interner,
                None,
            );
            assert!(!typed.has_errors(), "unexpected errors: {:?}", typed.diags);
            black_box(typed.expr_types.len());
        },
    )?;
    assert_scaling(&rep_chain);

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
