//! Strict `O(n log n)` 1x-vs-8x hardware-PMU scaling verification
//! (`ZED_BENCH_REQUIRE_PMU=1`: retired instructions AND heap bytes `<= 9.0x`)
//! for prefix-scan typing, associative combiner synthesis, multi-accumulator
//! tupling, coupled matrix lifting, `ScanFSM`, and monotonic order propagation
//! (`R3-02b2/scan-comb`).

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

fn generate_scan_module(n: usize) -> String {
    let mut src = String::with_capacity(n * 420);
    for i in 0..n {
        let _ = writeln!(
            src,
            "scan_fn_{i}(pos: [int[1..=100]], xs: [int], fs: [f64]) = {{\n\
             \tlocal a = pos.scan(0, (acc, x) -> acc + x, #parallel);\n\
             \tlocal b = a.sortBy(z -> z);\n\
             \tlocal c = a.sliceByKey(10..=500);\n\
             \tlocal d = xs.scan(0, (acc, x) -> max(acc + x, x), #parallel);\n\
             \tlocal e = xs.scan((0, 0), (st, x) -> (st[0] + x, st[1] + 1), #parallel);\n\
             \tlocal f = xs.scan((0, 1), (st, _x) -> {{ local p, q = st; (q, p + q) }}, #parallel);\n\
             \tlocal g = fs.scan(0.0, (acc, x) -> acc + x, #canonicalTree);\n\
             \tlocal st0: int[0..=3] = 0;\n\
             \tlocal h = xs.scan(st0, (s, x) -> if x > 0 {{ (s + 1) mod 4 }} else {{ s }}, #parallel);\n\
             \t(b, c, d, e, f, g, h)\n\
             }};"
        );
    }
    src
}

fn generate_scan_chain(n: usize) -> String {
    let mut src = String::with_capacity(n * 96);
    src.push_str("scan_chain(xs: [int[1..=10]]) = {\n\tlocal s0 = xs;\n");
    for i in 0..n {
        let prev = i;
        let next = i + 1;
        match i % 4 {
            0 => {
                let _ = writeln!(src, "\tlocal s{next} = s{prev}.scan(0, (a, x) -> a + x);");
            }
            1 => {
                let _ = writeln!(
                    src,
                    "\tlocal s{next} = s{prev}.scanExclusive(0, (a, x) -> max(a, x));"
                );
            }
            2 => {
                let _ = writeln!(
                    src,
                    "\tlocal s{next} = s{prev}.scan(0, (a, x) -> 2 * a + x);"
                );
            }
            _ => {
                let _ = writeln!(
                    src,
                    "\tlocal s{next} = s{prev}.scan(0, (a, x) -> max(a + x, x));"
                );
            }
        }
    }
    let _ = writeln!(src, "\ts{n}\n}};");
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
fn scan_synthesis_module_and_chain_scale_linearly_1x_to_8x() -> TestRes {
    let rep_mod = check_scaling(
        "check_scan_synth_module_1x_8x",
        16,
        3,
        |n| prepare(generate_scan_module(n)),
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
        "check_scan_chain_1x_8x",
        24,
        3,
        |n| prepare(generate_scan_chain(n)),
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
