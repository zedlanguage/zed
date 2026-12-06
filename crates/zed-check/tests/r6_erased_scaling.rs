//! Hardware-PMU `1x -> 8x` scaling benchmarks for [`zed_check::erased`]
//! (`R6-03/proof-replay`):
//! 1. `O(V + E)` iterative `@erased` unit audit (`128 -> 1,024` functions,
//!    `BytesExpectation::MustAllocate`, `<= 9.0x` preferred).
//! 2. `O(1)` steady-state zero-allocation `ErasedUnitReport::is_field_erased`
//!    lookup (`1,024 -> 8,192` structs, fixed query count,
//!    `BytesExpectation::ExpectZero` `0 -> 0 B`, `<= 1.5x`).
//! 3. Quadratic `O(n^2)` and allocating `ExpectZero` negative controls proving
//!    every scaling and zero-allocation check can fail.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO, WorkExpectation,
    check_scaling,
};
use zed_check::erased::{ErasedUnitReport, check_unit_erased};
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

struct UnitAuditFixture {
    parsed: ParseOutput,
    interner: Interner,
    expected_spec_reads: usize,
}

fn build_audit_fixture(n: usize) -> UnitAuditFixture {
    let mut src = String::with_capacity(n * 96 + 128);
    src.push_str("@erased(ghost)\nstruct S { local ghost: int = 0, val: int = 0 }\n");
    for i in 0..n {
        let _ = writeln!(
            src,
            "@ensure(s.ghost >= 0)\nf_{i}(s: S, x: int) -> S = s with {{ val = s.val + x, ghost = s.ghost + 1 }};"
        );
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    UnitAuditFixture {
        parsed,
        interner,
        expected_spec_reads: n * 2,
    }
}

struct FieldLookupFixture {
    report: ErasedUnitReport,
    queries: Vec<(SymId, SymId)>,
}

fn build_lookup_fixture(n: usize) -> FieldLookupFixture {
    let mut src = String::with_capacity(n * 56);
    for i in 0..n {
        let _ = writeln!(src, "@erased(g)\nstruct S{i} {{ g: int = 0, v: int = 0 }}");
    }
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), &src, &mut interner);
    assert!(parsed.errors.is_empty());
    let report = check_unit_erased(&parsed.arena, &parsed.top_decls, &interner);
    let g_sym = interner.intern("g");
    let queries: Vec<(SymId, SymId)> = (0..512)
        .map(|q| {
            let idx = (q * 19) % n;
            let s_sym = interner.intern(&format!("S{idx}"));
            (s_sym, g_sym)
        })
        .collect();
    FieldLookupFixture { report, queries }
}

#[test]
fn erased_pmu_scaling_and_negative_controls() -> BenchRes {
    // 1. O(V + E) iterative `@erased` unit audit (`MustAllocate`, <= 9.0x)
    let audit = check_scaling(
        "erased_check_unit_linear",
        128,
        3,
        build_audit_fixture,
        |fx| {
            let rep = check_unit_erased(&fx.parsed.arena, &fx.parsed.top_decls, &fx.interner);
            assert!(rep.is_ok());
            assert_eq!(rep.spec_reads_verified, fx.expected_spec_reads);
            black_box(rep.spec_reads_verified)
        },
    )?;
    eprintln!(
        "[erased_check_unit_linear] work={:.2}x ({} -> {} {:?}), bytes={:?} ({} -> {} B)",
        audit.work_ratio,
        audit.work_small,
        audit.work_large,
        audit.metric,
        audit.bytes_ratio,
        audit.bytes_small,
        audit.bytes_large,
    );
    audit.assert_bytes(BytesExpectation::MustAllocate)?;
    audit.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        audit.work_ratio <= PREFERRED_RATIO,
        "work_ratio {:.2}x exceeded preferred {PREFERRED_RATIO:.1}x",
        audit.work_ratio
    );
    if let Some(br) = audit.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "bytes_ratio {br:.2}x exceeded preferred {PREFERRED_RATIO:.1}x"
        );
    }

    // 2. O(1) steady-state zero-alloc `is_field_erased` lookup (`ExpectZero`, <= 1.5x)
    let o1_lookup = check_scaling(
        "erased_field_lookup_o1_zero_alloc",
        1_024,
        3,
        build_lookup_fixture,
        |fx| {
            let mut hits = 0usize;
            for &(s, f) in &fx.queries {
                if fx.report.is_field_erased(s, f) {
                    hits += 1;
                }
            }
            assert_eq!(hits, fx.queries.len());
            black_box(hits)
        },
    )?;
    eprintln!(
        "[erased_field_lookup_o1_zero_alloc] work={:.2}x ({} -> {} {:?}), bytes={} -> {} B",
        o1_lookup.work_ratio,
        o1_lookup.work_small,
        o1_lookup.work_large,
        o1_lookup.metric,
        o1_lookup.bytes_small,
        o1_lookup.bytes_large,
    );
    o1_lookup.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        o1_lookup.work_ratio <= 1.5,
        "O(1) field lookup ratio {:.2}x exceeded 1.5x",
        o1_lookup.work_ratio
    );

    // 3. Negative control A: quadratic O(n^2) work must exceed HARD_LIMIT_RATIO.
    let quad_neg = check_scaling(
        "erased_negative_control_quadratic",
        64,
        3,
        |n| (0..n as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut acc = 0u64;
            for &a in xs {
                for &b in xs {
                    acc = acc.wrapping_add(a ^ b);
                }
            }
            black_box(acc)
        },
    );
    match quad_neg {
        Err(err) => eprintln!("[erased_negative_control_quadratic] rejected as expected: {err}"),
        Ok(rep) => {
            assert!(
                rep.work_ratio > HARD_LIMIT_RATIO,
                "quadratic negative control did not exceed {HARD_LIMIT_RATIO:.1}x: {:.2}x",
                rep.work_ratio
            );
            assert!(
                rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
                    .is_err()
            );
        }
    }

    // 4. Negative control B: allocating inside ExpectZero must fail.
    let alloc_neg = check_scaling(
        "erased_negative_control_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<usize> = (0..n).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc_neg
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );
    Ok(())
}
