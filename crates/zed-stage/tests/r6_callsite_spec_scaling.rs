//! Strict hardware-PMU `1x -> 8x` scaling benchmarks for
//! `R6-00b/callsite-spec` using `zed-benchkit` (`ZED_BENCH_REQUIRE_PMU=1`,
//! `--profile bench-test -- --test-threads=1`, `<= 9.0x` preferred ratio on
//! BOTH `RetiredInstructions` and `CountingAllocator` heap bytes, `O(1)`
//! `<= 1.5x` & `ExpectZero (0 -> 0 B)` for Level-1 lookups, zero setup/drop
//! noise inside measured closures, and negative controls proving every check
//! can fail).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_check::{TypedUnit, check_unit, standard_prelude_with_collections};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_stage::dag::CompileDag;
use zed_stage::{
    PureFnTable, SpecKey, SpecializedUnit, StageLimits, compile_parsed_unit_interleaved,
    compile_unit_interleaved, specialize_unit,
};
use zed_syntax::{ParseOutput, parse_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct ParsedUnit {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
}

struct TypedFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    typed: TypedUnit,
    interner: Interner,
    known: FastHashMap<zed_resolve::DefId, zed_zir::ConstVal>,
    pure_fns: PureFnTable,
}

fn prepare_parsed(src: &str) -> ParsedUnit {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "parse: {:?}", parsed.errors);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    assert!(resolved.errors.is_empty(), "resolve: {:?}", resolved.errors);
    ParsedUnit {
        parsed,
        resolved,
        interner,
    }
}

fn prepare_typed(src: &str) -> TypedFixture {
    let mut pu = prepare_parsed(src);
    let typed = check_unit(
        &pu.parsed.arena,
        &pu.parsed.top_decls,
        &pu.resolved,
        &mut pu.interner,
        Some(src),
    );
    assert!(!typed.has_errors(), "typecheck: {:?}", typed.diags);
    TypedFixture {
        parsed: pu.parsed,
        resolved: pu.resolved,
        typed,
        interner: pu.interner,
        known: FastHashMap::default(),
        pure_fns: PureFnTable::default(),
    }
}

/// Generates `n` independent helper+caller pairs where each helper specializes
/// via `SpecMask` on a static `false` argument (spawning `n` `PeSpecialize` nodes).
fn gen_specialized_unit_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 110);
    for i in 0..n {
        let _ = writeln!(
            src,
            "h{i}(flag: bool, x: int) -> int = if flag {{ log <- Utf8String(x); x }} else {{ x + {i} }};"
        );
        let _ = writeln!(src, "c{i}(x: int) -> int = h{i}(false, x);");
    }
    src
}

/// Generates `n` purely dynamic / empty-`SpecMask` functions exercising the
/// zero-overhead dynamic-call invariant (`0` `PeSpecialize` nodes).
fn gen_dynamic_zero_spec_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 96);
    for i in 0..n {
        let _ = writeln!(src, "add{i}(a: int, b: int) -> int = a + b + {i};");
        let _ = writeln!(src, "run{i}(x: int, y: int) -> int = add{i}(x, y);");
    }
    src
}

struct LookupFixture {
    spec: SpecializedUnit,
    keys: Vec<SpecKey>,
}

fn build_lookup_fixture(n: usize) -> LookupFixture {
    let src = gen_specialized_unit_src(n);
    let mut interner = Interner::new();
    let res = compile_unit_interleaved(FileId(0), &src, &mut interner, StageLimits::default());
    assert!(res.is_ok(), "build_lookup_fixture failed: {res:?}");
    let Ok(staged) = res else {
        return LookupFixture {
            spec: SpecializedUnit::default(),
            keys: Vec::new(),
        };
    };
    assert_eq!(staged.spec.spec_nodes_spawned, n);
    let keys: Vec<SpecKey> = staged.spec.specs.iter().map(|s| s.key).collect();
    assert_eq!(keys.len(), n);
    LookupFixture {
        spec: staged.spec,
        keys,
    }
}

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        !report.above_preferred && report.work_ratio <= PREFERRED_RATIO,
        "{} work_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO,
    );
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    let br = report
        .bytes_ratio
        .ok_or("expected measurable bytes ratio")?;
    assert!(
        br <= PREFERRED_RATIO,
        "{} bytes_ratio {:.2}x exceeded preferred {:.1}x",
        report.name,
        br,
        PREFERRED_RATIO,
    );
    Ok(())
}

#[test]
fn r6_callsite_spec_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Direct `specialize_unit` scaling across N = 64 -> 512 specialized functions.
    let r_direct = check_scaling(
        "r6_callsite_spec_direct_64_to_512",
        64,
        3,
        |n| prepare_typed(&gen_specialized_unit_src(n)),
        |fix| {
            let mut dag = CompileDag::new();
            let spec = specialize_unit(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.known,
                &fix.pure_fns,
                &fix.interner,
                &mut dag,
            );
            assert_eq!(spec.spec_nodes_spawned, fix.parsed.top_decls.len() / 2);
            black_box((spec, dag))
        },
    )?;
    assert_linear_report(&r_direct)?;

    // 2. Direct `specialize_unit` zero-overhead dynamic / empty-SpecMask call graph (0 clones).
    let r_dyn = check_scaling(
        "r6_callsite_spec_dynamic_zero_clones_64_to_512",
        64,
        3,
        |n| prepare_typed(&gen_dynamic_zero_spec_src(n)),
        |fix| {
            let mut dag = CompileDag::new();
            let spec = specialize_unit(
                &fix.parsed.arena,
                &fix.parsed.top_decls,
                &fix.resolved,
                &fix.typed,
                &fix.known,
                &fix.pure_fns,
                &fix.interner,
                &mut dag,
            );
            assert_eq!(spec.spec_nodes_spawned, 0);
            black_box((spec, dag))
        },
    )?;
    assert_linear_report(&r_dyn)?;

    // 3. Full end-to-end `compile_parsed_unit_interleaved` with call-site specialization (64 -> 512).
    let src_e2e_s = gen_specialized_unit_src(64);
    let src_e2e_l = gen_specialized_unit_src(512);
    let r_e2e = check_scaling_fresh(
        "r6_callsite_spec_interleaved_e2e_64_to_512",
        64,
        3,
        |n| prepare_parsed(if n == 64 { &src_e2e_s } else { &src_e2e_l }),
        |mut prep| {
            let staged = compile_parsed_unit_interleaved(
                prep.parsed,
                prep.resolved,
                None,
                &mut prep.interner,
                StageLimits::default(),
            );
            // Return owned output so Drop runs strictly outside the PMU window.
            black_box((staged, prep.interner))
        },
    )?;
    assert_linear_report(&r_e2e)?;

    // 4. O(1) zero-allocation Level-1 (DefId, SpecKey) lookup across N = 64 -> 512 entries.
    let r_o1 = check_scaling(
        "r6_callsite_spec_level1_lookup_o1_64_to_512",
        64,
        5,
        build_lookup_fixture,
        |fix| {
            let mask = fix.keys.len() - 1;
            let mut hits = 0usize;
            for step in 0..4096usize {
                let k = fix.keys[step & mask];
                if fix.spec.lookup_spec(k).is_some() {
                    hits += 1;
                }
            }
            black_box(hits)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        r_o1.name,
        r_o1.work_ratio,
        r_o1.work_small,
        r_o1.work_large,
        r_o1.bytes_small,
        r_o1.bytes_large,
        r_o1.metric,
    );
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    r_o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 5. Negative controls proving work-cap, ExpectZero, and Sublinear guards can fail.
    let quad_err = check_scaling(
        "neg_control_quadratic_callsite_spec",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic negative control must fail with WorkLimitExceeded, got {quad_err:?}"
    );
    assert!(
        r_direct.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "ExpectZero must reject allocating specialization pass"
    );
    assert!(
        r_direct
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "Sublinear(1.5) must reject O(N) linear specialization pass"
    );
    Ok(())
}
