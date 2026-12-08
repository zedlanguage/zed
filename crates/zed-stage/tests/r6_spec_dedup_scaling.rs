//! Strict hardware-PMU `1x -> 8x` scaling benchmarks for
//! `R6-00b/spec-dedup` using `zed-benchkit` (`ZED_BENCH_REQUIRE_PMU=1`,
//! `--profile bench-test -- --test-threads=1`, `<= 9.0x` preferred ratio on
//! BOTH `RetiredInstructions` and `CountingAllocator` heap bytes, `O(1)`
//! `<= 1.5x` & `ExpectZero (0 -> 0 B)` for `SpecDedupTable` lookups and
//! `spec_changed` early-cutoff checks, zero setup/drop noise inside measured
//! closures, and negative controls proving every check can fail).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_fresh,
};
use zed_check::{ElaboratedUnit, standard_prelude_with_collections};
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_resolve::{DefId, ResolvedUnit, resolve_unit};
use zed_span::FileId;
use zed_stage::{
    CanonicalSpecId, DeduplicatedSpecUnit, ResidualZir, SpecArg, SpecDedupInput, SpecKey,
    StageLimits, StagedUnit, build_residual_zir, compile_parsed_unit_interleaved,
    compile_unit_interleaved, compute_spec_key, deduplicate_specializations, key_spec_changed,
    spec_changed,
};
use zed_syntax::ast::Decl;
use zed_syntax::{ParseOutput, parse_module};
use zed_zir::{ConstVal, FuncId};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn gen_dedup_unit_src(n: usize) -> String {
    let mut src = String::with_capacity(n * 190 + 128);
    for i in 0..n {
        let _ = writeln!(
            src,
            "f_{i}(mode: int, x: int) -> int = if mode > 0 {{ x + {k} }} else {{ log <- Utf8String(x); x }};\n\
             a_{i}(x: int) -> int = f_{i}(1, x);\n\
             b_{i}(x: int) -> int = f_{i}(2, x);",
            k = i + 1
        );
    }
    let _ = writeln!(src, "main() -> int = a_0(1) + b_0(2);");
    src
}

struct ParsedFixture {
    parsed: ParseOutput,
    resolved: ResolvedUnit,
    interner: Interner,
    n: usize,
}

fn prepare_parsed(src: &str, n: usize) -> ParsedFixture {
    let mut interner = Interner::new();
    let parsed = parse_module(FileId(0), src, &mut interner);
    let prelude = standard_prelude_with_collections(&mut interner);
    let resolved = resolve_unit(&parsed.arena, &parsed.top_decls, &interner, &prelude);
    ParsedFixture {
        parsed,
        resolved,
        interner,
        n,
    }
}

struct DirectDedupFixture {
    staged: StagedUnit,
    elab: ElaboratedUnit,
    base_res: ResidualZir,
    settled_fn_consts: FastHashMap<FuncId, ConstVal>,
    interner: Interner,
    n: usize,
}

fn prepare_direct_dedup(src: &str, n: usize) -> Option<DirectDedupFixture> {
    let mut interner = Interner::new();
    let staged =
        compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default()).ok()?;
    let elab = staged.elaborated.clone()?;
    let settled_fn_consts = FastHashMap::default();
    let base_res = build_residual_zir(&elab.module, &settled_fn_consts, &interner).ok()?;
    Some(DirectDedupFixture {
        staged,
        elab,
        base_res,
        settled_fn_consts,
        interner,
        n,
    })
}

struct LookupFixture {
    prev: DeduplicatedSpecUnit,
    next: DeduplicatedSpecUnit,
    keys: Vec<SpecKey>,
    ids: Vec<CanonicalSpecId>,
}

fn find_fn_defs(staged: &StagedUnit, interner: &Interner, n: usize) -> Vec<DefId> {
    let mut by_name: FastHashMap<String, DefId> = FastHashMap::default();
    for &raw_id in &staged.parsed.top_decls {
        let mut did = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = staged.parsed.arena.decl(did) {
            did = *decl;
        }
        if let Some(Decl::Function { name, .. }) = staged.parsed.arena.decl(did)
            && let Some(text) = interner.resolve(*name)
            && text.starts_with("f_")
            && let Some(def) = staged.resolved.decl_def(did)
        {
            by_name.insert(text.to_owned(), def);
        }
    }
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        if let Some(&d) = by_name.get(&format!("f_{i}")) {
            out.push(d);
        }
    }
    out
}

fn build_lookup_fixture(n: usize) -> Option<LookupFixture> {
    let src = gen_dedup_unit_src(n);
    let mut interner = Interner::new();
    let staged =
        compile_unit_interleaved(FileId(0), &src, &mut interner, StageLimits::default()).ok()?;
    let defs = find_fn_defs(&staged, &interner, n);
    let mut keys = Vec::with_capacity(defs.len());
    let mut ids = Vec::with_capacity(defs.len());
    for &d in &defs {
        let k = compute_spec_key(
            d,
            &[
                SpecArg::Const(ConstVal::Int(zed_num::Int::from(1))),
                SpecArg::Dynamic,
            ],
            &interner,
        );
        keys.push(k);
        if let Some(cid) = staged.spec_dedup.table.lookup_key(k) {
            ids.push(cid);
        }
    }
    let prev = staged.spec_dedup.clone();
    let next = staged.spec_dedup;
    Some(LookupFixture {
        prev,
        next,
        keys,
        ids,
    })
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
fn r6_spec_dedup_pmu_scaling_and_negative_controls() -> TestRes {
    let src_s = gen_dedup_unit_src(64);
    let src_l = gen_dedup_unit_src(512);

    // 1. Direct `deduplicate_specializations` scaling across N = 64 -> 512 (2N clones -> N shared).
    let r_direct = check_scaling_fresh(
        "r6_spec_dedup_post_fold_direct_64_to_512",
        64,
        3,
        |n| prepare_direct_dedup(if n == 64 { &src_s } else { &src_l }, n),
        |opt_fix| {
            assert!(opt_fix.is_some(), "direct dedup fixture preparation failed");
            if let Some(mut fix) = opt_fix {
                let input = SpecDedupInput {
                    pre_spec: &fix.elab.module,
                    func_ids: &fix.elab.func_ids,
                    base_residual: &fix.base_res,
                    spec: &fix.staged.spec,
                    ast: &fix.staged.parsed.arena,
                    top_decls: &fix.staged.parsed.top_decls,
                    resolved: &fix.staged.resolved,
                    typed: &fix.staged.typed,
                    settled_fn_consts: &fix.settled_fn_consts,
                    extra_impure: &[],
                };
                let out =
                    deduplicate_specializations(&input, StageLimits::default(), &mut fix.interner);
                assert!(out.is_ok(), "dedup failed: {:?}", out.as_ref().err());
                if let Ok((_, ref dedup)) = out {
                    assert_eq!(dedup.clones_before, fix.n * 2);
                    assert_eq!(dedup.shared_after, fix.n);
                    assert_eq!(dedup.duplicates_eliminated, fix.n);
                }
                // Return owned fixture + output so Drop runs strictly outside the PMU window.
                return black_box(Some((out, fix)));
            }
            black_box(None)
        },
    )?;
    assert_linear_report(&r_direct)?;

    // 2. End-to-end `compile_parsed_unit_interleaved` with 2-to-1 post-fold dedup (64 -> 512).
    let r_e2e = check_scaling_fresh(
        "r6_spec_dedup_interleaved_e2e_64_to_512",
        64,
        3,
        |n| prepare_parsed(if n == 64 { &src_s } else { &src_l }, n),
        |mut prep| {
            let staged = compile_parsed_unit_interleaved(
                prep.parsed,
                prep.resolved,
                None,
                &mut prep.interner,
                StageLimits::default(),
            );
            assert!(staged.is_ok(), "e2e compile failed");
            if let Ok(ref s) = staged {
                assert_eq!(s.spec_dedup.clones_before, prep.n * 2);
                assert_eq!(s.spec_dedup.shared_after, prep.n);
                assert_eq!(s.spec_dedup.duplicates_eliminated, prep.n);
            }
            black_box((staged, prep.interner))
        },
    )?;
    assert_linear_report(&r_e2e)?;

    // 3. O(1) zero-allocation `SpecDedupTable` lookup & `spec_changed` early-cutoff (64 -> 512).
    let r_o1 = check_scaling(
        "r6_spec_dedup_table_lookup_and_early_cutoff_o1_64_to_512",
        64,
        5,
        build_lookup_fixture,
        |opt_fix| {
            assert!(opt_fix.is_some(), "lookup fixture preparation failed");
            let mut hits = 0usize;
            if let Some(fix) = opt_fix.as_ref() {
                let mask = fix.keys.len() - 1;
                let imask = fix.ids.len() - 1;
                for step in 0..4096usize {
                    let k = fix.keys[step & mask];
                    let cid = fix.ids[step & imask];
                    if let Some(found) = fix.prev.table.lookup_key(k)
                        && let Some(h) = fix.prev.table.canonical_hash(found)
                        && fix.prev.table.lookup_hash(h) == Some(found)
                    {
                        hits += 1;
                    }
                    if !key_spec_changed(&fix.prev.table, &fix.next.table, k) {
                        hits += 1;
                    }
                    if !spec_changed(fix.prev.table.entry(cid), fix.next.table.entry(cid)) {
                        hits += 1;
                    }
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

    // 4. Negative controls proving work-cap, ExpectZero, and Sublinear guards can fail.
    let quad_err = check_scaling(
        "neg_control_quadratic_spec_dedup",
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
        "ExpectZero must reject allocating deduplication pass"
    );
    assert!(
        r_direct
            .assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err(),
        "Sublinear(1.5) must reject O(N) linear deduplication pass"
    );
    Ok(())
}
