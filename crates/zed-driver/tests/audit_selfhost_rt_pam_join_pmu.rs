//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), direct Rust `zed-rt`
//! oracle cross-checks, and hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`)
//! + fail-closed negative controls for `zed/selfhost/rt/pam_join/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, build_aot,
    compile_workspace_file, inspect_elf64, verify_unit_differential,
};
use zed_rt::join::{
    OverlapKind, TrieRelation, canonical_half_open_ranges, intervals_overlap, leapfrog_triejoin,
    range_algebra_difference, range_algebra_intersect, range_algebra_union,
};
use zed_rt::pam::PamTree;
use zed_rt::pam_monoid::{SizeOnly, SumI64};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn pam_join_file(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/selfhost/rt/pam_join")
        .join(name)
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_selfhost_pam_join_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_workspace_4way_and_stripped_elf(name: &str, entry: &Path, want: &str) -> TestRes {
    let ws = compile_workspace_file(entry, PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "compile errors for `{name}`:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let mut unit = ws.compiled.ok_or("missing compiled unit")?;
    let report = verify_unit_differential(name, &mut unit, &OracleConfig::default())?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[selfhost_pam_join_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[selfhost_pam_join_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

#[test]
fn selfhost_rt_pam_ops_4way_oracle_parity_and_stripped_elf() -> TestRes {
    let pa: Vec<(i64, i64)> = (0..10).map(|i| (2 + i * 2, 2 + i * 2)).collect();
    let pb: Vec<(i64, i64)> = (0..10).map(|i| (6 + i * 2, 6 + i * 2)).collect();
    let ta: PamTree<i64, i64, SumI64> = PamTree::from_sorted_checked(pa)?;
    let tb: PamTree<i64, i64, SumI64> = PamTree::from_sorted_checked(pb)?;
    let rs = ta.range_summary(&4, &10);
    let ps = ta.prefix_summary(&6);
    let tu = PamTree::union_with(&ta, &tb, |_, a, b| a + b)?;
    let ti: PamTree<i64, i64, SumI64> = PamTree::intersect_with(&ta, &tb, |_, a, b| a + b)?;
    let td = PamTree::difference(&ta, &tb)?;
    let ts = PamTree::sym_diff(&ta, &tb)?;
    assert_eq!((td.len(), ts.len()), (2, 4));
    audit_workspace_4way_and_stripped_elf(
        "selfhost_rt_pam_ops",
        &pam_join_file("parity_pam_ops.zed"),
        &format!("int:{}", tu.len()),
    )?;
    audit_workspace_4way_and_stripped_elf(
        "selfhost_rt_pam_join3",
        &pam_join_file("parity_pam_join3.zed"),
        &format!("int:{}", ti.len()),
    )?;
    let summary_chk = rs * 100 + ps;
    audit_workspace_4way_and_stripped_elf(
        "selfhost_rt_pam_summary",
        &pam_join_file("parity_pam_summary.zed"),
        &format!("int:{summary_chk}"),
    )
}

#[test]
fn selfhost_rt_join_suite_4way_oracle_parity_and_stripped_elf() -> TestRes {
    let mut no_budget = None;
    let ra = canonical_half_open_ranges(&[(1i64, 5), (4, 8)], &mut no_budget)?;
    let rb = canonical_half_open_ranges(&[(3i64, 6), (10, 12)], &mut no_budget)?;
    let ru = range_algebra_union(&ra, &rb, &mut no_budget)?;
    let ri = range_algebra_intersect(&ra, &rb, &mut no_budget)?;
    let rd = range_algebra_difference(&ra, &rb, &mut no_budget)?;
    let ov = i64::from(
        intervals_overlap(&1i64, &5, &5, &8, OverlapKind::Closed)
            && !intervals_overlap(&1i64, &5, &5, &8, OverlapKind::HalfOpen),
    );
    let edges = vec![vec![1i64, 2], vec![2, 3], vec![1, 3], vec![2, 4]];
    let r1 = TrieRelation::from_tuples(vec![0, 1], edges.clone())?;
    let r2 = TrieRelation::from_tuples(vec![1, 2], edges.clone())?;
    let r3 = TrieRelation::from_tuples(vec![0, 2], edges)?;
    let tris = leapfrog_triejoin(3, &[&r1, &r2, &r3])?;
    assert_eq!(tris, vec![vec![1i64, 2, 3]]);

    let oracle_chk = 15 * 10_000
        + ov * 1_000
        + (tris.len() as i64) * 100
        + (ru.len() as i64) * 10
        + (ri.len() as i64)
        + (rd.len() as i64);

    audit_workspace_4way_and_stripped_elf(
        "selfhost_rt_join_suite",
        &pam_join_file("parity_join_suite.zed"),
        &format!("int:{oracle_chk}"),
    )
}

#[test]
fn pmu_selfhost_rt_pam_join_1x_to_8x_and_negative_controls() -> TestRes {
    let ws = compile_workspace_file(
        &pam_join_file("bench_pam_union.zed"),
        PackageConfig::default(),
    )?;
    assert!(
        !ws.has_errors(),
        "compile errors for bench_pam_union:\n{}",
        ws.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let unit = ws.compiled.ok_or("missing compiled unit")?;
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_pam_union")
        .ok_or("missing bench_pam_union")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "selfhost_rt_pam_union_jit_32_to_256",
        32,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(&rep_alloc, BytesExpectation::MustAllocate, 10.5, 10.5);

    let rep_zero = check_scaling(
        "selfhost_rt_interval_overlap_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let lo = (n + i) as i64;
                if intervals_overlap(&lo, &(lo + 4), &(lo + 2), &(lo + 6), OverlapKind::HalfOpen) {
                    acc = acc.wrapping_add(1);
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "selfhost_rt_pam_join_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(
        quad,
        Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5
    ));

    let alloc_violation = check_scaling_allocating(
        "selfhost_rt_pam_join_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v: PamTree<i64, i64, SizeOnly> =
                PamTree::from_sorted_checked((0..n).map(|i| (i as i64, i as i64)))
                    .unwrap_or_default();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let neg_sub = check_scaling(
        "selfhost_rt_pam_join_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
