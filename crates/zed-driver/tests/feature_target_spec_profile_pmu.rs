//! Two-axis `HostSpec × TargetProfile` specialization (§10.0):
//! Core-0 Hardware-PMU `1x -> 8x` scaling (`O(1)` `ExpectZero` on `plan_for_target`,
//! `O(n)` `ExpectZero` on `plan_for_target_set`, plus all 3 fail-closed negative controls)
//! and 4-way `< 1 MB` stripped AOT ELF lockstep parity for `zed/selfhost/stage/target_spec.zed`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};
use zed_stage::target_spec::{
    TargetProfile, host_linux_x86_64, plan_for_target, plan_for_target_set, preset_target_mcu_avr,
    preset_target_mcu_cortex_m, preset_target_mcu_rv32,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_target_spec_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[target_spec_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
fn target_spec_selfhost_4way_lockstep_and_stripped_elf() -> TestRes {
    let host = host_linux_x86_64();
    let rs_mcu = plan_for_target(host, preset_target_mcu_cortex_m())?;
    let rs_set = plan_for_target_set(
        host,
        &[preset_target_mcu_cortex_m(), preset_target_mcu_rv32()],
    )?;
    let want_sum = (rs_mcu.prune_mask as u64)
        .wrapping_add(rs_set.retained_backends as u64)
        .wrapping_add(rs_mcu.encode_canonical()[6] as u64)
        .wrapping_add(rs_set.encode_canonical()[6] as u64);

    let mirror_path = repo_root().join("zed/selfhost/stage/target_spec.zed");
    let mut src = fs::read_to_string(&mirror_path)?;
    src.push_str(
        r#"
main() -> int {
  h = host_linux_x86_64();
  p1 = match plan_for_target(h, preset_target_mcu_cortex_m()) {
    (p is SpecializationPlan) -> p.prune_mask + (plan_encode_canonical(p)[6] else #outOfBounds -> 0),
    _ -> -1,
  };
  p2 = match plan_for_target_set(h, [preset_target_mcu_cortex_m(), preset_target_mcu_rv32()]) {
    (p is SpecializationPlan) -> p.retained_backends + (plan_encode_canonical(p)[6] else #outOfBounds -> 0),
    _ -> -1,
  };
  p1 + p2
}
"#,
    );

    let want = format!("int:{want_sum}");
    let report = verify_differential_with_mode(
        "target_spec_selfhost",
        &src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode(
        "target_spec_selfhost",
        &src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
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
    }

    let elf_path = temp_elf_path("target_spec");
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
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    Ok(())
}

#[test]
fn pmu_target_spec_plan_o1_expect_zero_on_scaling_and_negative_controls() -> TestRes {
    let host = host_linux_x86_64();

    // 1. O(1) ExpectZero scaling on `plan_for_target`.
    let rep_o1 = check_scaling(
        "target_spec_plan_for_target_o1_expect_zero",
        64,
        5,
        |n| {
            let target = if n % 2 == 0 {
                preset_target_mcu_cortex_m()
            } else {
                preset_target_mcu_avr()
            };
            (host, target)
        },
        |&(h, t)| {
            let mut acc = 0u64;
            for _ in 0..512usize {
                if let Ok(plan) = plan_for_target(black_box(h), black_box(t)) {
                    acc = acc.wrapping_add(plan.canonical_fingerprint());
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 2. O(n) ExpectZero scaling over `n` single-target + set planning calls.
    let rep_on = check_scaling(
        "target_spec_plan_set_linear_expect_zero",
        64,
        5,
        |n| {
            let items: Vec<TargetProfile> = (0..n)
                .map(|i| match i % 3 {
                    0 => preset_target_mcu_cortex_m(),
                    1 => preset_target_mcu_avr(),
                    _ => preset_target_mcu_rv32(),
                })
                .collect();
            (host, items)
        },
        |(h, items)| {
            let mut acc = 0u64;
            for chunk in items.chunks(4) {
                if let Ok(plan) = plan_for_target_set(*h, chunk) {
                    acc = acc.wrapping_add(plan.canonical_fingerprint());
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_on, BytesExpectation::ExpectZero, 9.0, 1.5);

    // 3. Fail-closed negative controls: quadratic, ExpectZero allocation, and sublinear LCG.
    let quad = check_scaling(
        "target_spec_neg_quadratic_trap",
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "quadratic negative control must fail closed (got {quad:?})"
    );

    let alloc_violation = check_scaling_allocating(
        "target_spec_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| {
            let v = vec![1u64; n];
            keep(&v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "ExpectZero negative control must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "target_spec_neg_sublinear_lcg_trap",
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
    assert!(
        matches!(
            neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "sublinear LCG negative control must fail closed (got {neg_sub:?})"
    );
    Ok(())
}
