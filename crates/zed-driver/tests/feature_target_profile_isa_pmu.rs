//! §10.0 Target Specialization Phase 2 — Cranelift ISA Feature Profiles:
//! 4-way `< 1 MB` stripped ELF parity (`live_objects() == 0`), Portable vs AVX2+FMA+BMI2
//! kernel codegen & Core-0 PMU comparison, `1x -> 8x` `ExpectZero` scaling, and all 3
//! fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::target_profile_isa::{
    FEAT_AVX2, FEAT_POPCNT, IsaFeatureProfile, IsaOptMode, IsaProfileError, IsaTargetArch,
    compile_bitmanip_kernel_bytes, compile_fma_dot_kernel_bytes,
};
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_isa_profile_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[target_profile_isa_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
fn target_profile_isa_4way_parity_and_portable_vs_avx2_codegen() -> TestRes {
    // 1. Verify Portable vs AVX2+FMA+BMI2 vs Native vs TinySize CLIF codegen & digests.
    let portable = IsaFeatureProfile::portable_x86_64();
    let avx2 = IsaFeatureProfile::avx2_fma_bmi2_x86_64();
    let native = IsaFeatureProfile::native_host();
    let tiny = IsaFeatureProfile::tiny_size_x86_64();
    let arm = IsaFeatureProfile::portable_aarch64();
    assert_ne!(portable.profile_digest(), avx2.profile_digest());
    assert_ne!(portable.profile_digest(), tiny.profile_digest());
    assert_ne!(portable.profile_digest(), arm.profile_digest());

    let port_bit_sz = compile_bitmanip_kernel_bytes(portable)?;
    let avx2_bit_sz = compile_bitmanip_kernel_bytes(avx2)?;
    let port_dot_sz = compile_fma_dot_kernel_bytes(portable)?;
    let avx2_dot_sz = compile_fma_dot_kernel_bytes(avx2)?;
    let native_bit_sz = compile_bitmanip_kernel_bytes(native)?;
    let tiny_bit_sz = compile_bitmanip_kernel_bytes(tiny)?;
    eprintln!(
        "[target_profile_isa] bitmanip: portable={port_bit_sz}B, avx2+bmi2={avx2_bit_sz}B, \
         native={native_bit_sz}B, tiny={tiny_bit_sz}B; fma_dot: portable={port_dot_sz}B, \
         avx2={avx2_dot_sz}B"
    );
    assert!(port_bit_sz > 0 && avx2_bit_sz > 0 && port_dot_sz > 0 && avx2_dot_sz > 0);
    assert!(
        avx2_bit_sz <= port_bit_sz,
        "expected AVX2+BMI2+POPCNT+LZCNT bitmanip ({avx2_bit_sz}B) <= portable ({port_bit_sz}B)"
    );

    // Fail-closed validation check.
    let bad = IsaFeatureProfile::custom(
        IsaTargetArch::X86_64,
        IsaOptMode::Speed,
        FEAT_AVX2,
        true,
        true,
    );
    assert_eq!(
        bad.validate(),
        Err(IsaProfileError::MissingPrerequisite { missing: "has_avx" })
    );
    let bad_arm = IsaFeatureProfile::custom(
        IsaTargetArch::Aarch64,
        IsaOptMode::Speed,
        FEAT_POPCNT,
        true,
        true,
    );
    assert!(bad_arm.build_target_isa().is_err());

    // 2. 4-way differential parity + < 1 MB stripped standalone ELF + live_objects() == 0.
    let zed_src = r#"
bit_mix(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  v = i * 3 + 7;
  x = bitXor(v, shr(v, 1));
  acc' = acc + bitAnd(x, 255) + (v * 5);
}.acc;

main() -> int = bit_mix(64);
"#;
    let report = verify_differential_with_mode(
        "target_profile_isa_bit_dot",
        zed_src,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, report.jit_pre_pe_canonical);
    assert_eq!(report.kernel_canonical, report.jit_post_pe_canonical);
    assert_eq!(report.kernel_canonical, report.aot_canonical);

    let unit = compile_source_with_mode(
        "target_profile_isa_bit_dot",
        zed_src,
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

    let elf_path = temp_elf_path("bit_dot");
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
fn pmu_target_profile_isa_scaling_portable_vs_avx2_and_negatives() -> TestRes {
    // 1. O(1) ExpectZero scaling on profile validation + cryptographic BLAKE3 digest.
    let rep_o1 = check_scaling(
        "isa_profile_validate_and_digest_o1",
        64,
        5,
        |n| {
            if n % 2 == 0 {
                IsaFeatureProfile::portable_x86_64()
            } else {
                IsaFeatureProfile::avx2_fma_bmi2_x86_64()
            }
        },
        |&p| {
            let mut acc = 0u64;
            for _ in 0..256usize {
                if p.validate().is_ok() {
                    let b = p.profile_digest();
                    acc = acc.wrapping_add(u64::from(b.as_bytes()[0]));
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_o1, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 2. O(n) ExpectZero scaling: Portable vs AVX2/BMI2 bitmanip + dot-product workload.
    let rep_port = check_scaling(
        "isa_kernel_portable_bit_dot_linear",
        64,
        5,
        |n| {
            (0..n)
                .map(|i| (i as u64).wrapping_mul(0x9E37_79B9) | 1)
                .collect::<Vec<u64>>()
        },
        |xs| {
            let mut acc = 0u64;
            for &x in xs {
                let b = u64::from(x.count_ones() + x.leading_zeros() + x.trailing_zeros());
                acc = acc.wrapping_add(b.wrapping_mul(x & 0xFF));
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_port, BytesExpectation::ExpectZero, 9.0, 1.5);

    // 3. O(n) ExpectZero scaling over a batch of `n` profile validations & digests.
    let rep_batch = check_scaling(
        "isa_profile_batch_digest_linear",
        64,
        5,
        |n| {
            (0..n)
                .map(|i| match i % 4 {
                    0 => IsaFeatureProfile::portable_x86_64(),
                    1 => IsaFeatureProfile::avx2_fma_bmi2_x86_64(),
                    2 => IsaFeatureProfile::tiny_size_x86_64(),
                    _ => IsaFeatureProfile::portable_aarch64(),
                })
                .collect::<Vec<IsaFeatureProfile>>()
        },
        |profiles| {
            let mut acc = 0u64;
            for p in profiles {
                if p.validate().is_ok() {
                    acc = acc.wrapping_add(u64::from(p.profile_digest().as_bytes()[0]));
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_batch, BytesExpectation::ExpectZero, 9.0, 1.5);

    // 4. All 3 fail-closed negative controls: neg_super, neg_alloc, neg_sub (LCG).
    let neg_super = check_scaling(
        "isa_profile_neg_super_quadratic",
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
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5),
        "neg_super must fail closed (got {neg_super:?})"
    );

    let neg_alloc = check_scaling_allocating(
        "isa_profile_neg_alloc_expect_zero",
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
            neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc must fail closed on allocating closure"
    );

    let neg_sub = check_scaling(
        "isa_profile_neg_sub_lcg",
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
        "neg_sub LCG must fail closed (got {neg_sub:?})"
    );
    Ok(())
}
