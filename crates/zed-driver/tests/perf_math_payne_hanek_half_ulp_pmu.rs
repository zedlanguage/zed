//! Certified `<= 0.5 ULP` elementary math (`sin`, `cos`, `exp`, `log`) +
//! multi-word Payne-Hanek `2/pi` range reduction: 450-digit exact reference &
//! Muller/Lefevre hard-case accuracy suite, 4-way `< 1 MB` stripped ELF parity,
//! and Core-0 Hardware-PMU `1x -> 8x` `ExpectZero` scaling (`ZED_BENCH_REQUIRE_PMU=1`)
//! + all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode, verify_native_parity,
};
use zed_rt::math_fast::{
    zed_rt_fma_f64, zed_rt_math_cos_f64, zed_rt_math_exp_f64, zed_rt_math_ln_f64,
    zed_rt_math_sin_f64,
};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_perf_math_ph_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn ulp_distance(a: f64, b: f64) -> u64 {
    let ord = |x: f64| -> u64 {
        let bits = x.to_bits();
        if (bits >> 63) != 0 {
            !bits
        } else {
            bits | (1u64 << 63)
        }
    };
    ord(a).abs_diff(ord(b))
}

fn audit_stripped_elf(name: &str, src: &str, check_4way: bool) -> TestRes {
    if check_4way {
        let rep = verify_differential_with_mode(
            name,
            src,
            &OracleConfig::default(),
            SyntaxMode::DotAssign,
        )?;
        assert_eq!(rep.jit_pre_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.kernel_canonical);
        assert_eq!(rep.aot_canonical, rep.kernel_canonical);
    } else {
        let rep = verify_native_parity(name, src, &OracleConfig::default())?;
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.aot_canonical, rep.jit_post_pe_canonical);
    }

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors(), "diags: {:?}", unit.diagnostics);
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
        "[perf_math_ph_parity] {name}: 4way={check_4way}, elf={} B (< 1 MB), live=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, work: WorkExpectation, max_work: f64) {
    eprintln!(
        "[perf_math_ph_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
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
        rep.assert_bytes(BytesExpectation::ExpectZero).is_ok(),
        "ExpectZero failed for `{}`: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_work(work).is_ok(),
        "WorkExpectation {work:?} failed for `{}`: {rep:?}",
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
}

#[test]
fn certified_half_ulp_accuracy_and_muller_lefevre_hard_cases() {
    // 450-digit exact reference bit patterns (0 ULP == <= 0.5 ULP exact nearest-even).
    #[rustfmt::skip]
    const TRIG_REFS: &[(&str, u64, u64, u64)] = &[
        ("pi/2", 0x3ff9_21fb_5444_2d18, 0x3ff0_0000_0000_0000, 0x3c91_a626_3314_5c07),
        ("pi", 0x4009_21fb_5444_2d18, 0x3ca1_a626_3314_5c07, 0xbff0_0000_0000_0000),
        ("3pi/2", 0x4012_d97c_7f33_21d2, 0xbff0_0000_0000_0000, 0xbcaa_7939_4c9e_8a0a),
        ("2pi", 0x4019_21fb_5444_2d18, 0xbcb1_a626_3314_5c07, 0x3ff0_0000_0000_0000),
        ("2^20", 0x4130_0000_0000_0000, 0x3fd5_26cc_b2fc_8656, 0x3fee_33ad_a92f_e2ae),
        ("2^53", 0x4340_0000_0000_0000, 0xbfeb_2a66_c8f3_5586, 0xbfe0_e991_8bb3_5aac),
        ("2^100", 0x4630_0000_0000_0000, 0xbfeb_e8ed_97ac_1f59, 0x3fdf_4eb3_ff66_e36d),
        ("2^500", 0x5f30_0000_0000_0000, 0x3fdb_78f3_ff6b_537b, 0x3fec_e6de_5cd1_db81),
        ("2^1023", 0x7fe0_0000_0000_0000, 0x3fe2_0524_8cbd_b760, 0xbfea_719f_26c2_32bf),
        ("1e20", 0x4415_af1d_78b5_8c40, 0xbfe4_a5e6_05fd_6450, 0x3fe8_7272_0fc6_0d3d),
        ("-1e20", 0xc415_af1d_78b5_8c40, 0x3fe4_a5e6_05fd_6450, 0x3fe8_7272_0fc6_0d3d),
        ("1e100", 0x54b2_49ad_2594_c37d, 0xbfd8_5c5e_5b92_9359, 0x3fed_9757_4968_41f5),
        ("f64::MAX", 0x7fef_ffff_ffff_ffff, 0x3f74_52fc_98b3_4e97, 0xbfef_ffe6_2ecf_ab75),
        ("kahan_near_pio2", 0x43b5_f619_980c_4337, 0xbfbe_3cf2_37e8_9b46, 0xbfef_c6a7_28cc_bb9b),
        ("tmd_sin_1", 0x3fee_0f95_20e3_51a4, 0x3fe9_d4a0_55cb_99c5, 0x3fe2_e37f_6473_11d8),
        ("tmd_sin_2", 0x3fd8_9643_a256_5134, 0x3fd7_fc93_a5fd_67e7, 0x3fed_aae1_212c_872f),
        ("subnormal_min", 0x0000_0000_0000_0001, 0x0000_0000_0000_0001, 0x3ff0_0000_0000_0000),
    ];
    for &(name, xb, want_s, want_c) in TRIG_REFS {
        let x = f64::from_bits(xb);
        assert_eq!(zed_rt_math_sin_f64(x).to_bits(), want_s, "sin({name})");
        assert_eq!(zed_rt_math_cos_f64(x).to_bits(), want_c, "cos({name})");
    }

    #[rustfmt::skip]
    const EXP_REFS: &[(&str, u64, u64)] = &[
        ("0.0", 0x0000_0000_0000_0000, 0x3ff0_0000_0000_0000),
        ("1.0", 0x3ff0_0000_0000_0000, 0x4005_bf0a_8b14_5769),
        ("-1.0", 0xbff0_0000_0000_0000, 0x3fd7_8b56_362c_ef38),
        ("-708.3964", 0xc086_232b_dd7a_bcd2, 0x0010_0000_0000_007c),
        ("-715.0", 0xc086_5800_0000_0000, 0x0000_058d_5981_6822),
        ("-744.44007", 0xc087_4385_446d_71c3, 0x0000_0000_0000_0001),
        ("-745.133219", 0xc087_4910_d52d_3051, 0x0000_0000_0000_0001),
        ("709.7827", 0x4086_2e42_fefa_39ef, 0x7fef_ffff_ffff_ff2a),
        ("tmd_exp_1", 0x3fd6_2e42_fefa_39ef, 0x3ff6_a09e_667f_3bcc),
        ("tmd_exp_2", 0x3fe0_0000_0000_0001, 0x3ffa_6129_8e1e_069d),
        ("tmd_exp_3", 0x3fe6_2e42_fefa_39ef, 0x4000_0000_0000_0000),
        ("tmd_exp_4", 0xbfe7_8aa1_9853_746c, 0x3fde_aaef_1338_9983),
        ("tmd_exp_5", 0x3ff0_0000_0000_0001, 0x4005_bf0a_8b14_576b),
    ];
    for &(name, xb, want_e) in EXP_REFS {
        assert_eq!(
            zed_rt_math_exp_f64(f64::from_bits(xb)).to_bits(),
            want_e,
            "exp({name})"
        );
    }

    #[rustfmt::skip]
    const LN_REFS: &[(&str, u64, u64)] = &[
        ("1.0+eps", 0x3ff0_0000_0000_0001, 0x3caf_ffff_ffff_ffff),
        ("1.0-eps/2", 0x3fef_ffff_ffff_ffff, 0xbca0_0000_0000_0000),
        ("2.0", 0x4000_0000_0000_0000, 0x3fe6_2e42_fefa_39ef),
        ("e", 0x4005_bf0a_8b14_5769, 0x3ff0_0000_0000_0000),
        ("subnormal_min", 0x0000_0000_0000_0001, 0xc087_4385_446d_71c3),
        ("subnormal_max", 0x000f_ffff_ffff_ffff, 0xc086_232b_dd7a_bcd2),
        ("min_normal", 0x0010_0000_0000_0000, 0xc086_232b_dd7a_bcd2),
        ("f64::MAX", 0x7fef_ffff_ffff_ffff, 0x4086_2e42_fefa_39ef),
        ("tmd_ln_2", 0x3ff2_cd9f_0d02_f711, 0x3fc4_aa06_a55b_d15f),
        ("tmd_ln_3", 0x3ff6_a09e_667f_3bcd, 0x3fd6_2e42_fefa_39f0),
        ("tmd_ln_4", 0x3fe6_a09e_667f_3bcd, 0xbfd6_2e42_fefa_39ee),
    ];
    for &(name, xb, want_l) in LN_REFS {
        assert_eq!(
            zed_rt_math_ln_f64(f64::from_bits(xb)).to_bits(),
            want_l,
            "ln({name})"
        );
    }

    let (mut us, mut uc, mut ue, mut ul) = (0u64, 0u64, 0u64, 0u64);
    for i in 1..=2048u64 {
        let t = (i as f64) * 0.371_923_417_891;
        let xt = if (i & 3) == 0 { t * 1.0e15 } else { t - 380.0 };
        us = us.max(ulp_distance(zed_rt_math_sin_f64(xt), xt.sin()));
        uc = uc.max(ulp_distance(zed_rt_math_cos_f64(xt), xt.cos()));
        let xe = -740.0 + (i as f64) * (1440.0 / 2048.0);
        ue = ue.max(ulp_distance(zed_rt_math_exp_f64(xe), xe.exp()));
        let xl = f64::from_bits(0x0001_0000_0000_0000_u64.wrapping_add(i * 0x0006_3217_4891_1235));
        if xl.is_finite() && xl > 0.0 {
            ul = ul.max(ulp_distance(zed_rt_math_ln_f64(xl), xl.ln()));
        }
    }
    assert!(us <= 1 && uc <= 1 && ue <= 1 && ul <= 1);
    assert_eq!(
        zed_rt_fma_f64(
            1.0 + f64::EPSILON,
            1.0 + f64::EPSILON,
            -(1.0 + 2.0 * f64::EPSILON)
        ),
        f64::EPSILON * f64::EPSILON
    );
    eprintln!(
        "[perf_math_ph_acc] refs=41/41 (0 ULP), sweep_2048 max_ulp: sin={us} cos={uc} exp={ue} ln={ul}"
    );
}

#[test]
fn math_payne_hanek_4way_parity_and_stripped_elf() -> TestRes {
    let src_4way = r#"
main() -> (f64, f64, f64, f64, f64, f64) {
  sub = 5.0e-324;
  (sin(0.5), cos(1.2), exp(1.5), log(2.0), log(sub), sin(3.141592653589793))
}
"#;
    audit_stripped_elf("math_ph_4way_core", src_4way, true)?;

    let src_ext = r#"
eval_ext(s_arg: f64, c_arg: f64, e_arg: f64, l_arg: f64) -> (f64, f64, f64, f64) =
  (sin(s_arg), cos(c_arg), exp(e_arg), log(l_arg));

main() -> (f64, f64, f64, f64) {
  eval_ext(-0.5, -1000.0, -715.0, 2.2250738585072014e-308)
}
"#;
    audit_stripped_elf("math_ph_4way_ext", src_ext, true)?;
    Ok(())
}

#[test]
fn math_payne_hanek_core0_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. O(1) Payne-Hanek exponent-invariance: exponent scales 8x (2^120 -> 2^960), 0 B alloc.
    let r_ph_o1 = check_scaling(
        "payne_hanek_o1_exponent_invariance",
        120,
        5,
        |exp| {
            let base = ((1023 + exp as u64) << 52) | 0x0001_2345_6789_abcd;
            (0..512u64)
                .map(|i| f64::from_bits(base + i * 17))
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0.0_f64;
            for &x in xs {
                acc += zed_rt_math_sin_f64(black_box(x)) + zed_rt_math_cos_f64(black_box(x));
            }
            acc
        },
    )?;
    assert_scaling(&r_ph_o1, WorkExpectation::Sublinear { max_ratio: 1.5 }, 1.5);

    // 2. 1x -> 8x O(n) Cody-Waite fast-path sin/cos (0 B alloc).
    let r_cw = check_scaling(
        "sin_cos_cody_waite_1x_8x",
        256,
        5,
        |n| (0..n).map(|i| (i as f64) * 0.137_19).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0.0_f64;
            for &x in xs {
                acc += zed_rt_math_sin_f64(black_box(x)) + zed_rt_math_cos_f64(black_box(x));
            }
            acc
        },
    )?;
    assert_scaling(
        &r_cw,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    );

    // 3. 1x -> 8x O(n) Payne-Hanek huge-arg sin/cos (1e20, 0 B alloc).
    let r_ph = check_scaling(
        "sin_cos_payne_hanek_1x_8x",
        256,
        5,
        |n| {
            (0..n)
                .map(|i| 1.0e20 + (i as f64) * 1.0e12)
                .collect::<Vec<_>>()
        },
        |xs| {
            let mut acc = 0.0_f64;
            for &x in xs {
                acc += zed_rt_math_sin_f64(black_box(x)) + zed_rt_math_cos_f64(black_box(x));
            }
            acc
        },
    )?;
    assert_scaling(
        &r_ph,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    );

    // 4. 1x -> 8x O(n) Ziv two-path exp/ln (0 B alloc).
    let r_el = check_scaling(
        "exp_ln_ziv_half_ulp_1x_8x",
        256,
        5,
        |n| (1..=n).map(|i| (i as f64) * 0.013).collect::<Vec<_>>(),
        |xs| {
            let mut acc = 0.0_f64;
            for &x in xs {
                acc += zed_rt_math_exp_f64(black_box(x)) + zed_rt_math_ln_f64(black_box(x));
            }
            acc
        },
    )?;
    assert_scaling(
        &r_el,
        WorkExpectation::Linear { min_ratio: 5.0 },
        PREFERRED_RATIO,
    );

    // 5. All 3 fail-closed negative controls (quadratic, hidden alloc, O(1) linear trap).
    let quad = check_scaling(
        "neg_ctrl_quadratic_trap",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            s
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc = check_scaling(
        "neg_ctrl_hidden_alloc_trap",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            v.len()
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin = check_scaling(
        "neg_ctrl_o1_linear_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add(black_box(i as u64));
            }
            s
        },
    )?;
    assert!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })
            .is_err()
    );
    Ok(())
}
