//! Adversarial audit regression suite, Rust-vs-selfhost lockstep parity, and 4-way
//! differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler symbols, `live_objects() == 0`) across:
//! 1. GPU lowering (`tiled_plan`, `dlpack_codec`, `quant`, `ozaki`)
//! 2. Exact arithmetic & core data structures (`zed-num`, `zed-ds`, `zed-hash`, `zed-intern`)
//! 3. Standard prelude (`zed/prelude/algebras.zed`, `zed/prelude/math.zed`)

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::gpu::dlpack::{
    DLPACK_FLAG_READ_ONLY, DLPACK_MAX_NDIM, DlDataType, DlDataTypeCode, DlDevice, DlDeviceType,
    DlPackError, build_dlpack_managed, encode_dlpack_words, verify_dlpack_words,
};
use zed_codegen::gpu::quant::{
    decode_e8m0, decode_fp8_e4m3fn, dequantize_mxfp8_block32, encode_e8m0, encode_fp8_e4m3fn,
    quantize_mxfp8_block32,
};
use zed_codegen::gpu::tiled::{
    GemmPlanRequest, GpuArch, TileSchedule, TiledGpuError, arch_limits, choose_bank_free_pad,
    compute_occupancy, plan_gemm_schedule, smem_col_conflicts,
};
use zed_driver::{
    DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential,
    verify_differential_with_mode,
};
use zed_ds::{BitSet, UnionFind};
use zed_hash::DetHasher;
use zed_intern::StringInterner;
use zed_num::{
    CanonF8E4M3Fn, CanonF32, CanonF64, CanonF128, Int, Rat, float_pow_int, iroot, isqrt,
    pack_sub_byte_signed, pack_t1_58_base3, parse_f64_str, parse_int_str, unpack_sub_byte_signed,
    unpack_t1_58_base3,
};
use zed_syntax::SyntaxMode;

type TestRes = Result<(), Box<dyn Error>>;

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(label: &str) -> Result<Self, Box<dyn Error>> {
        static NEXT: AtomicU64 = AtomicU64::new(1);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_r10_gpu_num_prelude_{label}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn selfhost_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost")
}

fn assert_four_way(tag_name: &str, src: &str, expected: &str) -> TestRes {
    let report = verify_differential(tag_name, src, &OracleConfig::default())?;
    assert_eq!(
        report.kernel_canonical, expected,
        "[{tag_name}] kernel mismatch"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, expected,
        "[{tag_name}] Pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "[{tag_name}] Post-PE JIT mismatch"
    );
    assert_eq!(
        report.aot_canonical, expected,
        "[{tag_name}] AOT ELF mismatch"
    );
    assert!(
        report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag_name}] AOT ELF {} B >= 1 MB",
        report.aot_size_bytes
    );
    Ok(())
}

fn copy_zed_tree(dir: &Path, base: &Path, dst_root: &Path) -> TestRes {
    for ent in fs::read_dir(dir)? {
        let p = ent?.path();
        if p.is_dir() {
            copy_zed_tree(&p, base, dst_root)?;
        } else if p.extension().is_some_and(|e| e == "zed") {
            let dst = dst_root.join(p.strip_prefix(base)?);
            if let Some(par) = dst.parent() {
                fs::create_dir_all(par)?;
            }
            fs::copy(&p, &dst)?;
        }
    }
    Ok(())
}

fn run_selfhost_4way(tag_name: &str, entry_src: &str, expected: &str) -> TestRes {
    let tmp = TempDirGuard::new(tag_name)?;
    fs::write(
        tmp.path().join("zed.manifest"),
        r#"version = "0.1.0";
compiler = "0.1.0";
"#,
    )?;
    let sh = fs::canonicalize(selfhost_root())?;
    for rel in [
        "codegen/gpu",
        "codegen/s1_core",
        "ds",
        "num",
        "rt",
        "span",
        "zir",
    ] {
        let src_dir = sh.join(rel);
        if src_dir.exists() {
            copy_zed_tree(&src_dir, &sh, tmp.path())?;
        }
    }
    let entry = tmp.path().join("entry.zed");
    fs::write(&entry, entry_src)?;
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let report = verify_differential_with_mode(
        tag_name,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(report.kernel_canonical, expected, "[{tag_name}] kernel");
    assert_eq!(report.jit_pre_pe_canonical, expected, "[{tag_name}] pre-PE");
    assert_eq!(
        report.jit_post_pe_canonical, expected,
        "[{tag_name}] post-PE"
    );
    assert_eq!(report.aot_canonical, expected, "[{tag_name}] AOT");
    assert!(report.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    Ok(())
}

#[test]
fn bug1_tiled_plan_overflow_smem_bypass_and_div_by_zero_fail_closed() -> TestRes {
    // 1a. `smem_col_conflicts` with huge pad must not overflow/panic in debug or wrap in release.
    let c = smem_col_conflicts(32, 32, u32::MAX - 16, 4)?;
    assert!((1..=32).contains(&c));

    // 1b. `plan_gemm_schedule` with huge `explicit_pad` must reject `SmemLimitExceeded`
    // rather than panicking in debug or wrapping `smem_bytes` past the limit check in release.
    let overflow_req = GemmPlanRequest {
        arch: GpuArch::AmpereSm86,
        mat_m: 128,
        mat_n: 128,
        mat_k: 128,
        batch_z: 1,
        tile_m: 16,
        tile_n: 16,
        tile_k: 16,
        elem_bytes: 4,
        double_buf: true,
        explicit_pad: Some(0x2000_0000),
    };
    assert!(
        matches!(
            plan_gemm_schedule(overflow_req),
            Err(TiledGpuError::SmemLimitExceeded { .. })
        ),
        "huge explicit_pad must fail closed with SmemLimitExceeded"
    );

    // 1c. `compute_occupancy` with large tiles must not overflow `u32` FLOP numerator,
    // and zero `tile_k` (`bytes_io == 0`) must return `arith_intensity_x100 == 0` instead of panicking.
    let large_sched = TileSchedule {
        arch: GpuArch::BlackwellSm100,
        grid_x: 1,
        grid_y: 1,
        grid_z: 1,
        block_x: 32,
        block_y: 32,
        tile_m: 256,
        tile_n: 256,
        tile_k: 512,
        stages: 1,
        pad_a: 1,
        pad_b: 1,
        smem_bytes: 65_536,
        bank_conflicts_a: 1,
        bank_conflicts_b: 1,
        k_tiles: 1,
    };
    let occ = compute_occupancy(&large_sched, 32, 4)?;
    assert_eq!(occ.arith_intensity_x100, 6400);

    let zero_k_sched = TileSchedule {
        tile_k: 0,
        ..large_sched
    };
    let occ_zero = compute_occupancy(&zero_k_sched, 32, 4)?;
    assert_eq!(occ_zero.arith_intensity_x100, 0);

    // 1d. `compute_occupancy` with overflowing `block_x * block_y` must fail closed (`RegLimitExceeded`).
    let huge_block = TileSchedule {
        block_x: 100_000,
        block_y: 100_000,
        ..large_sched
    };
    assert!(matches!(
        compute_occupancy(&huge_block, 32, 4),
        Err(TiledGpuError::RegLimitExceeded { .. })
    ));

    // 1e. Full arch, auto-pad, bank-conflict, and invalid-shape coverage for `tiled_plan`.
    assert_eq!(arch_limits(GpuArch::HopperSm90).smem_limit_bytes, 98_304);
    assert_eq!(arch_limits(GpuArch::Vulkan).smem_limit_bytes, 32_768);
    assert_eq!(
        smem_col_conflicts(0, 32, 0, 4),
        Err(TiledGpuError::InvalidTileShape)
    );
    assert_eq!(choose_bank_free_pad(32, 32, 3), 1);
    let ok_req = GemmPlanRequest {
        arch: GpuArch::HopperSm90,
        mat_m: 64,
        mat_n: 64,
        mat_k: 64,
        batch_z: 1,
        tile_m: 16,
        tile_n: 16,
        tile_k: 32,
        elem_bytes: 4,
        double_buf: false,
        explicit_pad: None,
    };
    let sched_ok = plan_gemm_schedule(ok_req)?;
    assert_eq!(sched_ok.stages, 1);
    assert_eq!(
        plan_gemm_schedule(GemmPlanRequest { mat_m: 0, ..ok_req }),
        Err(TiledGpuError::InvalidTileShape)
    );
    assert!(matches!(
        plan_gemm_schedule(GemmPlanRequest {
            tile_m: 32,
            tile_n: 32,
            tile_k: 32,
            explicit_pad: Some(0),
            ..ok_req
        }),
        Err(TiledGpuError::BankConflict { .. })
    ));
    assert_eq!(
        compute_occupancy(&sched_ok, 0, 4),
        Err(TiledGpuError::InvalidTileShape)
    );

    Ok(())
}

#[test]
fn bug2_dlpack_selfhost_rust_lockstep_invalid_shape_precedence() -> TestRes {
    // Rust returns `InvalidShape` when shape is negative or exceeds DLPACK_MAX_NDIM,
    // even when explicit `strides_in` is non-empty.
    let dev = DlDevice {
        device_type: DlDeviceType::Cpu,
        device_id: 0,
    };
    let dt = DlDataType {
        code: DlDataTypeCode::Float,
        bits: 32,
        lanes: 1,
    };
    assert_eq!(
        build_dlpack_managed(dev, dt, &[-1, 4], &[4, 1], 0, 64, 0),
        Err(DlPackError::InvalidShape)
    );
    let over_rank = vec![1i64; DLPACK_MAX_NDIM + 1];
    assert_eq!(
        build_dlpack_managed(dev, dt, &over_rank, &over_rank, 0, 64, 0),
        Err(DlPackError::InvalidShape)
    );

    // Selfhost `codegen.gpu.dlpack_codec.build_dlpack_managed` must return `#err(#invalidShape)`
    // (code 1), NOT `#err(#invalidStride)` (code 2).
    let src = r#"
import codegen.gpu.dlpack.{DlDataType, DlDevice, DlManagedTensorDesc, DlPackError};
import codegen.gpu.dlpack_codec.{build_dlpack_managed};

classify_err(res: #ok(DlManagedTensorDesc) | #err(DlPackError)) -> int = match res {
  #ok(_) -> 0,
  #err(#invalidShape) -> 1,
  #err(#invalidStride) -> 2,
  #err(_) -> 3,
};

main() -> (int, int) {
  dev = DlDevice(device_type: #cpu, device_id: 0);
  dt = DlDataType(code: #float, bits: 32, lanes: 1);
  r_neg = build_dlpack_managed(dev, dt, [-1, 4], [4, 1], 0, 64, 0);
  r_str = build_dlpack_managed(dev, dt, [2, 4], [-1, 1], 0, 64, 0);
  (classify_err(r_neg), classify_err(r_str))
}
"#;
    run_selfhost_4way("bug2_dlpack_shape_err", src, "tuple:(int:1,int:2)")?;

    // Wire round-trip + tamper rejection check.
    let mt = build_dlpack_managed(dev, dt, &[4, 8], &[], 0, 128, DLPACK_FLAG_READ_ONLY)?;
    let mut words = encode_dlpack_words(&mt);
    assert_eq!(verify_dlpack_words(&words, 128)?, 128);
    words[10] = 999;
    assert_eq!(
        verify_dlpack_words(&words, 128),
        Err(DlPackError::InvalidHeader)
    );
    Ok(())
}

#[test]
fn bug3_prelude_algebras_inv_and_div_overflow_underflow_safe_4way() -> TestRes {
    let src = r#"
main() -> (bool, bool, bool, bool, bool, bool) {
  big = complex(1.0e200, 1.0e200);
  tiny = complex(1.0e-200, 1.0e-200);
  ib = inv(big);
  it = inv(tiny);
  db = alg_div(big, big);
  dt = alg_div(tiny, tiny);
  qb = inv(quat4(1.0e200, 0.0, 0.0, 0.0));
  ot = inv(oct8(1.0e-200, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0));
  ok_ib = fabs(re(ib) - 5.0e-201) < 1.0e-213 && fabs(im(ib) + 5.0e-201) < 1.0e-213;
  ok_it = fabs(re(it) - 5.0e199) < 1.0e187 && fabs(im(it) + 5.0e199) < 1.0e187;
  ok_db = fabs(re(db) - 1.0) < 1.0e-12 && fabs(im(db)) < 1.0e-12;
  ok_dt = fabs(re(dt) - 1.0) < 1.0e-12 && fabs(im(dt)) < 1.0e-12;
  ok_qb = fabs(re(qb) - 1.0e-200) < 1.0e-212;
  ok_ot = fabs(re(ot) - 1.0e200) < 1.0e188;
  (ok_ib, ok_it, ok_db, ok_dt, ok_qb, ok_ot)
}
"#;
    assert_four_way(
        "bug3_algebras_inv_div",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn bug4_prelude_math_sign_propagates_nan_4way() -> TestRes {
    let src = r#"
main() -> (bool, bool, bool, bool) {
  nan = 0.0 / 0.0;
  s_nan = sign(nan);
  (s_nan != s_nan, sign(-3.5) == -1.0, sign(0.0) == 0.0, sign(7.25) == 1.0)
}
"#;
    assert_four_way(
        "bug4_math_sign_nan",
        src,
        "tuple:(bool:true,bool:true,bool:true,bool:true)",
    )
}

#[test]
fn pillar2_num_ds_hash_intern_adversarial_boundaries() -> TestRes {
    // 1. `Int` & `Rat` boundary cases (`i64::MIN`, `i128::MIN`, `isqrt`, `iroot`).
    let i64_min = Int::from(i64::MIN);
    assert_eq!(i64_min.neg(), Int::from(1i128 << 63));
    assert_eq!(i64_min.abs(), Int::from(1i128 << 63));
    assert_eq!(iroot(&i64_min, 3)?, Int::from(-2_097_152));
    assert!(isqrt(&Int::from(-1)).is_err());
    assert_eq!(parse_int_str("-9223372036854775808"), Some(i64_min.clone()));
    assert_eq!(parse_f64_str("-0.0").map(f64::to_bits), Some(1u64 << 63));
    assert_eq!(parse_f64_str("NaN"), None);
    assert_eq!(parse_f64_str("inf"), None);

    let r_neg = Rat::new(Int::from(-3), Int::from(-6))?;
    assert_eq!(r_neg, Rat::new(Int::from(1), Int::from(2))?);
    assert!(Rat::new(Int::from(1), Int::zero()).is_err());

    // 2. Float canonicalization, `-0.0`, `f128` single-step narrowing, `float_pow_int`, MXFP8.
    assert_eq!(
        CanonF64::from_bits(0xfff8_0000_0000_0001).to_bits(),
        CanonF64::new(f64::NAN).to_bits()
    );
    assert_eq!(
        CanonF32::from_bits(0xffc0_0001).to_bits(),
        CanonF32::new(f32::NAN).to_bits()
    );
    assert!(CanonF64::new(-0.0) < CanonF64::new(0.0));
    assert!(float_pow_int(f64::NAN, &Int::zero()).is_nan());
    assert_eq!(float_pow_int(-0.0, &Int::from(-3)), f64::NEG_INFINITY);
    assert_eq!(CanonF128::from_i64(i64::MIN).to_f64(), i64::MIN as f64);

    // FP8 E4M3FN saturation and MXFP8 block-32 non-finite rejection.
    assert_eq!(encode_fp8_e4m3fn(f32::INFINITY), 0x7e);
    assert_eq!(encode_fp8_e4m3fn(f32::NEG_INFINITY), 0xfe);
    assert_eq!(
        CanonF8E4M3Fn::from_f64_sat(f64::INFINITY).to_bits(),
        encode_fp8_e4m3fn(f32::INFINITY)
    );
    assert!(decode_fp8_e4m3fn(0x7f).is_nan());
    assert!(decode_e8m0(255).is_nan());
    assert_eq!(encode_e8m0(0)?, 127);
    let mut vals = [1.0f32; 32];
    let blk = quantize_mxfp8_block32(&vals)?;
    assert_eq!(dequantize_mxfp8_block32(&blk)[0], 1.0);
    vals[17] = f32::NAN;
    assert_eq!(
        quantize_mxfp8_block32(&vals),
        Err(TiledGpuError::NonFiniteInput)
    );

    // Sub-byte packed integer codecs.
    let s4 = [-8i16, -1, 0, 7, -5];
    assert_eq!(
        unpack_sub_byte_signed(4, &pack_sub_byte_signed(4, &s4)?, s4.len())?,
        s4
    );
    let trits = [-1i8, 0, 1, -1, 1, 0, -1];
    assert_eq!(
        unpack_t1_58_base3(&pack_t1_58_base3(&trits)?, trits.len())?,
        trits
    );

    // 3. `BitSet`, `UnionFind`, `DetHasher`, `StringInterner` determinism & edge cases.
    let mut bs_a = BitSet::new();
    let mut bs_b = BitSet::new();
    bs_a.insert(130);
    bs_a.remove(130);
    assert_eq!(bs_a, bs_b);
    bs_a.insert(63);
    bs_a.insert(64);
    bs_b.insert(64);
    assert!(!bs_a.is_subset(&bs_b));
    assert!(bs_b.is_subset(&bs_a));
    assert_eq!(bs_a.ones().collect::<Vec<_>>(), vec![63, 64]);

    let mut uf = UnionFind::with_len(4);
    uf.union(2, 0);
    uf.union(3, 1);
    assert_eq!(uf.find(999), 999);
    assert_eq!(uf.classes(), vec![vec![0, 2], vec![1, 3]]);

    assert_ne!(
        DetHasher::hash_one(&b"a"[..]),
        DetHasher::hash_one(&b"a\0"[..])
    );
    let mut interner = StringInterner::new();
    let s0 = interner.try_intern("zeta")?;
    let s1 = interner.try_intern("alpha")?;
    assert_eq!(interner.try_intern("zeta")?, s0);
    assert_eq!(
        interner.iter().collect::<Vec<_>>(),
        vec![(s0, "zeta"), (s1, "alpha")]
    );
    Ok(())
}
