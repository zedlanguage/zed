//! Adversarial 4-way differential parity & Rust-vs-Selfhost lockstep audit for
//! Zed's 15-float & sub-byte integer family (`zed-kernel == Pre-PE JIT ==
//! Post-PE JIT == stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` RPATH,
//! `0` debug bytes, `live_objects() == 0`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::gpu::quant::quantize_mxfp8_block32;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_num::{CANON_F128_NAN_BITS, FloatFormat};
use zed_rt::{DEFAULT_STACK_LIMIT, RtContext};

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_r10_float15_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn strip_imports(text: &str) -> String {
    text.lines()
        .filter(|line| !line.trim_start().starts_with("import "))
        .collect::<Vec<_>>()
        .join("\n")
}

fn audit_4way_and_elf(name: &str, src: &str, want_canonical: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want_canonical);
    assert_eq!(report.jit_pre_pe_canonical, want_canonical);
    assert_eq!(report.jit_post_pe_canonical, want_canonical);
    assert_eq!(report.aot_canonical, want_canonical);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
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
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    Ok(())
}

#[test]
fn adversarial_15_float_casts_and_subbyte_4way_differential_parity() -> TestRes {
    let src = r#"
check_subbyte(a: i1, b: u1, c: i4, d: u4, e: i7, f: u7, t: t1_58) -> int =
  a + b + c + d + e + f + t;

main() -> int {
  x_f4 = f4e2m1(1.75);
  x_f4_clamp = f4e2m1(999.0);
  x_f6a = f6e2m3(999.0);
  x_f6b = f6e3m2(-999.0);
  x_f8fn = f8e4m3fn(448.0);
  x_fnuz_z = f8e4m3fnuz(-0.0);
  x_e5_fnuz = f8e5m2fnuz(-0.0);
  x_e8_odd = e8m0(1.5);
  x_e8_even = e8m0(3.0);
  x_f16 = f16(1.5);
  x_bf16 = bf16(2.5);
  x_tf32 = tf32(3.5);
  x_f32 = f32(4.5);
  x_f64 = f64(5.5);
  x_f128 = f128(6.5);
  sb = check_subbyte(-1, 1, -8, 15, -64, 127, -1);
  ok_f4 = if x_f4 == 2.0 && x_f4_clamp == 6.0 then 1 else 0;
  ok_f6 = if x_f6a == 7.5 && x_f6b == -28.0 then 1 else 0;
  ok_f8 = if x_f8fn == 448.0 && x_fnuz_z == 0.0 && x_e5_fnuz == 0.0 then 1 else 0;
  ok_e8 = if x_e8_odd == 2.0 && x_e8_even == 2.0 then 1 else 0;
  ok_wide = if x_f16 == 1.5 && x_bf16 == 2.5 && x_tf32 == 3.5
    && x_f32 == 4.5 && x_f64 == 5.5 && x_f128 == 6.5 then 1 else 0;
  sb + ok_f4 * 1000 + ok_f6 * 100 + ok_f8 * 10 + ok_e8 * 2 + ok_wide
}
"#;
    assert_eq!(FloatFormat::ALL.len(), 15);
    assert_eq!(CANON_F128_NAN_BITS, 65535u128 << 111);
    for fmt in FloatFormat::ALL {
        let sp = fmt.spec();
        assert!(sp.total_bits >= 4 && sp.total_bits <= 128);
        assert!(sp.exp_bits >= 2 && sp.exp_bits <= 15);
        assert_eq!(
            sp.is_fnuz,
            matches!(fmt, FloatFormat::F8E4M3Fnuz | FloatFormat::F8E5M2Fnuz)
        );
        assert_eq!(sp.has_signed_zero, !sp.is_fnuz && fmt != FloatFormat::E8M0);
        assert_eq!(
            sp.has_nan,
            !matches!(
                fmt,
                FloatFormat::F4E2M1 | FloatFormat::F6E2M3 | FloatFormat::F6E3M2
            )
        );
        assert_eq!(
            sp.has_inf,
            matches!(
                fmt,
                FloatFormat::F128
                    | FloatFormat::F64
                    | FloatFormat::F32
                    | FloatFormat::Tf32
                    | FloatFormat::F16
                    | FloatFormat::Bf16
                    | FloatFormat::F8E4M3
                    | FloatFormat::F8E5M2
            )
        );
        assert_eq!(FloatFormat::from_tag(fmt.tag()), Some(fmt));
        assert!(sp.storage_bits >= sp.total_bits);
    }
    assert_eq!(FloatFormat::F128.spec().canon_nan_bits, CANON_F128_NAN_BITS);
    assert_eq!(FloatFormat::F8E4M3Fn.spec().canon_nan_bits, 127);
    assert_eq!(FloatFormat::F8E4M3Fnuz.spec().canon_nan_bits, 128);
    assert_eq!(FloatFormat::F8E5M2Fnuz.spec().canon_nan_bits, 128);
    assert_eq!(FloatFormat::E8M0.spec().canon_nan_bits, 255);
    audit_4way_and_elf("adversarial_15_float_subbyte", src, "int:1182")
}

#[test]
fn selfhost_low_float_f128_nan_and_quant_mxfp8_lockstep_parity() -> TestRes {
    let root = repo_root();

    // 1. Verify selfhost `domains/low_float.zed` all 15 format specs & f128 canon_nan_bits lockstep.
    let lf_src = fs::read_to_string(root.join("zed/selfhost/domains/low_float.zed"))?;
    let lf_harness = format!(
        "{}\nmain() -> int {{\n\
           ok_f128 = float_format_spec(#f128).canon_nan_bits == shl(65535, 111);\n\
           ok_fn = float_format_spec(#f8e4m3fn).canon_nan_bits == 127;\n\
           ok_fnuz = float_format_spec(#f8e4m3fnuz).canon_nan_bits == 128\n\
           && float_format_spec(#f8e5m2fnuz).canon_nan_bits == 128;\n\
           ok_e8 = float_format_spec(#e8m0).canon_nan_bits == 255;\n\
           if ok_f128 && ok_fn && ok_fnuz && ok_e8 then 1 else 0\n\
         }}\n",
        strip_imports(&lf_src),
    );
    audit_4way_and_elf("selfhost_f128_canon_nan_lockstep", &lf_harness, "int:1")?;

    // 2. Verify selfhost `codegen/gpu/quant.zed::quantize_mxfp8_block32` matches Rust bit-for-bit
    //    on the adversarial near-power-of-2 value 7.9999995_f32 (0x40ff_ffff) + negative controls.
    let quant_src = fs::read_to_string(root.join("zed/selfhost/codegen/gpu/quant.zed"))?;
    let mut vals = [0.0_f32; 32];
    vals[0] = f32::from_bits(0x40ff_ffff);
    vals[1] = -vals[0];
    vals[2] = 1.5_f32;
    let rust_q = quantize_mxfp8_block32(&vals)?;
    let want_sig = i64::from(rust_q.e8m0_scale) * 1_000_000
        + i64::from(rust_q.payload[0]) * 1_000
        + i64::from(rust_q.payload[1]);

    let v0_exact = f64::from(vals[0]);
    let mut arr_elems = vec![
        format!("{v0_exact:?}"),
        format!("{:?}", -v0_exact),
        "1.5".to_owned(),
    ];
    arr_elems.resize(32, "0.0".to_owned());
    let quant_harness = format!(
        "type TiledGpuError = #invalidTileShape | #nonFiniteInput | #quantPolicyRejected(Utf8String);\n\
         f64_to_bits(x: f64) -> int = if x < 0.0 || (x == 0.0 && 1.0 / x < 0.0) then shl(1, 63) else 0;\n\
         {}\n\
         main() -> int {{\n\
           vs = [{}];\n\
           bad_len = match quantize_mxfp8_block32([1.0, 2.0]) {{ #ok(_) -> 0, #err(_) -> 1 }};\n\
           sig = match quantize_mxfp8_block32(vs) {{\n\
             #ok(blk) -> blk.e8m0_scale * 1000000\n\
               + (blk.payload[0] else #outOfBounds -> 0) * 1000\n\
               + (blk.payload[1] else #outOfBounds -> 0),\n\
             #err(_) -> -1,\n\
           }};\n\
           sig + bad_len\n\
         }}\n",
        strip_imports(&quant_src),
        arr_elems.join(", "),
    );
    audit_4way_and_elf(
        "selfhost_quant_mxfp8_lockstep",
        &quant_harness,
        &format!("int:{}", want_sig + 1),
    )
}

#[test]
fn float_format_and_int_width_metadata_invariants_across_all_types() {
    use zed_num::{IntWidth, OverflowMode};

    for fmt in FloatFormat::ALL {
        let sp = fmt.spec();
        assert_eq!(sp.format, fmt);
        assert!(sp.mant_bits <= 112);
        assert!(sp.bias >= 1 && sp.bias <= 16383);
        let z = fmt.round_f64(0.0, OverflowMode::Saturate);
        assert!(z.is_finite());
        let p_half = fmt.round_f64(0.5, OverflowMode::Saturate);
        assert_eq!(p_half, 0.5);
        let p1 = fmt.round_f64(1.0, OverflowMode::Saturate);
        assert_eq!(p1, 1.0);
        let p2 = fmt.round_f64(2.0, OverflowMode::Saturate);
        assert_eq!(p2, 2.0);
        let p4 = fmt.round_f64(4.0, OverflowMode::Saturate);
        assert_eq!(p4, 4.0);
        let p4_ns = fmt.round_f64(4.0, OverflowMode::NonSaturate);
        assert_eq!(p4_ns, 4.0);
        let neg = fmt.round_f64(-1.0, OverflowMode::Saturate);
        if fmt == FloatFormat::E8M0 {
            assert!(neg.is_nan());
        } else {
            assert_eq!(neg, -1.0);
        }
        let neg_half = fmt.round_f64(-0.5, OverflowMode::Saturate);
        if fmt == FloatFormat::E8M0 {
            assert!(neg_half.is_nan());
        } else {
            assert_eq!(neg_half, -0.5);
        }
        let max_v = fmt.round_f64(1e300, OverflowMode::Saturate);
        assert!(max_v.is_finite());
        let min_v = fmt.round_f64(-1e300, OverflowMode::Saturate);
        if fmt == FloatFormat::E8M0 {
            assert!(min_v.is_nan());
        } else {
            assert!(min_v.is_finite());
        }
        let nan_v = fmt.round_f64(f64::NAN, OverflowMode::Saturate);
        assert!(nan_v.is_nan());
    }

    assert_eq!(IntWidth::NAMED_STANDARD.len(), 25);
    for w in IntWidth::NAMED_STANDARD {
        let meta = w.layout();
        assert_eq!(meta.width, w);
        assert!(meta.bit_width >= 1 && meta.bit_width <= 128);
        assert!(meta.register_bits >= 8 && meta.register_bits <= 128);
        assert!(meta.alignment_bytes >= 1 && meta.alignment_bytes <= 16);
        assert_eq!(meta.is_ternary, w == IntWidth::TernaryT158);
        assert_eq!(meta.is_sub_byte, meta.bit_width < 8 || meta.is_ternary);
        assert!(meta.register_bits >= meta.bit_width);
        assert!(meta.alignment_bytes.is_power_of_two());
    }
}
