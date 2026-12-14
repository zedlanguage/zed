//! Comprehensive audit & regression suite for all 15 float formats and sub-byte integer
//! CPU/GPU emulation fallbacks (MLIR C++17, CUDA, Vulkan GLSL 450, Metal MSL, and SW codecs).

#![deny(unsafe_code)]

use std::error::Error;
use std::process::Command;

use zed_codegen::gpu::tiled::{SpirvTiledKind, TiledKernelSpec, emit_spirv_tiled_shader};
use zed_codegen::gpu::{GpuTarget, lower_gpu};
use zed_codegen::low_float_emit::{
    emit_cuda_low_float_decoders, emit_cuda_low_float_encoders, emit_metal_low_float_codecs,
    emit_spirv_low_float_decoders, emit_spirv_low_float_encoders, eval_gpu_sw_decode_f32_bits,
    eval_gpu_sw_encode_f32_bits, eval_gpu_sw_pack_sub_byte, eval_gpu_sw_unpack_sub_byte,
};
use zed_codegen::mlir::lower_mlir;
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_intern::Interner;
use zed_num::{
    CanonF64, FloatFormat, Int, IntWidth, OverflowMode, encode_format_tag, round_f64_by_format_tag,
    round_int_by_format_tag,
};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

type Res = Result<(), Box<dyn Error>>;

fn build_cast_float_fmt_module(
    val: ConstVal,
    tag: i64,
) -> Result<(ZirModule, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let (_, v_edge) = mb.emit_const(rid, val, EdgeFact::typed(ZirType::F64), sp)?;
    let (_, t_edge) = mb.emit_const(
        rid,
        ConstVal::Int(Int::from(tag)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    let (_, cast_edge) = mb.emit_prim(
        rid,
        PrimOp::CastFloatFormat,
        &[v_edge, t_edge],
        EdgeFact::typed(ZirType::F64),
        sp,
    )?;
    mb.set_region_results(rid, &[cast_edge])?;
    let fid = mb.add_function(interner.intern("main"), rid, true, sp)?;
    mb.set_entry(fid);
    Ok((mb.finish(), interner))
}

#[test]
fn mlir_cuda_spirv_emit_z_cast_float_fmt_and_invalid_atom() -> Res {
    let tag = i64::from(encode_format_tag(
        FloatFormat::F4E2M1,
        OverflowMode::Saturate,
    ));
    let (zir, interner) = build_cast_float_fmt_module(ConstVal::F64(CanonF64::new(2.5)), tag)?;
    let atoms = AtomTable::default();

    let mlir = lower_mlir(&zir, false)?;
    assert!(
        mlir.contains("z_cast_float_fmt"),
        "MLIR missing z_cast_float_fmt"
    );
    let cuda = lower_gpu(&zir, &interner, atoms, GpuTarget::Cuda, false, || {
        Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec())
    })?;
    assert!(
        cuda.contains("#define INVALID "),
        "CUDA missing #define INVALID"
    );
    assert!(
        cuda.contains("FN W z_cast_float_fmt("),
        "CUDA missing z_cast_float_fmt definition"
    );
    assert!(
        cuda.contains("z_cast_float_fmt("),
        "CUDA missing z_cast_float_fmt call"
    );
    assert!(
        cuda.contains("#include <cstdint>"),
        "CUDA missing <cstdint>"
    );
    let spv = lower_gpu(&zir, &interner, atoms, GpuTarget::Spirv, false, || {
        Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec())
    })?;
    assert!(
        spv.contains("#define INVALID "),
        "SPIR-V GLSL missing #define INVALID"
    );
    assert!(
        spv.contains("W z_cast_float_fmt("),
        "SPIR-V GLSL missing z_cast_float_fmt definition"
    );
    assert!(
        spv.contains("z_cast_float_fmt("),
        "SPIR-V GLSL missing z_cast_float_fmt call"
    );
    Ok(())
}

#[test]
fn tiled_spirv_e8m0_decode_avoids_ldexp_subnormal_ftz() -> Res {
    let glsl = emit_spirv_tiled_shader(
        &TiledKernelSpec::default(),
        SpirvTiledKind::MxFp8DequantF32,
        None,
    )?;
    let e8m0_fn = glsl
        .split("float decode_e8m0")
        .nth(1)
        .expect("decode_e8m0")
        .split("void main")
        .next()
        .unwrap_or("");
    assert!(
        !e8m0_fn.contains("ldexp("),
        "decode_e8m0 must not use ldexp (GLSL 450 subnormal FTZ)"
    );
    assert!(
        glsl.contains("uintBitsToFloat(0x00400000u)"),
        "tiled_spirv decode_e8m0 must emit exact subnormal 2^-127 bits for b == 0"
    );
    assert!(
        glsl.contains("uintBitsToFloat(b << 23u)"),
        "tiled_spirv decode_e8m0 must emit bit-exact power-of-two IEEE f32"
    );
    let spec = TiledKernelSpec::default();
    for kind in [
        SpirvTiledKind::TiledGemmF32,
        SpirvTiledKind::QuantI4GemmF32,
        SpirvTiledKind::QuantFp8GemmF32,
        SpirvTiledKind::WorkgroupReduceF32,
    ] {
        let s_out = emit_spirv_tiled_shader(&spec, kind, None)?;
        assert!(s_out.contains("#version 450"));
    }
    let cert = zed_codegen::gpu::ozaki::verify_ozaki_cert_with(
        &zed_codegen::gpu::ozaki::default_ozaki_int8_spec(
            zed_codegen::gpu::ozaki::OzakiSku::AmpereSm86,
        ),
        || Ok(include_bytes!("../src/gpu/ozaki2.cert").to_vec()),
    )?;
    let oz_mod = cert.moduli[0];
    let oz = emit_spirv_tiled_shader(
        &spec,
        SpirvTiledKind::OzakiResidueGemm { modulus: oz_mod },
        Some(&cert),
    )?;
    assert!(oz.contains("#version 450"));
    Ok(())
}

#[test]
fn cpp17_z_cast_float_fmt_matches_zed_num_across_all_15_formats_f64_f32_i64() -> Res {
    let dir = std::env::temp_dir().join(format!("zed_float15_cpp_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let cpp_path = dir.join("harness.cpp");
    let bin_path = dir.join("harness");

    #[rustfmt::skip]
    let f64_samples: [f64; 51] = [
        f64::NAN, f64::INFINITY, f64::NEG_INFINITY, 0.0, -0.0, f64::MIN_POSITIVE,
        f64::from_bits(1), f64::from_bits(0x8000_0000_0000_0001),
        2.0f64.powi(-127), 1.5 * 2.0f64.powi(-127), 1.5 * 2.0f64.powi(-126),
        2.0f64.powi(-149), 2.0f64.powi(-150), 2.0f64.powi(-25), 2.0f64.powi(-24),
        0.25, 0.375, 0.5, 0.75, 1.0, 1.25, 1.5, 1.75, 2.5, 3.5, 6.0, 6.5, 7.5, 7.75,
        28.0, 29.0, 240.0, 248.0, 448.0, 464.0, 57344.0, 65504.0, 65520.0,
        -0.25, -1.5, -2.5, -7.5, -448.0, -65504.0, f64::from(f32::MAX),
        f64::from(f32::MAX) * 2.0, f64::MAX, f64::MIN,
        f64::from_bits(1.5f64.to_bits() + 1), f64::from_bits(2.5f64.to_bits() - 1),
        f64::from_bits(2.5f64.to_bits() + 1),
    ];
    #[rustfmt::skip]
    let i64_samples: [i64; 24] = [
        0, 1, -1, 2, 3, 5, 6, 7, 8, 15, 16, 240, 448, 65504, -65504,
        (1i64 << 53) + 1, (1i64 << 53) + 2, (1i64 << 53) + 3, -((1i64 << 53) + 1),
        (1i64 << 54) + 2, (1i64 << 54) + 3, (1i64 << 62) + 1, i64::MAX, i64::MIN,
    ];

    // Compile a standalone C++17 harness including the exact native.inc + word.inc + low_float.inc.
    let mut src = String::new();
    src.push_str(
        "#include <cmath>\n#include <cstdint>\n#include <cstdio>\n#include <cstdlib>\n#include <cstring>\nusing std::isnan;\nusing I = long long;\nstruct W { I x; I y; };\n#define FN static\n#define PRODUCT(a, b) ((a) * (b))\n#define ABS(a) std::abs(a)\n#define BOUNDS 1\n#define ZERO 2\n#define INVALID 3\ntemplate <class T, class U> static T bits(U v) { T x; memcpy(&x, &v, sizeof(x)); return x; }\n#define D64(v) bits<double>(I(v))\n#define D32(v) bits<float>(unsigned(v))\n#define B64(v) bits<I>(v)\n#define B32(v) bits<unsigned>(v)\nstatic W heap[64];\nstatic W word(I t, I n) { return W{t, n}; }\nstatic W fault() { return word(5, 0); }\nstatic W z_alloc(W a) { return a; }\n",
    );
    src.push_str(include_str!("../src/mlir/word.inc"));
    src.push_str(include_str!("../src/mlir/low_float.inc"));
    src.push_str(
        "int main() {\n\
           int kind = 0, tag = 0;\n\
           unsigned long long bits = 0;\n\
           while (scanf(\"%d %d %llu\", &kind, &tag, &bits) == 3) {\n\
             W a = (kind == 0) ? word(0, I(bits)) : (kind == 2) ? word(2, I(bits)) : word(3, I(bits));\n\
             W r = z_cast_float_fmt(a, word(0, I(tag)));\n\
             printf(\"%lld %llu\\n\", (long long)r.x, (unsigned long long)r.y);\n\
           }\n\
           return 0;\n\
         }\n",
    );
    std::fs::write(&cpp_path, src)?;
    let cc = Command::new("/usr/bin/c++")
        .args(["-std=c++17", "-O2", "-Wall", "-Wextra"])
        .arg(&cpp_path)
        .arg("-o")
        .arg(&bin_path)
        .output()?;
    assert!(
        cc.status.success(),
        "c++ compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let mut stdin_buf = String::new();
    let mut expected: Vec<(i64, u64, String)> = Vec::new();
    for fmt in FloatFormat::ALL {
        for mode in [OverflowMode::NonSaturate, OverflowMode::Saturate] {
            let tag = encode_format_tag(fmt, mode);
            for &v in &f64_samples {
                let exp = round_f64_by_format_tag(v, tag).expect("valid tag");
                stdin_buf.push_str(&format!("2 {} {}\n", tag, v.to_bits()));
                expected.push((2, exp.to_bits(), format!("f64({v:?}) -> {fmt:?}/{mode:?}")));
            }
            for &n in &i64_samples {
                let exp = round_int_by_format_tag(&Int::from(n), tag).expect("valid tag");
                stdin_buf.push_str(&format!("0 {} {}\n", tag, n as u64));
                expected.push((2, exp.to_bits(), format!("i64({n}) -> {fmt:?}/{mode:?}")));
            }
        }
    }
    // Also test f32 carrier and invalid format tags (15, 127, 256, -1).
    let f32_tag = encode_format_tag(FloatFormat::F8E4M3Fn, OverflowMode::Saturate);
    let f32_val: f32 = 2.5;
    let f32_exp = round_f64_by_format_tag(f64::from(f32_val), f32_tag).expect("valid tag");
    stdin_buf.push_str(&format!("3 {} {}\n", f32_tag, u64::from(f32_val.to_bits())));
    expected.push((2, f32_exp.to_bits(), "f32(2.5) -> F8E4M3Fn/Sat".into()));
    for bad_tag in [15, 127, 256, -1] {
        stdin_buf.push_str(&format!("2 {bad_tag} {}\n", 1.0f64.to_bits()));
        expected.push((4, 3, format!("invalid tag {bad_tag}")));
    }
    let mut child = Command::new(&bin_path)
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .spawn()?;
    {
        use std::io::Write;
        child
            .stdin
            .as_mut()
            .expect("stdin")
            .write_all(stdin_buf.as_bytes())?;
    }
    let out = child.wait_with_output()?;
    assert!(out.status.success(), "c++ harness exited non-zero");
    let stdout = String::from_utf8(out.stdout)?;
    let lines: Vec<&str> = stdout.lines().collect();
    assert_eq!(lines.len(), expected.len());
    for (line, (exp_tag, exp_bits, label)) in lines.iter().zip(expected.iter()) {
        let mut parts = line.split_whitespace();
        let got_tag: i64 = parts.next().expect("tag").parse()?;
        let got_bits: u64 = parts.next().expect("bits").parse()?;
        assert_eq!(
            (got_tag, got_bits),
            (*exp_tag, *exp_bits),
            "mismatch for {label}: got=({got_tag}, 0x{got_bits:016x}) vs exp=({exp_tag}, 0x{exp_bits:016x})"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn gpu_sw_codecs_cover_all_12_emulated_floats_and_all_sub_byte_ints() {
    let cuda_dec = emit_cuda_low_float_decoders();
    let spv_dec = emit_spirv_low_float_decoders();
    let cuda_enc = emit_cuda_low_float_encoders();
    let spv_enc = emit_spirv_low_float_encoders();
    let msl = emit_metal_low_float_codecs();
    for sym in ["zed_unpack_u1", "zed_unpack_u2", "zed_unpack_u4"] {
        assert!(cuda_dec.contains(sym), "CUDA decoders missing {sym}");
        assert!(spv_dec.contains(sym), "SPIR-V decoders missing {sym}");
        assert!(msl.contains(sym), "Metal codecs missing {sym}");
    }
    for sym in ["zed_pack_u1", "zed_pack_u2", "zed_pack_u4"] {
        assert!(cuda_enc.contains(sym), "CUDA encoders missing {sym}");
        assert!(spv_enc.contains(sym), "SPIR-V encoders missing {sym}");
        assert!(msl.contains(sym), "Metal codecs missing {sym}");
    }

    // Exhaustive roundtrip & clamping for unsigned u1, u2, u4 plus signed i1, i2, i4, t1_58.
    #[rustfmt::skip]
    let sub_widths = [
        (IntWidth::Unsigned(1), 0i32, 1i32, 32u32), (IntWidth::Unsigned(2), 0, 3, 16),
        (IntWidth::Unsigned(4), 0, 15, 8), (IntWidth::Signed(2), -2, 1, 16),
        (IntWidth::Signed(4), -8, 7, 8), (IntWidth::TernaryT158, -1, 1, 16),
    ];
    for (w, lo, hi, lanes) in sub_widths {
        for lane in 0..lanes {
            for v in (lo - 3)..=(hi + 3) {
                let packed = eval_gpu_sw_pack_sub_byte(w, v, lane).expect("supported width");
                let unpacked =
                    eval_gpu_sw_unpack_sub_byte(w, packed, lane).expect("supported width");
                assert_eq!(
                    unpacked,
                    v.clamp(lo, hi),
                    "mismatch for {w:?} v={v} lane={lane}"
                );
            }
        }
    }
    for lane in 0..32u32 {
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(
                IntWidth::Signed(1),
                eval_gpu_sw_pack_sub_byte(IntWidth::Signed(1), 1, lane).unwrap(),
                lane
            ),
            Some(1)
        );
        assert_eq!(
            eval_gpu_sw_unpack_sub_byte(
                IntWidth::Signed(1),
                eval_gpu_sw_pack_sub_byte(IntWidth::Signed(1), -1, lane).unwrap(),
                lane
            ),
            Some(-1)
        );
    }
    assert_eq!(eval_gpu_sw_pack_sub_byte(IntWidth::Unsigned(8), 5, 0), None);
    assert_eq!(
        eval_gpu_sw_unpack_sub_byte(IntWidth::Unsigned(8), 5, 0),
        None
    );

    // Exhaustive bit-exact decode parity for all 8-bit/6-bit/4-bit emulated formats vs zed_num.
    #[rustfmt::skip]
    let low_fmts = [
        (FloatFormat::F8E4M3, 0xffu32), (FloatFormat::F8E4M3Fn, 0xff), (FloatFormat::F8E4M3Fnuz, 0xff),
        (FloatFormat::F8E5M2, 0xff), (FloatFormat::F8E5M2Fnuz, 0xff), (FloatFormat::F6E2M3, 0x3f),
        (FloatFormat::F6E3M2, 0x3f), (FloatFormat::F4E2M1, 0x0f), (FloatFormat::E8M0, 0xff),
    ];
    for (fmt, max_raw) in low_fmts {
        for raw in 0..=max_raw {
            let sw = eval_gpu_sw_decode_f32_bits(fmt, raw).expect("emulated format");
            let ref_f32 = fmt.decode_bits_to_f64(u128::from(raw)) as f32;
            let ref_bits = if ref_f32.is_nan() {
                0x7fc0_0000
            } else {
                ref_f32.to_bits()
            };
            assert_eq!(sw, ref_bits, "decode mismatch for {fmt:?} raw=0x{raw:02x}");
            for sat in [false, true] {
                let mode = if sat {
                    OverflowMode::Saturate
                } else {
                    OverflowMode::NonSaturate
                };
                let x = f32::from_bits(sw);
                let got_enc = eval_gpu_sw_encode_f32_bits(fmt, sw, sat).expect("emulated format");
                let ref_enc = fmt.encode_f64_bits(f64::from(x), mode) as u32;
                assert_eq!(
                    got_enc, ref_enc,
                    "encode mismatch for {fmt:?} x={x:?} sat={sat}"
                );
            }
        }
    }
}

#[test]
#[expect(unsafe_code, reason = "test exercises JitModule::call_by_name")]
fn cast_float_format_jit_and_stripped_aot_elf_parity() -> Res {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let mut mb = ModuleBuilder::new();
    let (rid, _) = mb.create_region(RegionKind::Function, &[])?;
    let mut sum = None;
    for (val, fmt, mode) in [
        (2.5_f64, FloatFormat::F4E2M1, OverflowMode::Saturate),
        (1.5_f64, FloatFormat::Bf16, OverflowMode::NonSaturate),
        (448.0_f64, FloatFormat::F8E4M3Fn, OverflowMode::Saturate),
    ] {
        let (_, v) = mb.emit_const(
            rid,
            ConstVal::F64(CanonF64::new(val)),
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        let tag = i64::from(encode_format_tag(fmt, mode));
        let (_, t) = mb.emit_const(
            rid,
            ConstVal::Int(Int::from(tag)),
            EdgeFact::typed(ZirType::Int),
            sp,
        )?;
        let (_, c) = mb.emit_prim(
            rid,
            PrimOp::CastFloatFormat,
            &[v, t],
            EdgeFact::typed(ZirType::F64),
            sp,
        )?;
        sum = Some(match sum {
            None => c,
            Some(prev) => {
                mb.emit_prim(
                    rid,
                    PrimOp::Add,
                    &[prev, c],
                    EdgeFact::typed(ZirType::F64),
                    sp,
                )?
                .1
            }
        });
    }
    mb.set_region_results(rid, &[sum.expect("sum")])?;
    let main_sym = interner.intern("main");
    let fid = mb.add_function(main_sym, rid, true, sp)?;
    mb.set_entry(fid);
    let zir = mb.finish();
    let rc = plan_module_rc(&zir)?;
    let atoms = AtomTable::from_interner(&mut interner);

    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &zir,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                atoms,
            },
        )?;
        let mut ctx = zed_rt::RtContext::default();
        // SAFETY: `main_sym` is compiled with 0 parameters against `ctx`.
        let w = unsafe { jit.call_by_name(main_sym, &mut ctx, &[]) }?;
        assert_eq!(
            w.as_f64(),
            Some(451.5),
            "JIT proof_opts={enable_proof_opts} mismatch"
        );
        assert_eq!(
            ctx.heap.live_objects(),
            0,
            "JIT proof_opts={enable_proof_opts} leaked heap objects"
        );
    }
    let dir = std::env::temp_dir().join(format!("zed_float15_aot_{}", std::process::id()));
    std::fs::create_dir_all(&dir)?;
    let exe_path = dir.join("float15_aot");
    let obj = emit_module_object(
        &zir,
        &rc,
        None,
        Some(&interner),
        &AotConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        },
    )?;
    let linked = link_executable(&obj, &LinkConfig::new(&exe_path))?;
    assert!(
        linked.size_bytes < 1_000_000,
        "stripped AOT ELF too large: {} bytes",
        linked.size_bytes
    );
    let run = Command::new(&linked.path).output()?;
    assert!(
        run.status.success(),
        "AOT ELF failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        format!("f64:0x{:016x}", 451.5_f64.to_bits())
    );
    eprintln!(
        "[aot-parity] float15_aot: {} bytes (< 1 MB), stripped={}, output=451.5",
        linked.size_bytes, linked.stripped
    );
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
