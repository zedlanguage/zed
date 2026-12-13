//! Universal PE (`TargetSpec` / [`TargetKind`]) hardware lowering & bit-exact
//! software fallback planner for the full GPU/CPU floating-point (`f128`..`f4e2m1`
//! + `e8m0`) and fixed-width/sub-byte integer (`i1`..`i128`, `u1`..`u128`, `t1_58`)
//! numeric type family, plus Cranelift SSA emission for `PrimOp::CastFloatFormat`.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::InstBuilder;
use cranelift_module::{FuncId as ClifFuncId, Module};
use zed_num::{FloatFormat, IntWidth};
use zed_zir::ValueId;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::strategy::TargetKind;

pub mod decoders;

pub use decoders::{
    emit_cuda_low_float_decoders, emit_spirv_low_float_decoders, int_width_descriptors,
    ptx_float_descriptor, simd_float_descriptors, spirv_float_descriptor,
};

/// Lowering strategy selected by Universal PE for one `(TargetKind, FloatFormat)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FloatLoweringMode {
    /// Target provides native hardware instructions for this exact encoding.
    NativeHardware {
        /// Representative native ISA instruction / mnemonic.
        isa_op: &'static str,
    },
    /// Target lacks native format instructions; promotes to narrowest native IEEE
    /// carrier (`carrier`) and applies bit-exact IEEE/OCP-MX software rounding.
    NarrowestHardwareWithRound {
        /// Narrowest native compute carrier used by the target.
        carrier: FloatFormat,
        /// Exact rounding helper invoked after arithmetic/cast.
        helper: &'static str,
    },
    /// Pure integer software IEEE/OCP-MX emulation (bit-identical across every target).
    SoftwareExactEmulation {
        /// Exact software codec helper symbol.
        helper: &'static str,
    },
}

/// Lowering strategy selected by Universal PE for one `(TargetKind, IntWidth)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum IntLoweringMode {
    /// Direct hardware scalar/SIMD/Tensor-Core instructions.
    NativeHardware {
        /// Representative native ISA instruction / mnemonic.
        isa_op: &'static str,
    },
    /// Packed sub-byte SIMD lookup (`PSHUFB`/`VPERMB`/`TBL`) or XNOR-popcount kernel.
    PackedSimdLut {
        /// Representative vector LUT or bit-parallel instruction.
        isa_op: &'static str,
        /// Packed bits per element.
        packed_bits: u8,
    },
    /// Bit-exact software bit-packing over native integer registers.
    SoftwareBitPacked {
        /// Native register container width in bits.
        register_bits: u8,
    },
}

/// Complete Universal PE lowering plan for one `(TargetKind, FloatFormat)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FloatTargetPlan {
    /// Target environment.
    pub target: TargetKind,
    /// Source/storage floating-point format.
    pub format: FloatFormat,
    /// Selected lowering mode (native vs narrowest-hardware+round vs pure software).
    pub mode: FloatLoweringMode,
    /// Mixed-precision compute accumulator carrier.
    pub accumulator: FloatFormat,
    /// PTX type/instruction descriptor.
    pub ptx_desc: &'static str,
    /// Vulkan / SPIR-V extension & type descriptor.
    pub spirv_desc: &'static str,
    /// x86-64 AVX-512 descriptor.
    pub avx512_desc: &'static str,
    /// AArch64 NEON/SVE descriptor.
    pub neon_desc: &'static str,
}

/// Complete Universal PE lowering plan for one `(TargetKind, IntWidth)` pair.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct IntTargetPlan {
    /// Target environment.
    pub target: TargetKind,
    /// Fixed-width or sub-byte integer width.
    pub width: IntWidth,
    /// Selected lowering mode.
    pub mode: IntLoweringMode,
    /// PTX descriptor.
    pub ptx_desc: &'static str,
    /// SPIR-V descriptor.
    pub spirv_desc: &'static str,
    /// AVX-512 descriptor.
    pub avx512_desc: &'static str,
    /// NEON/SVE descriptor.
    pub neon_desc: &'static str,
}

/// Resolves the deterministic Universal PE lowering plan for `(target, format)`.
///
/// Guarantees bit-exact 4-way parity on every target by automatically falling
/// back to narrowest-hardware + exact `zed-num` software rounding or pure
/// software IEEE/OCP-MX emulation whenever native silicon instructions are absent.
#[must_use]
pub const fn plan_float_lowering(target: TargetKind, format: FloatFormat) -> FloatTargetPlan {
    let (avx512_desc, neon_desc) = simd_float_descriptors(format);
    let mode = select_float_mode(target, format);
    FloatTargetPlan {
        target,
        format,
        mode,
        accumulator: format.preferred_accumulator(),
        ptx_desc: ptx_float_descriptor(format),
        spirv_desc: spirv_float_descriptor(format),
        avx512_desc,
        neon_desc,
    }
}

const fn select_float_mode(target: TargetKind, format: FloatFormat) -> FloatLoweringMode {
    use FloatFormat as F;
    use TargetKind as T;
    if matches!(format, F::F128) {
        return FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_num::CanonF128",
        };
    }
    match (target, format) {
        (T::GpuCuda, F::F64 | F::F32 | F::F16 | F::Bf16 | F::Tf32) => {
            FloatLoweringMode::NativeHardware {
                isa_op: ptx_float_descriptor(format),
            }
        }
        (T::GpuCuda, F::F8E4M3Fn | F::F8E5M2 | F::F6E2M3 | F::F6E3M2 | F::F4E2M1 | F::E8M0) => {
            FloatLoweringMode::NativeHardware {
                isa_op: ptx_float_descriptor(format),
            }
        }
        (
            T::GpuRocm,
            F::F64
            | F::F32
            | F::F16
            | F::Bf16
            | F::F8E4M3Fnuz
            | F::F8E5M2Fnuz
            | F::F8E4M3Fn
            | F::F8E5M2
            | F::F6E2M3
            | F::F6E3M2
            | F::F4E2M1
            | F::E8M0,
        ) => FloatLoweringMode::NativeHardware {
            isa_op: "amdgpu_cdna_mfma_fp",
        },
        (T::GpuMetal, F::F32 | F::F16 | F::Bf16) => FloatLoweringMode::NativeHardware {
            isa_op: "msl_simdgroup_fp",
        },
        (T::X86_64Avx512, F::F64 | F::F32 | F::F16 | F::Bf16) => {
            FloatLoweringMode::NativeHardware {
                isa_op: simd_float_descriptors(format).0,
            }
        }
        (T::Arm64Neon | T::Arm64Sve, F::F64 | F::F32 | F::F16 | F::Bf16) => {
            FloatLoweringMode::NativeHardware {
                isa_op: simd_float_descriptors(format).1,
            }
        }
        (T::X86_64Avx2 | T::WasmSimd128 | T::WasmScalar, F::F64 | F::F32) => {
            FloatLoweringMode::NativeHardware {
                isa_op: "ieee_scalar_f32_f64",
            }
        }
        (T::McuCortexM | T::McuRv32im | T::HdlVerilog, _) => {
            FloatLoweringMode::SoftwareExactEmulation {
                helper: "zed_jit_cast_float_format",
            }
        }
        (T::GpuMetal, F::F64) => FloatLoweringMode::SoftwareExactEmulation {
            helper: "zed_ozaki2_crt_f64",
        },
        _ => FloatLoweringMode::NarrowestHardwareWithRound {
            carrier: FloatFormat::F32,
            helper: "zed_jit_cast_float_format",
        },
    }
}

/// Resolves the deterministic Universal PE lowering plan for `(target, width)`.
#[must_use]
pub const fn plan_int_lowering(target: TargetKind, width: IntWidth) -> IntTargetPlan {
    let (ptx_desc, spirv_desc, avx512_desc, neon_desc) = int_width_descriptors(width);
    let mode = select_int_mode(target, width);
    IntTargetPlan {
        target,
        width,
        mode,
        ptx_desc,
        spirv_desc,
        avx512_desc,
        neon_desc,
    }
}

const fn select_int_mode(target: TargetKind, width: IntWidth) -> IntLoweringMode {
    use TargetKind as T;
    let layout = width.layout();
    if !layout.is_sub_byte && layout.bit_width <= 64 {
        return IntLoweringMode::NativeHardware {
            isa_op: match target {
                T::GpuCuda | T::GpuRocm => "gpu_int_native",
                T::X86_64Avx512 | T::X86_64Avx2 => "x86_int_native",
                T::Arm64Neon | T::Arm64Sve => "arm64_int_native",
                _ => "scalar_int_native",
            },
        };
    }
    if layout.bit_width > 64 {
        return IntLoweringMode::SoftwareBitPacked { register_bits: 128 };
    }
    match (target, width) {
        (T::GpuCuda, IntWidth::Signed(1) | IntWidth::Unsigned(1)) => {
            IntLoweringMode::NativeHardware {
                isa_op: "bmma.sync.b1.xor.popc",
            }
        }
        (T::GpuCuda, IntWidth::Signed(4) | IntWidth::Unsigned(4)) => {
            IntLoweringMode::NativeHardware {
                isa_op: "mma.sync.s4",
            }
        }
        (T::X86_64Avx512, _) => IntLoweringMode::PackedSimdLut {
            isa_op: int_width_descriptors(width).2,
            packed_bits: layout.bit_width,
        },
        (T::Arm64Neon | T::Arm64Sve, _) => IntLoweringMode::PackedSimdLut {
            isa_op: int_width_descriptors(width).3,
            packed_bits: layout.bit_width,
        },
        (T::X86_64Avx2 | T::WasmSimd128, _) => IntLoweringMode::PackedSimdLut {
            isa_op: "swizzle_lut_16x8",
            packed_bits: layout.bit_width,
        },
        _ => IntLoweringMode::SoftwareBitPacked {
            register_bits: layout.register_bits,
        },
    }
}

/// Lowers `PrimOp::CastFloatFormat(val, fmt_tag)` into a Cranelift SSA call to
/// `zed_jit_cast_float_format` (zero edits to `ssa_prim.rs` NaN canon lines!).
pub(crate) fn emit_cast_float_format<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    sym: ClifFuncId,
    inputs: &[ValueId],
    out_repr: ValRepr,
) -> SsaVal {
    let Some((&v_id, &f_id)) = inputs.first().zip(inputs.get(1)) else {
        let (ut, up) = box_to_word(&mut fl.builder, SsaVal::Unit);
        return unbox_from_word(&mut fl.builder, out_repr, ut, up);
    };
    let v_val = fl.val(v_id);
    let f_val = fl.val(f_id);
    let (vt, vp) = box_to_word(&mut fl.builder, v_val);
    let (ft, fp) = box_to_word(&mut fl.builder, f_val);
    let atoms = fl.atoms_ptr_val();
    let callee = fl.mctx.clif.declare_func_in_func(sym, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms, vt, vp, ft, fp]);
    let (rt, rp) = {
        let res = fl.builder.inst_results(call);
        (res[0], res[1])
    };
    unbox_from_word(&mut fl.builder, out_repr, rt, rp)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::strategy::ALL_TARGETS;

    #[test]
    fn universal_pe_plans_every_target_and_numeric_format() {
        for target in ALL_TARGETS {
            for fmt in FloatFormat::ALL {
                let p = plan_float_lowering(target, fmt);
                assert_eq!(p.target, target);
                assert_eq!(p.format, fmt);
                assert!(!p.ptx_desc.is_empty());
                assert!(!p.spirv_desc.is_empty());
                assert!(!p.avx512_desc.is_empty());
                assert!(!p.neon_desc.is_empty());
            }
            for w in IntWidth::NAMED_STANDARD {
                let p = plan_int_lowering(target, w);
                assert_eq!(p.target, target);
                assert_eq!(p.width, w);
                assert!(!p.ptx_desc.is_empty());
                assert!(!p.spirv_desc.is_empty());
                assert!(!p.avx512_desc.is_empty());
                assert!(!p.neon_desc.is_empty());
            }
        }
        // Native vs fallback sanity checks
        assert!(matches!(
            plan_float_lowering(TargetKind::GpuCuda, FloatFormat::F8E4M3Fn).mode,
            FloatLoweringMode::NativeHardware { .. }
        ));
        assert!(matches!(
            plan_float_lowering(TargetKind::GpuCuda, FloatFormat::F8E4M3Fnuz).mode,
            FloatLoweringMode::NarrowestHardwareWithRound { .. }
        ));
        assert!(matches!(
            plan_float_lowering(TargetKind::GpuRocm, FloatFormat::F8E4M3Fnuz).mode,
            FloatLoweringMode::NativeHardware { .. }
        ));
        assert!(matches!(
            plan_float_lowering(TargetKind::X86_64Avx512, FloatFormat::Bf16).mode,
            FloatLoweringMode::NativeHardware { .. }
        ));
        assert!(matches!(
            plan_float_lowering(TargetKind::X86_64Avx2, FloatFormat::Bf16).mode,
            FloatLoweringMode::NarrowestHardwareWithRound { .. }
        ));
        assert!(matches!(
            plan_float_lowering(TargetKind::X86_64Avx512, FloatFormat::F128).mode,
            FloatLoweringMode::SoftwareExactEmulation { .. }
        ));
        assert!(emit_cuda_low_float_decoders().contains("zed_decode_f4e2m1"));
        assert!(emit_spirv_low_float_decoders().contains("zed_decode_f8e4m3fnuz"));
    }
}
