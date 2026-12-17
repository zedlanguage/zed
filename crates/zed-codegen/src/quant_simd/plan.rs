//! Content-addressed, target-validated [`QuantKernelPlan`] and read-only
//! [`QuantCodegenInspection`] summary (`R7-02b/quant-lut`, `design/04-05 §§5, 6.1`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;

use crate::strategy::{TargetKind, target_profile};

use super::types::{QUANT_KERNEL_PLAN_DOMAIN, QuantKernelOp, QuantLowerError};

/// Content-addressed, target-validated native Cranelift quantized SIMD lowering plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantKernelPlan {
    /// Exported C-ABI kernel symbol name.
    pub symbol: String,
    /// Exhaustive target architecture profile checked during validation.
    pub target: TargetKind,
    /// Lowered quantized or `Fixed(m, n)` SIMD kernel operation.
    pub op: QuantKernelOp,
    /// Whether `@cryptosafe` constant-time rules apply (pure integer/register-SIMD only).
    pub is_cryptosafe: bool,
    /// `true` iff backing storage obeys `is_affine == true` (Entry-10 swizzle guard).
    pub is_affine_layout: bool,
    /// Deterministic BLAKE3 digest over symbol, target, op, and guard flags.
    pub plan_digest: [u8; 32],
}

fn check_symbol(sym: &str) -> Result<(), QuantLowerError> {
    let bytes = sym.as_bytes();
    if bytes.is_empty() {
        return Err(QuantLowerError::InvalidSymbol {
            reason: "symbol must not be empty",
        });
    }
    if !(bytes[0].is_ascii_alphabetic() || bytes[0] == b'_') {
        return Err(QuantLowerError::InvalidSymbol {
            reason: "symbol must start with ASCII letter or underscore",
        });
    }
    if !bytes
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'_')
    {
        return Err(QuantLowerError::InvalidSymbol {
            reason: "symbol must contain only ASCII alphanumeric or underscore",
        });
    }
    Ok(())
}

fn hash_quant_op(h: &mut Hasher, op: QuantKernelOp) {
    match op {
        QuantKernelOp::BinaryI1XnorDot => h.write_u8(1),
        QuantKernelOp::TernaryT158LutDot { pack } => h.write_bytes(&[2, pack.tag()]),
        QuantKernelOp::QuantLutDot { format } => h.write_bytes(&[3, format.tag()]),
        QuantKernelOp::QuantLutMatvec { format } => h.write_bytes(&[4, format.tag()]),
        QuantKernelOp::Int8WideDot {
            mode,
            require_hw_vnni_sdot,
        } => h.write_bytes(&[5, mode.tag(), u8::from(require_hw_vnni_sdot)]),
        QuantKernelOp::FixedSimdBinOp {
            format,
            op: bin,
            overflow,
        } => h.write_bytes(&[
            6,
            format.int_bits,
            format.frac_bits,
            bin.tag(),
            overflow.tag(),
        ]),
    }
}

impl QuantKernelPlan {
    /// Constructs and immediately validates a [`QuantKernelPlan`] against `target_profile(target)`.
    pub fn new(
        symbol: impl Into<String>,
        target: TargetKind,
        op: QuantKernelOp,
        is_cryptosafe: bool,
        is_affine_layout: bool,
    ) -> Result<Self, QuantLowerError> {
        let symbol = symbol.into();
        let mut h = Hasher::with_domain(QUANT_KERNEL_PLAN_DOMAIN);
        h.write_str(&symbol);
        h.write_bytes(&[
            target.tag(),
            u8::from(is_cryptosafe),
            u8::from(is_affine_layout),
        ]);
        hash_quant_op(&mut h, op);
        let plan = Self {
            symbol,
            target,
            op,
            is_cryptosafe,
            is_affine_layout,
            plan_digest: *h.finish().as_bytes(),
        };
        plan.validate()?;
        Ok(plan)
    }

    /// Re-validates symbol, affineness guard, `FixedFormat`, and exhaustive `TargetProfile`
    /// capabilities (emitting fail-closed [`QuantLowerError::TargetBlocker`] on unsupported targets).
    pub fn validate(&self) -> Result<(), QuantLowerError> {
        check_symbol(&self.symbol)?;
        if !self.is_affine_layout {
            return Err(QuantLowerError::NonAffineSwizzleBlocked);
        }
        if let QuantKernelOp::FixedSimdBinOp { format, .. } = self.op {
            format.validate()?;
        }
        let profile = target_profile(self.target);
        if self.op.requires_pshufb_tbl() && !profile.has_pshufb_tbl {
            return Err(QuantLowerError::TargetBlocker {
                target: self.target,
                feature: "pshufb_tbl",
                reason: "target lacks SIMD byte-shuffle LUT instructions",
            });
        }
        if profile.simd_lane_bits < 128 {
            return Err(QuantLowerError::TargetBlocker {
                target: self.target,
                feature: "native_simd_128",
                reason: "target has simd_lane_bits < 128",
            });
        }
        if self.op.requires_hw_vnni_sdot() && !profile.has_vnni_sdot {
            return Err(QuantLowerError::TargetBlocker {
                target: self.target,
                feature: "vnni_sdot",
                reason: "target lacks native VNNI/SDOT hardware dot-product instructions",
            });
        }
        Ok(())
    }
}

/// Compiler-side read-only CLIF + native `vcode` inspection report for a lowered
/// [`QuantKernelPlan`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuantCodegenInspection {
    /// Exported kernel symbol.
    pub symbol: String,
    /// Deterministic Cranelift CLIF SSA IR text.
    pub clif: String,
    /// Native Cranelift `vcode` machine-instruction disassembly.
    pub vcode: String,
    /// Compiled native machine-code size in bytes.
    pub code_bytes: usize,
    /// `true` iff CLIF contains native 128-bit Cranelift integer SIMD types
    /// (`i8x16`/`i16x8`/`i32x4`/`i64x2`).
    pub uses_simd_types: bool,
    /// `true` iff CLIF contains `swizzle` dynamic 16-byte LUT lookup instructions.
    pub uses_swizzle_lut: bool,
    /// `true` iff CLIF contains `popcnt` instructions.
    pub uses_popcnt: bool,
    /// `true` iff CLIF or `vcode` contains any floating-point instruction
    /// (must be `false` for all quant/fixed kernels).
    pub has_fpu_op: bool,
    /// `true` iff CLIF or `vcode` contains any hardware integer division (`sdiv`/`udiv`/`idiv`).
    pub has_hw_div_op: bool,
    /// `true` iff `vcode` contains native VNNI (`vpdpbusd`) or ARM dot-product (`sdot`/`usdot`) mnemonics.
    pub has_vnni_or_sdot_vcode: bool,
}
