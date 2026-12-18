//! Core SIMD target descriptors, element types, tail modes, and fail-closed
//! error types for loop/SLP auto-vectorization and transform planning
//! (`R7-02b/simd-vec`, `design/05-03 §6.4`, `design/05-04 §5`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_zir::{NodeId, RegionId, ValueId};

use crate::proof_catalog::DdgUnlockError;

/// Canonical BLAKE3 domain tag for [`super::LoopVecPlan::plan_digest`].
pub const VECTORIZE_PLAN_DOMAIN: &str = "zed.opt.vectorize_loop_plan.v1";

/// Canonical BLAKE3 domain tag for [`super::SlpPackPlan::plan_digest`].
pub const SLP_PLAN_DOMAIN: &str = "zed.opt.slp_pack_plan.v1";

/// Canonical BLAKE3 domain tag for [`super::RegisterTilePlan::plan_digest`].
pub const REGISTER_TILE_DOMAIN: &str = "zed.opt.register_tile_plan.v1";

/// Exhaustive target SIMD ISA classification used by `zed-opt` vectorization planners.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SimdIsaKind {
    /// x86-64 AVX2 (`256`-bit registers, 16 YMM registers, no EVL predication).
    Avx2_256,
    /// x86-64 AVX-512 (`512`-bit registers, 32 ZMM registers, native opmask EVL predication).
    Avx512Evl512,
    /// AArch64 NEON (`128`-bit registers, 32 V registers, no EVL predication).
    Neon128,
    /// AArch64 SVE (`256`-bit nominal scalable vector registers, 32 Z registers, native EVL predication).
    SveEvl,
    /// WebAssembly SIMD128 (`128`-bit virtual vector registers, masked/scalar tail).
    WasmSimd128,
    /// Scalar-only target (Wasm scalar, MCU, HDL; vectorization disabled).
    ScalarOnly,
}

impl SimdIsaKind {
    /// Exhaustive list of all 6 target SIMD ISA profiles.
    pub const ALL: [Self; 6] = [
        Self::Avx2_256,
        Self::Avx512Evl512,
        Self::Neon128,
        Self::SveEvl,
        Self::WasmSimd128,
        Self::ScalarOnly,
    ];

    /// Stable integer discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Avx2_256 => 1,
            Self::Avx512Evl512 => 2,
            Self::Neon128 => 3,
            Self::SveEvl => 4,
            Self::WasmSimd128 => 5,
            Self::ScalarOnly => 6,
        }
    }
}

/// Vectorizable scalar element types supported by loop and SLP planners.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SimdElemKind {
    /// Strict IEEE 754 binary64 float (`64`-bit).
    F64,
    /// Strict IEEE 754 binary32 float (`32`-bit).
    F32,
    /// Unboxed signed 64-bit integer (`64`-bit).
    I64,
    /// Unboxed signed 32-bit integer (`32`-bit).
    I32,
}

impl SimdElemKind {
    /// Exhaustive list of all 4 supported vector element types.
    pub const ALL: [Self; 4] = [Self::F64, Self::F32, Self::I64, Self::I32];

    /// Width of one element in bits (`32` or `64`).
    #[inline]
    #[must_use]
    pub const fn bit_width(self) -> u16 {
        match self {
            Self::F64 | Self::I64 => 64,
            Self::F32 | Self::I32 => 32,
        }
    }

    /// Width of one element in bytes (`4` or `8`).
    #[inline]
    #[must_use]
    pub const fn byte_width(self) -> usize {
        (self.bit_width() / 8) as usize
    }

    /// Returns `true` for IEEE floating-point carriers (`F64`, `F32`).
    #[inline]
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F64 | Self::F32)
    }

    /// Stable canonical byte discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::F64 => 1,
            Self::F32 => 2,
            Self::I64 => 3,
            Self::I32 => 4,
        }
    }
}

/// Vector tail-handling strategy selected for non-multiple loop trip counts
/// (`design/05-03 §6.4(1)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TailMode {
    /// Single Effective Vector Length (EVL) lane-predicated vector tail iteration
    /// (AVX-512 opmasks, SVE predicates, RVV `vl`).
    EvlPredicated,
    /// Lane-masked vector tail (`bitselect` / masked blend without scalar epilogue).
    MaskedLoop,
    /// Clean scalar remainder epilogue (`len % vf < vf`).
    ScalarEpilogue,
}

impl TailMode {
    /// Stable integer discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::EvlPredicated => 1,
            Self::MaskedLoop => 2,
            Self::ScalarEpilogue => 3,
        }
    }
}

/// Target SIMD hardware specification governing lane count, tail mode, and register tiling.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SimdTargetSpec {
    /// Target SIMD ISA classification.
    pub isa: SimdIsaKind,
    /// Native SIMD vector register width in bits (`0` for scalar-only).
    pub vector_bits: u16,
    /// Whether hardware Effective Vector Length (EVL) predication is available.
    pub has_evl_predication: bool,
    /// Number of architectural vector registers (`0` for scalar-only).
    pub vector_regs: u16,
    /// Whether native IEEE `f64` hardware arithmetic is supported.
    pub supports_f64: bool,
    /// Whether this compilation target enforces `@cryptosafe` float prohibitions.
    pub is_cryptosafe_target: bool,
}

impl SimdTargetSpec {
    /// Canonical x86-64 AVX2 (`256`-bit, 16 YMM regs) target specification.
    #[must_use]
    pub const fn avx2() -> Self {
        Self {
            isa: SimdIsaKind::Avx2_256,
            vector_bits: 256,
            has_evl_predication: false,
            vector_regs: 16,
            supports_f64: true,
            is_cryptosafe_target: false,
        }
    }

    /// Canonical x86-64 AVX-512 (`512`-bit, 32 ZMM regs, EVL opmask) target specification.
    #[must_use]
    pub const fn avx512_evl() -> Self {
        Self {
            isa: SimdIsaKind::Avx512Evl512,
            vector_bits: 512,
            has_evl_predication: true,
            vector_regs: 32,
            supports_f64: true,
            is_cryptosafe_target: false,
        }
    }

    /// Canonical AArch64 NEON (`128`-bit, 32 V regs) target specification.
    #[must_use]
    pub const fn neon() -> Self {
        Self {
            isa: SimdIsaKind::Neon128,
            vector_bits: 128,
            has_evl_predication: false,
            vector_regs: 32,
            supports_f64: true,
            is_cryptosafe_target: false,
        }
    }

    /// Canonical AArch64 SVE (`256`-bit nominal, 32 Z regs, EVL predicates) target specification.
    #[must_use]
    pub const fn sve_evl() -> Self {
        Self {
            isa: SimdIsaKind::SveEvl,
            vector_bits: 256,
            has_evl_predication: true,
            vector_regs: 32,
            supports_f64: true,
            is_cryptosafe_target: false,
        }
    }

    /// Canonical WebAssembly SIMD128 (`128`-bit, 16 virtual vector regs) target specification.
    #[must_use]
    pub const fn wasm_simd128() -> Self {
        Self {
            isa: SimdIsaKind::WasmSimd128,
            vector_bits: 128,
            has_evl_predication: false,
            vector_regs: 16,
            supports_f64: true,
            is_cryptosafe_target: false,
        }
    }

    /// Canonical scalar-only target specification (`vector_bits == 0`).
    #[must_use]
    pub const fn scalar_only() -> Self {
        Self {
            isa: SimdIsaKind::ScalarOnly,
            vector_bits: 0,
            has_evl_predication: false,
            vector_regs: 0,
            supports_f64: false,
            is_cryptosafe_target: false,
        }
    }

    /// Returns the native lane count (`>= 1`) for `elem` on this target (`1` when scalar).
    #[inline]
    #[must_use]
    pub const fn lanes_for(self, elem: SimdElemKind) -> usize {
        let lanes = (self.vector_bits / elem.bit_width()) as usize;
        if lanes == 0 { 1 } else { lanes }
    }

    /// Returns the preferred tail mode for this target (`EvlPredicated` when hardware
    /// EVL predication exists, `MaskedLoop` on Wasm SIMD128, otherwise `ScalarEpilogue`).
    #[inline]
    #[must_use]
    pub const fn preferred_tail_mode(self) -> TailMode {
        if self.has_evl_predication && self.vector_bits > 0 {
            TailMode::EvlPredicated
        } else if matches!(self.isa, SimdIsaKind::WasmSimd128) && self.vector_bits > 0 {
            TailMode::MaskedLoop
        } else {
            TailMode::ScalarEpilogue
        }
    }
}

/// Fail-closed validation error returned by `zed-opt` vectorization and transform planners.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum VecError {
    /// `FastDivPlan::compute` requires a strictly positive divisor `d >= 1`.
    #[error("FastDiv requires a statically proved positive divisor (>= 1), got {divisor}")]
    NonPositiveFastDivisor {
        /// Rejected divisor.
        divisor: i64,
    },
    /// Vector factor `vf` must be at least 1.
    #[error("vector width (vf) must be >= 1, got {vf}")]
    InvalidVectorWidth {
        /// Rejected vector width.
        vf: usize,
    },
    /// Entry-10 non-affine GF(2) XOR swizzle layout (`is_affine == false`) forbids
    /// contiguous vector loads and affine register-tile stride stepping.
    #[error("non-affine XOR swizzle layout (is_affine=false) blocks linear vectorization")]
    NonAffineSwizzleBlocked,
    /// Target lacks native SIMD vectorization support (`vector_bits == 0`).
    #[error("target {isa:?} does not support native SIMD vectorization")]
    ScalarTargetUnsupported {
        /// Scalar-only target ISA.
        isa: SimdIsaKind,
    },
    /// Target lacks native hardware `f64` support required by the requested vector element.
    #[error("target {isa:?} lacks native f64 vector support")]
    UnsupportedF64Target {
        /// Target lacking native `f64`.
        isa: SimdIsaKind,
    },
    /// `@cryptosafe` regions strictly forbid floating-point SIMD operations.
    #[error("@cryptosafe forbids floating-point SIMD element {elem:?}")]
    CryptosafeFloatForbidden {
        /// Rejected floating-point element type.
        elem: SimdElemKind,
    },
    /// Target register count is insufficient to hold even a minimal register tile.
    #[error("target {isa:?} has zero vector registers for register tiling")]
    InsufficientVectorRegisters {
        /// Target with zero vector registers.
        isa: SimdIsaKind,
    },
    /// Underlying DDG / `TraceOrderCert` unlock certification failed.
    #[error("DDG unlock certification failed: {0}")]
    DdgUnlock(#[from] DdgUnlockError),
    /// Invalid or structurally malformed ZIR module.
    #[error("invalid ZIR module: {0}")]
    InvalidZir(#[from] zed_zir::ZirError),
    /// Referenced node or value was missing from module arenas.
    #[error("missing ZIR entity during vectorization planning (node={node:?}, value={value:?})")]
    MissingEntity {
        /// Optional missing node identifier.
        node: Option<NodeId>,
        /// Optional missing value identifier.
        value: Option<ValueId>,
    },
}

/// Reason a candidate `Theta` loop was kept scalar (fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LoopVecRejectReason {
    /// Entry-10 non-affine GF(2) XOR swizzle (`is_affine == false`) forbids linear vector loads.
    NonAffineSwizzleGuard,
    /// Loop body or nested child region contains impure port/effect operations.
    ImpureLoopBody,
    /// Loop outputs or nested DDG ranks lacked complete verified alias-free / hyperplane certification.
    UnprovenDependenceOrAlias,
    /// Loop body or nested child region performs unsupported control flow
    /// (`PortCall`/`Apply`/`ElseHandle`/`Lambda`).
    UnsupportedControlOp,
}

impl LoopVecRejectReason {
    /// Stable integer discriminant for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::NonAffineSwizzleGuard => 1,
            Self::ImpureLoopBody => 2,
            Self::UnprovenDependenceOrAlias => 3,
            Self::UnsupportedControlOp => 4,
        }
    }
}

/// Certification basis justifying vectorization of a `Theta` loop.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VecProofBasis {
    /// Certified alias-free acyclic DDG / grounded `DisjointWriteWitness` value.
    AliasFreeDdg(ValueId),
    /// Certified Tier-3 `d`-D hyperplane wavefront schedule (`n · d_k >= 1`).
    HyperplaneWavefront {
        /// Verified hyperplane schedule identifier.
        schedule_id: u32,
        /// Minimum verified wavefront step `min_k (n · d_k) >= 1`.
        min_wave_step: i128,
    },
}

/// One certified vectorizable RVSDG `Theta` loop entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct VectorizedLoopEntry {
    /// Enclosing `Theta` node identifier.
    pub theta_node: NodeId,
    /// Body region of the `Theta` loop.
    pub body_region: RegionId,
    /// Vector factor (`vf >= 2`).
    pub vector_factor: usize,
    /// Element carrier width/type.
    pub elem: SimdElemKind,
    /// Selected tail mode (`EvlPredicated`, `MaskedLoop`, or `ScalarEpilogue`).
    pub tail_mode: TailMode,
    /// `true` iff strict IEEE canonical tree ordering is mandatory (always `true` for floats).
    pub canonical_tree_order_required: bool,
    /// Number of arithmetic `PrimOp`s inside the loop body subtree.
    pub body_arith_ops: usize,
    /// Proof basis authorizing vectorization.
    pub proof_basis: VecProofBasis,
}

/// Record of a `Theta` loop rejected from vectorization (kept scalar fail-closed).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RejectedLoopEntry {
    /// Rejected `Theta` node identifier.
    pub theta_node: NodeId,
    /// Body region of the rejected `Theta` loop.
    pub body_region: RegionId,
    /// Exact fail-closed rejection reason.
    pub reason: LoopVecRejectReason,
}

/// Complete `O(V + E)` loop-vectorization plan for a [`zed_zir::ZirModule`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LoopVecPlan {
    /// Target SIMD specification.
    pub target: SimdTargetSpec,
    /// Requested vector element carrier.
    pub elem: SimdElemKind,
    /// Whether `@cryptosafe` rules were enforced.
    pub is_cryptosafe: bool,
    /// Digest of the underlying [`crate::proof_catalog::DdgUnlockReport`].
    pub ddg_report_digest: [u8; 32],
    /// Certified vectorizable loops in deterministic traversal order.
    pub vectorized_loops: Vec<VectorizedLoopEntry>,
    /// Loops held back fail-closed with explicit reasons.
    pub rejected_loops: Vec<RejectedLoopEntry>,
    /// Count of non-affine swizzle guards observed across the module.
    pub non_affine_swizzle_guards: usize,
    /// Canonical framed BLAKE3 digest over the full plan.
    pub plan_digest: [u8; 32],
}

pub(crate) fn is_guarded_scalar_load_else(
    module: &zed_zir::ZirModule,
    nid: zed_zir::NodeId,
) -> bool {
    is_guarded_access_else(module, nid, false)
}

pub(super) fn is_guarded_array_access_else(
    module: &zed_zir::ZirModule,
    nid: zed_zir::NodeId,
) -> bool {
    is_guarded_access_else(module, nid, true)
}

fn is_guarded_access_else(
    module: &zed_zir::ZirModule,
    nid: zed_zir::NodeId,
    allow_store: bool,
) -> bool {
    let Some(zed_zir::NodeKind::ElseHandle {
        body,
        arms,
        default_arm,
    }) = module.nodes.get(nid).map(|n| n.kind)
    else {
        return false;
    };
    let bnodes = module.regions.get(body).map_or(&[][..], |r| &r.nodes);
    let mut has_load = false;
    for &bnid in bnodes {
        match module.nodes.get(bnid).map(|n| n.kind) {
            Some(
                zed_zir::NodeKind::LoadParam { .. }
                | zed_zir::NodeKind::Const(_)
                | zed_zir::NodeKind::Return,
            ) => {}
            Some(zed_zir::NodeKind::Prim(
                zed_zir::PrimOp::ArrayGet | zed_zir::PrimOp::BytesGet | zed_zir::PrimOp::StrByteAt,
            )) => has_load = true,
            Some(zed_zir::NodeKind::Prim(zed_zir::PrimOp::ArraySet)) if allow_store => {
                has_load = true;
            }
            Some(zed_zir::NodeKind::Prim(
                zed_zir::PrimOp::Add | zed_zir::PrimOp::Sub | zed_zir::PrimOp::Mul,
            )) => {}
            _ => return false,
        }
    }
    let handler_ok = |hrid: zed_zir::RegionId| -> bool {
        module.regions.get(hrid).is_some_and(|hreg| {
            hreg.nodes.iter().all(|&hnid| {
                matches!(
                    module.nodes.get(hnid).map(|n| n.kind),
                    Some(
                        zed_zir::NodeKind::Const(_)
                            | zed_zir::NodeKind::LoadParam { .. }
                            | zed_zir::NodeKind::Return
                    )
                )
            })
        })
    };
    has_load
        && module
            .else_arms(arms)
            .is_some_and(|sl| !sl.is_empty() && sl.iter().all(|a| handler_ok(a.handler)))
        && default_arm.is_none_or(handler_ok)
}
