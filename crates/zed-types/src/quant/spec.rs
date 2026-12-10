//! Deterministic stochastic rounding, packed layout calculations, and
//! BLAKE3 content-addressed [`QuantSpec`] (`design/04-05 §6`).

#![forbid(unsafe_code)]

use std::fmt;

use zed_hash::{Digest, Domain, Hasher, SplitMix64};
use zed_intern::SymId;
use zed_num::{Int, Rat};

use super::scale::{QuantScale, ScaleCarrier, ZeroPointMode};
use super::{DOM_TAG_QUANT_SPEC, QuantElem, QuantTypeError};

/// Deterministic seed source required by `#stochastic(seed:)` (`design/04-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StochasticSeed {
    /// Compile-time constant 64-bit seed literal.
    Const(u64),
    /// Explicit runtime `u64` seed parameter or binding symbol.
    Dynamic(SymId),
}

/// Rounding rule attached to a [`QuantSpec`] or `.quantize(...)` call.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum QuantRounding {
    /// IEEE 754 round-to-nearest ties-to-even (normative default).
    #[default]
    NearestEven,
    /// Round-to-nearest ties away from zero.
    NearestAway,
    /// Truncation toward zero.
    ToZero,
    /// Deterministic seeded stochastic rounding (`#stochastic(seed:)`).
    Stochastic {
        /// Explicit deterministic seed (mandatory per `§6.2`).
        seed: StochasticSeed,
    },
}

impl QuantRounding {
    /// Writes this rounding mode injectively into `h`.
    pub fn write_hash(self, h: &mut Hasher) {
        match self {
            Self::NearestEven => h.write_variant(0, |_| {}),
            Self::NearestAway => h.write_variant(1, |_| {}),
            Self::ToZero => h.write_variant(2, |_| {}),
            Self::Stochastic { seed } => h.write_variant(3, |h| match seed {
                StochasticSeed::Const(v) => h.write_variant(0, |h| h.write_u64(v)),
                StochasticSeed::Dynamic(sym) => h.write_variant(1, |h| h.write_u32(sym.raw())),
            }),
        }
    }
}

impl fmt::Display for QuantRounding {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::NearestEven => f.write_str("#nearestEven"),
            Self::NearestAway => f.write_str("#nearestAway"),
            Self::ToZero => f.write_str("#toZero"),
            Self::Stochastic {
                seed: StochasticSeed::Const(v),
            } => write!(f, "#stochastic(seed: {v})"),
            Self::Stochastic {
                seed: StochasticSeed::Dynamic(_),
            } => f.write_str("#stochastic(seed: <param>)"),
        }
    }
}

/// Canonical validated `Quant(elem:, scale:, rounding:)` descriptor (`design/04-05 §6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct QuantSpec {
    /// Quantized element format.
    pub elem: QuantElem,
    /// Block/channel/tensor scaling layout.
    pub scale: QuantScale,
    /// Quantization rounding contract.
    pub rounding: QuantRounding,
}

impl QuantSpec {
    /// Validates and constructs a [`QuantSpec`], enforcing OCP MX v1.0, NVFP4,
    /// group-size, and `#e8m0` scale-only invariants.
    pub fn new(
        elem: QuantElem,
        scale: QuantScale,
        rounding: QuantRounding,
    ) -> Result<Self, QuantTypeError> {
        if elem == QuantElem::E8M0 && scale != QuantScale::None {
            return Err(QuantTypeError::ScaleOnlyElemNestedScale);
        }
        match scale {
            QuantScale::None | QuantScale::PerTensor { .. } | QuantScale::PerChannel { .. } => {}
            QuantScale::Group { size, .. } => {
                if size == 0 {
                    return Err(QuantTypeError::InvalidBlockSize { size });
                }
            }
            QuantScale::Mx {
                block_size,
                scale_type,
            } => validate_mx(elem, block_size, scale_type)?,
            QuantScale::NvFp4 {
                block_size,
                scale_type,
                outer_type,
            } => validate_nvfp4(elem, block_size, scale_type, outer_type)?,
        }
        Ok(Self {
            elem,
            scale,
            rounding,
        })
    }

    /// Returns `true` iff this quantized descriptor is `storageOnly` (rejecting direct scalar ops).
    #[must_use]
    pub const fn is_storage_only(self) -> bool {
        self.elem.is_storage_only()
    }

    /// Exact rational effective bits per element (including per-block scale overhead for
    /// `#mx`, `#nvfp4`, and `#group`).
    #[must_use]
    pub fn effective_bits_per_elem(self) -> Rat {
        let base = Rat::from_int(Int::from(i64::from(self.elem.bits_per_elem())));
        match self.scale {
            QuantScale::None | QuantScale::PerTensor { .. } | QuantScale::PerChannel { .. } => base,
            QuantScale::Group {
                size,
                scale_type,
                zero_point,
            } => {
                let zp_bits = if zero_point == ZeroPointMode::Asymmetric {
                    u64::from(self.elem.bits_per_elem())
                } else {
                    0
                };
                let overhead = Rat::new(
                    Int::from(u64::from(scale_type.bits()) + zp_bits),
                    Int::from(u64::from(size)),
                )
                .unwrap_or_default();
                base.add(&overhead)
            }
            QuantScale::Mx {
                block_size,
                scale_type,
            }
            | QuantScale::NvFp4 {
                block_size,
                scale_type,
                ..
            } => {
                let overhead = Rat::new(
                    Int::from(u64::from(scale_type.bits())),
                    Int::from(u64::from(block_size)),
                )
                .unwrap_or_default();
                base.add(&overhead)
            }
        }
    }

    /// Exact packed byte count required to store `num_elems` elements plus scale metadata.
    #[must_use]
    pub fn packed_storage_bytes(self, num_elems: u64) -> Option<u64> {
        let elem_bits = num_elems.checked_mul(u64::from(self.elem.bits_per_elem()))?;
        let elem_bytes = elem_bits.checked_add(7)? / 8;
        let scale_bytes = match self.scale {
            QuantScale::None => 0u64,
            QuantScale::PerTensor {
                scale_type,
                zero_point,
            } => per_unit_scale_bytes(1, scale_type, zero_point, self.elem.bits_per_elem())?,
            QuantScale::PerChannel {
                scale_type,
                zero_point,
                ..
            } => {
                let chans = u64::from(num_elems > 0);
                per_unit_scale_bytes(chans, scale_type, zero_point, self.elem.bits_per_elem())?
            }
            QuantScale::Group {
                size,
                scale_type,
                zero_point,
            } => {
                let blocks = ceil_div_u64(num_elems, u64::from(size))?;
                per_unit_scale_bytes(blocks, scale_type, zero_point, self.elem.bits_per_elem())?
            }
            QuantScale::Mx {
                block_size,
                scale_type,
            } => {
                let blocks = ceil_div_u64(num_elems, u64::from(block_size))?;
                blocks.checked_mul(u64::from(scale_type.bits() / 8))?
            }
            QuantScale::NvFp4 {
                block_size,
                scale_type,
                outer_type,
            } => {
                let blocks = ceil_div_u64(num_elems, u64::from(block_size))?;
                let inner = blocks.checked_mul(u64::from(scale_type.bits() / 8))?;
                let outer = if num_elems > 0 {
                    u64::from(outer_type.bits() / 8)
                } else {
                    0
                };
                inner.checked_add(outer)?
            }
        };
        elem_bytes.checked_add(scale_bytes)
    }

    /// Domain-separated BLAKE3 content hash under `Domain::Type`.
    #[must_use]
    pub fn content_hash(self) -> Digest {
        let mut h = Hasher::new(Domain::Type);
        self.write_hash(&mut h);
        h.finish()
    }

    /// Writes this [`QuantSpec`] injectively into `h`.
    pub fn write_hash(self, h: &mut Hasher) {
        h.write_tag(DOM_TAG_QUANT_SPEC);
        self.elem.write_hash(h);
        self.scale.write_hash(h);
        self.rounding.write_hash(h);
    }
}

impl fmt::Display for QuantSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "Quant(elem: {}, scale: {}, rounding: {})",
            self.elem, self.scale, self.rounding
        )
    }
}

/// Deterministic coordinate-keyed PRNG stream for `#stochastic(seed:)` (`§6.2`).
///
/// Combines the explicit 64-bit `seed` with tensor element keypath `coords`
/// injectively via length-framed SplitMix64 mixing so multicore/GPU replay is
/// strictly order-independent and bit-identical across runs.
#[must_use]
pub fn stochastic_prng_u64(seed: u64, coords: &[u64]) -> u64 {
    let mut state =
        SplitMix64::new(seed ^ (coords.len() as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15));
    let mut acc = state.next_u64();
    for &c in coords {
        let mut lane = SplitMix64::new(acc ^ c.wrapping_add(0xBF58_476D_1CE4_E5B9));
        acc = lane.next_u64();
    }
    acc
}

fn validate_mx(
    elem: QuantElem,
    block_size: u32,
    scale_type: ScaleCarrier,
) -> Result<(), QuantTypeError> {
    if block_size != 32 {
        return Err(QuantTypeError::InvalidMxSpec {
            detail: format!("OCP MX v1.0 requires `block: 32`, got {block_size}"),
        });
    }
    if scale_type != ScaleCarrier::E8M0 {
        return Err(QuantTypeError::InvalidMxSpec {
            detail: format!("OCP MX v1.0 requires `scaleType: #e8m0`, got {scale_type}"),
        });
    }
    if !elem.is_ocp_mx_elem() {
        return Err(QuantTypeError::InvalidMxSpec {
            detail: format!("element `{elem}` is not an OCP MX v1.0 format"),
        });
    }
    Ok(())
}

fn validate_nvfp4(
    elem: QuantElem,
    block_size: u32,
    scale_type: ScaleCarrier,
    outer_type: ScaleCarrier,
) -> Result<(), QuantTypeError> {
    if elem != QuantElem::Fp4E2M1 {
        return Err(QuantTypeError::InvalidNvFp4Spec {
            detail: format!("NVFP4 requires `elem: #fp4_e2m1`, got {elem}"),
        });
    }
    if block_size != 16 {
        return Err(QuantTypeError::InvalidNvFp4Spec {
            detail: format!("NVFP4 requires `block: 16`, got {block_size}"),
        });
    }
    if scale_type != ScaleCarrier::Fp8E4M3 {
        return Err(QuantTypeError::InvalidNvFp4Spec {
            detail: format!("NVFP4 requires `scaleType: #fp8_e4m3`, got {scale_type}"),
        });
    }
    if outer_type != ScaleCarrier::F32 {
        return Err(QuantTypeError::InvalidNvFp4Spec {
            detail: format!("NVFP4 requires `outer: f32`, got {outer_type}"),
        });
    }
    Ok(())
}

fn ceil_div_u64(n: u64, d: u64) -> Option<u64> {
    if d == 0 {
        return None;
    }
    if n == 0 {
        Some(0)
    } else {
        Some((n - 1) / d + 1)
    }
}

fn per_unit_scale_bytes(
    units: u64,
    scale_type: ScaleCarrier,
    zero_point: ZeroPointMode,
    elem_bits: u8,
) -> Option<u64> {
    let sb = units.checked_mul(u64::from(scale_type.bits() / 8))?;
    if zero_point == ZeroPointMode::Asymmetric {
        let zp_bits = units.checked_mul(u64::from(elem_bits))?;
        let zp_bytes = zp_bits.checked_add(7)? / 8;
        sb.checked_add(zp_bytes)
    } else {
        Some(sb)
    }
}
