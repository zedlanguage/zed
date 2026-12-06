//! Proof-backed scalar/loop transform planners (`R7-02b/simd-vec`,
//! `design/05-03 §6.4`):
//! 1. **3-region boundary-unswitched tiling** (`tile_middle_unswitch_boundaries`),
//! 2. **Loop-invariant positive runtime `FastDiv`** (`FastDivPlan::compute`),
//! 3. **Single-branch unsigned bounds-check classifier** (`BoundsCheckPlan`),
//! 4. **Hierarchical `ZirLayout` register tiling planner** (`RegisterTilePlan`).

#![forbid(unsafe_code)]

use zed_hash::Hasher;
use zed_zir::layout::ZirLayout;
use zed_zir::{DomainSummary, EdgeFact};

use super::types::{REGISTER_TILE_DOMAIN, SimdElemKind, SimdTargetSpec, VecError};

/// Exact disjoint 3-region partition of `[0..len)` for a stencil/tiled loop with
/// halo radii `(left_halo, right_halo)` and vector width `vf` (`design/05-03 §6.4(2)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UnswitchedLoopRegions {
    /// Total logical iteration length.
    pub len: usize,
    /// Left boundary region `[left_start..left_end)` requiring boundary clamping/guards.
    pub left_boundary: (usize, usize),
    /// Branchless interior region `[mid_start..mid_end)` where every access
    /// `i - left_halo >= 0` and `i + right_halo < len` is statically proved in-bounds.
    pub interior_middle: (usize, usize),
    /// Exclusive upper index of full `vf`-wide SIMD iterations inside `interior_middle`.
    pub interior_vec_end: usize,
    /// Remaining `< vf` tail iterations inside `interior_middle` (still unconditionally in-bounds).
    pub interior_tail: (usize, usize),
    /// Right boundary region `[right_start..right_end)` requiring boundary clamping/guards.
    pub right_boundary: (usize, usize),
    /// Vector width `vf >= 1` used to align `interior_vec_end`.
    pub vf: usize,
    /// Always `true`: certifies every index in `interior_middle` satisfies halo bounds.
    pub interior_in_bounds_proved: bool,
}

impl UnswitchedLoopRegions {
    /// Number of full `vf`-wide SIMD vector iterations inside `interior_middle`.
    #[inline]
    #[must_use]
    pub const fn interior_vector_iters(self) -> usize {
        (self.interior_vec_end - self.interior_middle.0) / self.vf
    }

    /// Number of scalar/EVL tail elements inside `interior_middle` (`< vf`).
    #[inline]
    #[must_use]
    pub const fn interior_tail_len(self) -> usize {
        self.interior_tail.1 - self.interior_tail.0
    }
}

/// Zero-allocation `O(1)` 3-region boundary-unswitching partition splitting `[0..len)`
/// into exact disjoint `[left_boundary, interior_middle, right_boundary]` spans with
/// vector-aligned interior body (`design/05-03 §6.4(2)`).
pub const fn tile_middle_unswitch_boundaries(
    len: usize,
    left_halo: usize,
    right_halo: usize,
    vf: usize,
) -> Result<UnswitchedLoopRegions, VecError> {
    if vf == 0 {
        return Err(VecError::InvalidVectorWidth { vf });
    }
    let left_end = if left_halo < len { left_halo } else { len };
    let mid_start = left_end;
    let right_start_raw = len.saturating_sub(right_halo);
    let mid_end = if right_start_raw > mid_start {
        right_start_raw
    } else {
        mid_start
    };
    let mid_len = mid_end - mid_start;
    let vec_elems = (mid_len / vf) * vf;
    let interior_vec_end = mid_start + vec_elems;
    Ok(UnswitchedLoopRegions {
        len,
        left_boundary: (0, left_end),
        interior_middle: (mid_start, mid_end),
        interior_vec_end,
        interior_tail: (interior_vec_end, mid_end),
        right_boundary: (mid_end, len),
        vf,
        interior_in_bounds_proved: true,
    })
}

/// Exact loop-invariant multiply-shift Euclidean `div`/`mod` parameters for any
/// proved positive signed 64-bit divisor `1 <= divisor <= i64::MAX`
/// (`design/05-03 §6.4(3)`).
///
/// Certified bit-identical to `(a.div_euclid(d), a.rem_euclid(d))` for all
/// `a ∈ [i64::MIN..=i64::MAX]` using zero hardware division instructions.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct FastDivPlan {
    /// Proved positive divisor `d >= 1`.
    pub divisor: i64,
    /// `true` iff `d` is an exact power of two (`d == 1 << shift`).
    pub is_power_of_two: bool,
    /// Exact log2 shift (`0..=62`) when `is_power_of_two == true`, else `0`.
    pub pow2_shift: u8,
    /// Granlund–Montgomery unsigned `u64` ceiling multiplier `(m_full - 2^64)` when `!is_power_of_two`.
    pub magic_mul: u64,
    /// Post-multiply shift `l - 1` (`1..=62`) when `!is_power_of_two`.
    pub post_shift: u8,
    /// Precomputed unsigned bias quotient `floor(2^63 / d)`.
    pub bias_quot: u64,
    /// Precomputed unsigned bias remainder `2^63 mod d` (`0 <= bias_rem < d`).
    pub bias_rem: u64,
}

impl FastDivPlan {
    /// Computes exact multiply-shift parameters for `divisor` in `O(1)` time with
    /// zero heap allocation, failing closed on any `divisor <= 0`.
    pub const fn compute(divisor: i64) -> Result<Self, VecError> {
        if divisor <= 0 {
            return Err(VecError::NonPositiveFastDivisor { divisor });
        }
        let d = divisor as u64;
        let d128 = d as u128;
        let bias = 1u128 << 63;
        let bias_quot = (bias / d128) as u64;
        let bias_rem = (bias % d128) as u64;
        if d.is_power_of_two() {
            return Ok(Self {
                divisor,
                is_power_of_two: true,
                pow2_shift: d.trailing_zeros() as u8,
                magic_mul: 0,
                post_shift: 0,
                bias_quot,
                bias_rem,
            });
        }
        // d is non-power-of-two in [3 ..= 2^63 - 1], so l = ceil(log2(d)) in [2 ..= 63].
        let l = 64 - (d - 1).leading_zeros();
        let m_full = (1u128 << (64 + l)) / d128 + 1;
        let magic_mul = (m_full - (1u128 << 64)) as u64;
        let post_shift = (l - 1) as u8;
        Ok(Self {
            divisor,
            is_power_of_two: false,
            pow2_shift: 0,
            magic_mul,
            post_shift,
            bias_quot,
            bias_rem,
        })
    }

    /// Evaluates `(dividend.div_euclid(d), dividend.rem_euclid(d))` using ONLY
    /// shift/mask or multiply-high/add/shift/select operations (zero `/` or `%`).
    #[inline]
    #[must_use]
    pub const fn div_rem_euclid(self, dividend: i64) -> (i64, i64) {
        if self.is_power_of_two {
            let q = dividend >> self.pow2_shift;
            let r = dividend & (self.divisor - 1);
            return (q, r);
        }
        let d = self.divisor as u64;
        let u = (dividend as u64) ^ (1u64 << 63);
        let t = (((u as u128) * (self.magic_mul as u128)) >> 64) as u64;
        let q_u = (((u - t) >> 1) + t) >> self.post_shift;
        let r_u = u.wrapping_sub(q_u.wrapping_mul(d));
        let borrow = if r_u < self.bias_rem { 1u64 } else { 0u64 };
        let q = q_u.wrapping_sub(self.bias_quot).wrapping_sub(borrow) as i64;
        let r = if r_u < self.bias_rem {
            r_u.wrapping_sub(self.bias_rem).wrapping_add(d)
        } else {
            r_u.wrapping_sub(self.bias_rem)
        } as i64;
        (q, r)
    }
}

/// Fail-closed bounds-check lowering classification (`design/05-03 §6.4(4)`).
///
/// Bounds checks are NEVER disabled by flags; they are elided strictly when
/// `EdgeFact.domain` proves `0 <= idx < len`, otherwise lowered to a single
/// unsigned comparison `UInt(idx) < UInt(len)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum BoundsCheckPlan {
    /// `EdgeFact.domain` statically proved `0 <= proven_lo <= idx <= proven_hi < len`.
    ElidedByDomain {
        /// Proved inclusive lower bound (`>= 0`).
        proven_lo: i128,
        /// Proved inclusive upper bound (`< len`).
        proven_hi: i128,
        /// Static or proven lower-bound length.
        len: u64,
    },
    /// Emit a single unsigned branch `UInt(idx) < UInt(len)` catching both
    /// `idx < 0` and `idx >= len` in one comparison.
    SingleUnsignedCmp {
        /// Known constant collection length when static (`None` if runtime length).
        known_len: Option<u64>,
    },
}

fn domain_interval_bounds(dom: &DomainSummary) -> Option<(Option<i128>, Option<i128>)> {
    if dom.is_bottom {
        return None;
    }
    let Some(iv) = &dom.interval else {
        return Some((None, None));
    };
    if iv.is_inverted() {
        return None;
    }
    let lo = match &iv.lo {
        Some(v) => Some(v.to_i128()?),
        None => None,
    };
    let hi = match &iv.hi {
        Some(v) => Some(v.to_i128()?),
        None => None,
    };
    Some((lo, hi))
}

fn domain_exact_bounds(dom: &DomainSummary) -> Option<(i128, i128)> {
    let (iv_lo, iv_hi) = domain_interval_bounds(dom)?;
    if let Some(set) = &dom.finite_set {
        let mut s_lo = i128::MAX;
        let mut s_hi = i128::MIN;
        let mut count = 0usize;
        for v in set {
            let n = v.to_i128()?;
            if iv_lo.is_none_or(|l| n >= l) && iv_hi.is_none_or(|h| n <= h) {
                s_lo = s_lo.min(n);
                s_hi = s_hi.max(n);
                count += 1;
            }
        }
        return (count > 0).then_some((s_lo, s_hi));
    }
    match (iv_lo, iv_hi) {
        (Some(l), Some(h)) => Some((l, h)),
        _ => None,
    }
}

fn domain_lower_bound(dom: &DomainSummary) -> Option<i128> {
    let (iv_lo, _) = domain_interval_bounds(dom)?;
    if dom.finite_set.is_some() {
        return domain_exact_bounds(dom).map(|(lo, _)| lo);
    }
    iv_lo
}

/// Classifies an indexing site against a static collection length `len`: elides
/// ONLY when `fact.domain` proves `0 <= idx < len`, otherwise emits
/// [`BoundsCheckPlan::SingleUnsignedCmp`].
#[must_use]
pub fn classify_bounds_check(fact: Option<&EdgeFact>, len: u64) -> BoundsCheckPlan {
    if len == 0 {
        return BoundsCheckPlan::SingleUnsignedCmp { known_len: Some(0) };
    }
    if let Some(dom) = fact.and_then(|f| f.domain.as_ref())
        && let Some((lo, hi)) = domain_exact_bounds(dom)
        && lo >= 0
        && hi < i128::from(len)
    {
        return BoundsCheckPlan::ElidedByDomain {
            proven_lo: lo,
            proven_hi: hi,
            len,
        };
    }
    BoundsCheckPlan::SingleUnsignedCmp {
        known_len: Some(len),
    }
}

/// Classifies an indexing site with dynamic runtime length: elides ONLY when
/// `idx_fact` proves `0 <= idx <= idx_hi` and `len_fact` proves `len >= len_lo > idx_hi`.
#[must_use]
pub fn classify_bounds_check_dynamic(
    idx_fact: Option<&EdgeFact>,
    len_fact: Option<&EdgeFact>,
) -> BoundsCheckPlan {
    if let Some(idx_dom) = idx_fact.and_then(|f| f.domain.as_ref())
        && let Some((idx_lo, idx_hi)) = domain_exact_bounds(idx_dom)
        && idx_lo >= 0
        && let Some(len_dom) = len_fact.and_then(|f| f.domain.as_ref())
        && let Some(len_lo) = domain_lower_bound(len_dom)
        && len_lo > idx_hi
        && let Ok(len_u64) = u64::try_from(len_lo)
    {
        return BoundsCheckPlan::ElidedByDomain {
            proven_lo: idx_lo,
            proven_hi: idx_hi,
            len: len_u64,
        };
    }
    BoundsCheckPlan::SingleUnsignedCmp { known_len: None }
}

/// Hierarchical Hong–Kung register-tiling schedule `(mr, nr, ku)` bounded strictly
/// by target SIMD register width and register count (`design/05-03 §5, §6.4`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegisterTilePlan {
    /// Target SIMD specification.
    pub target: SimdTargetSpec,
    /// Vector element carrier.
    pub elem: SimdElemKind,
    /// Rows per register micro-kernel tile (`>= 1`).
    pub mr: usize,
    /// Columns per register micro-kernel tile (exact multiple of `vec_lanes`).
    pub nr: usize,
    /// Inner `k`-loop unroll factor (`>= 1`).
    pub ku: usize,
    /// SIMD lanes per vector register.
    pub vec_lanes: usize,
    /// Accumulator vector registers consumed (`mr * (nr / vec_lanes) <= reg_budget`).
    pub accum_regs: usize,
    /// Deterministic BLAKE3 digest binding target, element, and tile geometry.
    pub plan_digest: [u8; 32],
}

/// Plans an affine register micro-kernel tile `(mr, nr, ku)` gated fail-closed by
/// `layout.is_affine() == true`, target SIMD register budget, and `@cryptosafe`
/// floating-point rules.
pub fn plan_register_tile(
    layout: &ZirLayout,
    target: SimdTargetSpec,
    elem: SimdElemKind,
) -> Result<RegisterTilePlan, VecError> {
    if !layout.is_affine() {
        return Err(VecError::NonAffineSwizzleBlocked);
    }
    if target.vector_bits == 0 {
        return Err(VecError::ScalarTargetUnsupported { isa: target.isa });
    }
    if target.vector_regs == 0 {
        return Err(VecError::InsufficientVectorRegisters { isa: target.isa });
    }
    if target.is_cryptosafe_target && elem.is_float() {
        return Err(VecError::CryptosafeFloatForbidden { elem });
    }
    if elem == SimdElemKind::F64 && !target.supports_f64 {
        return Err(VecError::UnsupportedF64Target { isa: target.isa });
    }

    let vec_lanes = target.lanes_for(elem);
    // Reserve up to 4 vector registers for A/B streaming loads and temporaries.
    let budget = usize::from(target.vector_regs).saturating_sub(4).max(1);
    let n_vecs = if budget >= 24 {
        3
    } else if budget >= 8 {
        2
    } else {
        1
    };
    let mr = (budget / n_vecs).clamp(1, 8);
    let nr = n_vecs * vec_lanes;
    let ku = if budget >= 16 { 4 } else { 2 };
    let accum_regs = mr * n_vecs;

    let mut h = Hasher::with_domain(REGISTER_TILE_DOMAIN);
    h.write_bytes(&[target.isa.tag(), elem.tag(), u8::from(layout.is_affine())]);
    h.write_u32(u32::from(target.vector_bits));
    h.write_u32(u32::from(target.vector_regs));
    h.write_u64(mr as u64);
    h.write_u64(nr as u64);
    h.write_u64(ku as u64);
    h.write_u64(vec_lanes as u64);
    h.write_u64(accum_regs as u64);

    Ok(RegisterTilePlan {
        target,
        elem,
        mr,
        nr,
        ku,
        vec_lanes,
        accum_regs,
        plan_digest: *h.finish().as_bytes(),
    })
}
