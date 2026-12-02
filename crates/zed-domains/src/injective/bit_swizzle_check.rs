//! Catalog Entry 10 dispatcher: domain checks, two-level affine+XOR stride
//! verification, and concrete kernel/overlap collision counterexamples.

#![forbid(unsafe_code)]

use zed_num::Int;

use crate::bound::Bound;
use crate::injective::bit_swizzle::{apply_gf2_masks, solve_gf2_stack, validate_basis, width_mask};
use crate::injective::eval::{
    default_witness_vec, pick_int_in_domain, pick_two_ints_with_diff, verify_collision_pair,
};
use crate::injective::{
    CatalogEntry, CheckMode, CollisionCounterexample, EdgeInvertibility,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityRefusal, InjectivityWitness,
    KeyDomain, KeyExpr, WitnessDetail, WitnessVal, dropped_or_refuse,
};
use crate::product::IntDomain;

/// Evaluates pure or two-level affine+XOR bit-swizzle at exact integer `val`.
#[must_use]
pub fn eval_bit_swizzle_int(
    val: &Int,
    width_bits: u8,
    basis_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) -> Option<Int> {
    validate_basis(width_bits, basis_masks).ok()?;
    let modulus = two_pow(width_bits);
    let r = int_to_u64(&val.rem_positive(&modulus).ok()?)?;
    let swizzled = Int::from(apply_gf2_masks(r, basis_masks));
    match outer_affine {
        None => Some(swizzled),
        Some((stride, offset)) => {
            let q = val.div_floor(&modulus).ok()?;
            Some(stride.mul(&q).add(offset).add(&swizzled))
        }
    }
}

/// Exact inverse of `eval_bit_swizzle_int` for full-rank pure or two-level maps (`|stride| >= 2^W`).
#[must_use]
pub fn invert_bit_swizzle_int(
    out: &Int,
    width_bits: u8,
    inverse_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) -> Option<Int> {
    validate_basis(width_bits, inverse_masks).ok()?;
    let modulus = two_pow(width_bits);
    match outer_affine {
        None => {
            let s = int_to_u64(out)?;
            if s & !width_mask(width_bits) != 0 {
                return None;
            }
            Some(Int::from(apply_gf2_masks(s, inverse_masks)))
        }
        Some((stride, offset)) => {
            let abs_s = stride.abs();
            if abs_s < modulus {
                return None;
            }
            let shifted = out.sub(offset);
            let q_abs = shifted.div_floor(&abs_s).ok()?;
            let rem = shifted.rem_positive(&abs_s).ok()?;
            let s = int_to_u64(&rem)?;
            if s & !width_mask(width_bits) != 0 {
                return None;
            }
            let q = if stride.is_negative() {
                q_abs.neg()
            } else {
                q_abs
            };
            let r = Int::from(apply_gf2_masks(s, inverse_masks));
            Some(q.mul(&modulus).add(&r))
        }
    }
}

fn two_pow(width_bits: u8) -> Int {
    Int::from(2u64).pow(u32::from(width_bits))
}

fn int_to_u64(n: &Int) -> Option<u64> {
    if n.is_negative() {
        return None;
    }
    if let Some(s) = n.as_small() {
        return u64::try_from(s).ok();
    }
    let (_, bytes) = n.to_bigint().to_bytes_le();
    if bytes.len() > 8 {
        return None;
    }
    let mut buf = [0u8; 8];
    buf[..bytes.len()].copy_from_slice(&bytes);
    Some(u64::from_le_bytes(buf))
}

/// Checks Catalog Entry 10 (`KeyExpr::BitSwizzle`) over `domains` and `active`.
#[expect(
    clippy::too_many_arguments,
    reason = "internal catalog dispatcher borrowing KeyExpr::BitSwizzle fields without cloning"
)]
pub(crate) fn check_bit_swizzle(
    expr: &KeyExpr,
    coord: u32,
    width_bits: u8,
    basis_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    let solve = match solve_gf2_stack(width_bits, basis_masks) {
        Ok(res) => res,
        Err(msg) => return refuse(msg),
    };
    if active.len() != 1 || active[0] != coord {
        return dropped_or_refuse(expr, domains, active, CatalogEntry::BitSwizzleAffine, mode);
    }
    let KeyDomain::Int(id) = &domains[coord as usize] else {
        return refuse("GF(2) bit-swizzle witness requires an integer key domain");
    };
    let modulus = two_pow(width_bits);
    if let Some(inv_slice) = solve.inverse_slice() {
        let inv_vec = inv_slice.to_vec();
        finish_invertible(
            expr,
            coord,
            width_bits,
            basis_masks,
            inv_vec,
            outer_affine,
            &modulus,
            id,
            domains,
            mode,
        )
    } else {
        kernel_collision(expr, coord, solve.kernel_vec, &modulus, id, domains, mode)
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper checking domain and outer affine bounds for full-rank GF(2) swizzle"
)]
fn finish_invertible(
    expr: &KeyExpr,
    coord: u32,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: Vec<u64>,
    outer_affine: Option<&(Int, Int)>,
    modulus: &Int,
    id: &IntDomain,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    let Some((stride, offset)) = outer_affine else {
        return finish_pure(
            expr,
            coord,
            width_bits,
            basis_masks,
            inverse_masks,
            modulus,
            id,
            domains,
            mode,
        );
    };
    let abs_s = stride.abs();
    if abs_s >= *modulus {
        let tier = if abs_s == *modulus {
            EdgeInvertibility::Bijective
        } else {
            EdgeInvertibility::Injective
        };
        return proven(
            tier,
            width_bits,
            basis_masks,
            inverse_masks,
            Some((stride.clone(), offset.clone())),
        );
    }
    if same_tile_domain(id, modulus) {
        return proven(
            EdgeInvertibility::Injective,
            width_bits,
            basis_masks,
            inverse_masks,
            Some((stride.clone(), offset.clone())),
        );
    }
    if mode.wants_collision()
        && let Some((a, b)) = find_stride_overlap(
            stride,
            modulus,
            &inverse_masks,
            id,
            &domains[coord as usize],
        )
        && let Some(col) = make_col(
            expr,
            coord,
            a,
            b,
            domains,
            "two-level outer stride < 2^W overlaps adjacent tiles",
        )
    {
        return InjectivityOutcome::Collision(col);
    }
    refuse("two-level affine+XOR swizzle requires |outer_stride| >= 2^W")
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper checking domain bounds for pure W-bit GF(2) swizzle"
)]
fn finish_pure(
    expr: &KeyExpr,
    coord: u32,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: Vec<u64>,
    modulus: &Int,
    id: &IntDomain,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if fits_within_width(id, modulus) {
        return proven(
            EdgeInvertibility::Bijective,
            width_bits,
            basis_masks,
            inverse_masks,
            None,
        );
    }
    if mode.wants_collision()
        && let Some((a, b)) = pick_two_ints_with_diff(&domains[coord as usize], modulus)
        && let Some(col) = make_col(
            expr,
            coord,
            a,
            b,
            domains,
            "domain exceeds 2^W swizzle width",
        )
    {
        return InjectivityOutcome::Collision(col);
    }
    refuse("pure W-bit swizzle requires key domain within [0, 2^W)")
}

fn kernel_collision(
    expr: &KeyExpr,
    coord: u32,
    kernel_vec: u64,
    modulus: &Int,
    id: &IntDomain,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if mode.wants_collision() {
        let kv = Int::from(kernel_vec);
        if id.contains(&Int::zero())
            && id.contains(&kv)
            && let Some(col) = make_col(
                expr,
                coord,
                Int::zero(),
                kv,
                domains,
                "rank-deficient GF(2) bit-swizzle maps 0 and kernel vector to the same key",
            )
        {
            return InjectivityOutcome::Collision(col);
        }
        let base = pick_int_in_domain(id);
        if let Ok(r_int) = base.rem_positive(modulus)
            && let Some(r) = int_to_u64(&r_int)
        {
            let partner = base.sub(&r_int).add(&Int::from(r ^ kernel_vec));
            if id.contains(&partner)
                && let Some(col) = make_col(
                    expr,
                    coord,
                    base,
                    partner,
                    domains,
                    "rank-deficient GF(2) bit-swizzle collides along non-zero kernel vector",
                )
            {
                return InjectivityOutcome::Collision(col);
            }
        }
    }
    refuse("GF(2) bit-swizzle matrix is rank-deficient")
}

fn find_stride_overlap(
    stride: &Int,
    modulus: &Int,
    inverse_masks: &[u64],
    id: &IntDomain,
    dom: &KeyDomain,
) -> Option<(Int, Int)> {
    if stride.is_zero() {
        return pick_two_ints_with_diff(dom, modulus);
    }
    let abs_u64 = int_to_u64(&stride.abs())?;
    let r_step = Int::from(apply_gf2_masks(abs_u64, inverse_masks));
    let base_tile = pick_int_in_domain(id).div_floor(modulus).ok()?.mul(modulus);
    let (a, b) = if stride.is_negative() {
        (base_tile.clone(), base_tile.add(modulus).add(&r_step))
    } else {
        (base_tile.add(&r_step), base_tile.add(modulus))
    };
    (id.contains(&a) && id.contains(&b)).then_some((a, b))
}

fn make_col(
    expr: &KeyExpr,
    coord: u32,
    a: Int,
    b: Int,
    domains: &[KeyDomain],
    reason: &str,
) -> Option<CollisionCounterexample> {
    let mut k1 = default_witness_vec(domains);
    let mut k2 = k1.clone();
    k1[coord as usize] = WitnessVal::Int(a);
    k2[coord as usize] = WitnessVal::Int(b);
    verify_collision_pair(expr, k1, k2, CatalogEntry::BitSwizzleAffine, reason)
}

fn fits_within_width(id: &IntDomain, modulus: &Int) -> bool {
    matches!(
        (id.interval().lo(), id.interval().hi()),
        (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) if !lo.is_negative() && hi < modulus
    )
}

fn same_tile_domain(id: &IntDomain, modulus: &Int) -> bool {
    matches!(
        (id.interval().lo(), id.interval().hi()),
        (Some(Bound::Finite(lo)), Some(Bound::Finite(hi)))
            if lo.div_floor(modulus).ok() == hi.div_floor(modulus).ok()
    )
}

fn proven(
    invertibility: EdgeInvertibility,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: Vec<u64>,
    outer_affine: Option<(Int, Int)>,
) -> InjectivityOutcome {
    InjectivityOutcome::Proven(InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::BitSwizzleAffine,
        invertibility,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::BitSwizzle {
            width_bits,
            basis_masks: basis_masks.to_vec(),
            inverse_masks,
            outer_affine,
        },
    })
}

fn refuse(reason: &str) -> InjectivityOutcome {
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::BitSwizzleAffine,
        domain_refusal: None,
        reason: reason.to_string(),
        repair_hint: "use a full-rank 1..=64-bit GF(2) swizzle (with |outer_stride| >= 2^W) or widen with `.group(...)`",
    })
}
