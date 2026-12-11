//! Catalog Entry 6 (contiguous Euclidean modulo) and Catalog Entry 7
//! (generalized mixed-radix Euclidean packing and unpacking).

use std::collections::BTreeMap;

use zed_num::Int;

use crate::bound::Bound;
use crate::injective::eval::{
    constant_collision, default_witness_vec, pick_int_in_domain, pick_two_ints_with_diff,
    verify_collision_pair,
};
use crate::injective::{
    CatalogEntry, CheckMode, CollisionCounterexample, EdgeInvertibility,
    INJECTIVITY_CATALOG_VERSION, InjectivityOutcome, InjectivityRefusal, InjectivityWitness,
    KeyDomain, KeyExpr, WitnessDetail, WitnessVal, check_expr_for_active, dropped_or_refuse,
};
use crate::refusal::DomainRefusal;

/// Checks Catalog Entry 6 (`inner mod modulus` over a contiguous window `<= modulus`).
pub(crate) fn check_contiguous_mod(
    expr: &KeyExpr,
    inner: &KeyExpr,
    modulus: &Int,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    if !modulus.is_positive() {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::ContiguousMod,
            domain_refusal: Some(DomainRefusal::invalid_constraint(
                "modulo witness requires a strictly positive modulus `p > 0`",
            )),
            reason: "non-positive modulus is invalid for contiguous modulo".to_string(),
            repair_hint: "use a positive integer modulus `p >= 1`",
        });
    }
    if active.len() != 1 {
        return dropped_or_refuse(expr, domains, active, CatalogEntry::ContiguousMod, mode);
    }
    let c = active[0];
    let KeyDomain::Int(id) = &domains[c as usize] else {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::ContiguousMod,
            domain_refusal: None,
            reason: "contiguous modulo requires an integer key domain".to_string(),
            repair_hint: "narrow the key domain to an integer range of length `<= p`",
        });
    };
    let Some((a, b)) = extract_mod_linear(inner, c) else {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::ContiguousMod,
            domain_refusal: None,
            reason: "modulo operand is not an affine integer expression".to_string(),
            repair_hint: "use `k mod p` over an interval of length `<= p`, or widen with `.group(...)`",
        });
    };
    if a.is_zero() {
        return constant_collision(
            expr,
            domains,
            &[c],
            CatalogEntry::ContiguousMod,
            "constant expression modulo `p` maps every input key to the same residue",
            mode,
        );
    }
    if let Some(set) = id.finite_set() {
        return check_mod_finite_set(expr, c, &a, &b, modulus, set, domains, mode);
    }
    check_mod_interval(expr, c, &a, modulus, id, domains, mode)
}

fn extract_mod_linear(inner: &KeyExpr, c: u32) -> Option<(Int, Int)> {
    match inner {
        KeyExpr::Coord(k) if *k == c => Some((Int::one(), Int::zero())),
        KeyExpr::IntLinear { terms, offset } => {
            let mut slope = Int::zero();
            for (k, coeff) in terms {
                if *k == c {
                    slope = slope.add(coeff);
                }
            }
            Some((slope, offset.clone()))
        }
        _ => None,
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal helper borrowing modulo parameters without cloning"
)]
fn check_mod_finite_set(
    expr: &KeyExpr,
    c: u32,
    a: &Int,
    b: &Int,
    modulus: &Int,
    set: &crate::finite_set::FiniteSet<Int>,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    let mut seen: BTreeMap<Int, Int> = BTreeMap::new();
    for x in set.iter() {
        let out = a.mul(x).add(b).rem_positive(modulus).unwrap_or(Int::zero());
        if let Some(prev_x) = seen.insert(out, x.clone()) {
            if mode.wants_collision() {
                let mut k1 = default_witness_vec(domains);
                let mut k2 = k1.clone();
                k1[c as usize] = WitnessVal::Int(prev_x);
                k2[c as usize] = WitnessVal::Int(x.clone());
                if let Some(col) = verify_collision_pair(
                    expr,
                    k1,
                    k2,
                    CatalogEntry::ContiguousMod,
                    "distinct keys in finite domain collide modulo `p`",
                ) {
                    return InjectivityOutcome::Collision(col);
                }
            }
            return InjectivityOutcome::Refused(InjectivityRefusal {
                nearest_entry: CatalogEntry::ContiguousMod,
                domain_refusal: None,
                reason: "distinct keys in finite domain collide modulo `p`".to_string(),
                repair_hint: "refine the key domain or widen with `.group(...)`",
            });
        }
    }
    mod_proven_witness(modulus)
}

fn check_mod_interval(
    expr: &KeyExpr,
    c: u32,
    a: &Int,
    modulus: &Int,
    id: &crate::product::IntDomain,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    let cong_m = &id.congruence().modulus;
    let am = a.mul(cong_m).abs();
    let g = am.gcd(modulus);
    let step_t = modulus.div_floor(&g).unwrap_or(Int::one());
    let step_k = cong_m.mul(&step_t);

    if let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (id.interval().lo(), id.interval().hi())
        && hi.sub(lo) < step_k
    {
        return mod_proven_witness(modulus);
    }
    if mode.wants_collision()
        && let Some((x1, x2)) = pick_two_ints_with_diff(&domains[c as usize], &step_k)
    {
        let mut k1 = default_witness_vec(domains);
        let mut k2 = k1.clone();
        k1[c as usize] = WitnessVal::Int(x1);
        k2[c as usize] = WitnessVal::Int(x2);
        if let Some(col) = verify_collision_pair(
            expr,
            k1,
            k2,
            CatalogEntry::ContiguousMod,
            "domain span exceeds modulo period `p`, causing wrap-around collision",
        ) {
            return InjectivityOutcome::Collision(col);
        }
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::ContiguousMod,
        domain_refusal: None,
        reason: "cannot prove key domain fits within a contiguous window of length `<= p`"
            .to_string(),
        repair_hint: "refine the key domain to an interval of length `<= p` or widen with `.group(...)`",
    })
}

fn mod_proven_witness(modulus: &Int) -> InjectivityOutcome {
    InjectivityOutcome::Proven(InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::ContiguousMod,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::ContiguousMod {
            modulus: modulus.clone(),
        },
    })
}

/// Checks bare `inner div divisor` (bijective only when `divisor == 1`).
pub(crate) fn check_div_alone(
    expr: &KeyExpr,
    divisor: &Int,
    domains: &[KeyDomain],
    active: &[u32],
    mode: CheckMode,
) -> InjectivityOutcome {
    if divisor.is_zero() {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::EuclideanPackUnpack,
            domain_refusal: Some(DomainRefusal::invalid_constraint(
                "division witness requires a non-zero divisor",
            )),
            reason: "zero divisor is invalid for integer division".to_string(),
            repair_hint: "use a non-zero integer divisor",
        });
    }
    if divisor == &Int::one()
        && let KeyExpr::Div { inner, .. } = expr
    {
        return check_expr_for_active(inner, domains, active, mode);
    }
    if mode.wants_collision()
        && divisor > &Int::one()
        && active.len() == 1
        && let KeyExpr::Div { inner, .. } = expr
        && let KeyExpr::Coord(c) = inner.as_ref()
        && *c == active[0]
        && let KeyDomain::Int(id) = &domains[*c as usize]
    {
        let x1 = pick_int_in_domain(id);
        let x2 = x1.add(&Int::one());
        if id.contains(&x2) && x1.div_floor(divisor).ok() == x2.div_floor(divisor).ok() {
            let mut k1 = default_witness_vec(domains);
            let mut k2 = k1.clone();
            k1[*c as usize] = WitnessVal::Int(x1);
            k2[*c as usize] = WitnessVal::Int(x2);
            if let Some(col) = verify_collision_pair(
                expr,
                k1,
                k2,
                CatalogEntry::EuclideanPackUnpack,
                "integer division by `W > 1` merges adjacent keys without retaining `k mod W`",
            ) {
                return InjectivityOutcome::Collision(col);
            }
        }
    }
    dropped_or_refuse(
        expr,
        domains,
        active,
        CatalogEntry::EuclideanPackUnpack,
        mode,
    )
}

/// Checks Catalog Entry 7 (generalized mixed-radix Euclidean packing) on a
/// single `IntLinear` expression over `>= 2` active coordinates.
pub(crate) fn check_euclidean_packing(
    expr: &KeyExpr,
    terms: &[(u32, Int)],
    domains: &[KeyDomain],
    active_coords: &[u32],
    mode: CheckMode,
) -> Option<InjectivityOutcome> {
    if !active_coords
        .iter()
        .all(|&c| matches!(domains[c as usize], KeyDomain::Int(_)))
    {
        return None;
    }
    let mut sums = vec![Int::zero(); active_coords.len()];
    for (k, v) in terms {
        if let Ok(pos) = active_coords.binary_search(k) {
            sums[pos] = sums[pos].add(v);
        }
    }
    let mut weighted: Vec<(u32, Int, Int)> = Vec::with_capacity(active_coords.len());
    for (&c, coeff) in active_coords.iter().zip(sums) {
        if coeff.is_zero() {
            return None;
        }
        weighted.push((c, coeff.abs(), coeff));
    }
    weighted.sort_by(|a, b| a.1.cmp(&b.1).then_with(|| a.0.cmp(&b.0)));

    let mut max_span = Int::zero();
    for idx in 0..weighted.len() {
        let (coord, ref abs_c, _) = weighted[idx];
        if idx > 0 && abs_c <= &max_span {
            return mode
                .wants_collision()
                .then(|| try_packing_collision(expr, &weighted, idx, domains))
                .flatten()
                .map(InjectivityOutcome::Collision);
        }
        if idx + 1 < weighted.len() {
            let Some(width) = int_domain_span(&domains[coord as usize]) else {
                return mode
                    .wants_collision()
                    .then(|| try_packing_collision(expr, &weighted, idx + 1, domains))
                    .flatten()
                    .map(InjectivityOutcome::Collision);
            };
            max_span = max_span.add(&abs_c.mul(&width));
        }
    }

    Some(InjectivityOutcome::Proven(InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::EuclideanPackUnpack,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::EuclideanStride {
            stride: weighted[1].1.clone(),
        },
    }))
}

fn int_domain_span(dom: &KeyDomain) -> Option<Int> {
    let KeyDomain::Int(id) = dom else {
        return None;
    };
    let (Some(Bound::Finite(lo)), Some(Bound::Finite(hi))) =
        (id.interval().lo(), id.interval().hi())
    else {
        return None;
    };
    Some(hi.sub(lo))
}

fn try_packing_collision(
    expr: &KeyExpr,
    weighted: &[(u32, Int, Int)],
    outer_idx: usize,
    domains: &[KeyDomain],
) -> Option<CollisionCounterexample> {
    let (inner_c, _, ref inner_coeff) = weighted[outer_idx - 1];
    let (outer_c, _, ref outer_coeff) = weighted[outer_idx];
    let g = inner_coeff.gcd(outer_coeff);
    let step_inner = outer_coeff.div_floor(&g).ok()?;
    let step_outer = inner_coeff.div_floor(&g).ok()?.neg();

    let (j1, j2) = pick_two_ints_with_diff(&domains[inner_c as usize], &step_inner)?;
    let (i1, i2) = pick_two_ints_with_diff(&domains[outer_c as usize], &step_outer)?;

    let mut k1_vals = default_witness_vec(domains);
    let mut k2_vals = k1_vals.clone();
    k1_vals[inner_c as usize] = WitnessVal::Int(j1);
    k2_vals[inner_c as usize] = WitnessVal::Int(j2);
    k1_vals[outer_c as usize] = WitnessVal::Int(i1);
    k2_vals[outer_c as usize] = WitnessVal::Int(i2);

    verify_collision_pair(
        expr,
        k1_vals,
        k2_vals,
        CatalogEntry::EuclideanPackUnpack,
        "Euclidean packing inner coordinate width meets or exceeds outer stride",
    )
}
