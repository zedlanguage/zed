//! Catalog Entry 5: strictly monotone integer powers `k ^ exp` (odd exponents
//! globally monotone; even exponents monotone on `int[0..]` or `int[..=0]`,
//! with concrete symmetric `(-c, +c)` collision witnesses otherwise).

use zed_num::Int;

use crate::bound::Bound;
use crate::injective::eval::{constant_collision, default_witness_vec, verify_collision_pair};
use crate::injective::{
    CatalogEntry, CheckMode, EdgeInvertibility, INJECTIVITY_CATALOG_VERSION, InjectivityOutcome,
    InjectivityRefusal, InjectivityWitness, KeyDomain, KeyExpr, WitnessDetail, WitnessVal,
};
use crate::product::IntDomain;

/// Checks Catalog Entry 5 on `IntPow { coord, exp }`.
pub(crate) fn check_int_pow(
    expr: &KeyExpr,
    coord: u32,
    exp: u32,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if !matches!(domains[coord as usize], KeyDomain::Int(_)) {
        return InjectivityOutcome::Refused(InjectivityRefusal {
            nearest_entry: CatalogEntry::StrictMonotone,
            domain_refusal: None,
            reason: "monotone integer power witness requires an exact integer key domain"
                .to_string(),
            repair_hint: "use an exact `int` key domain or widen with `.group(...)`",
        });
    }
    if exp == 0 {
        return constant_collision(
            expr,
            domains,
            &[coord],
            CatalogEntry::StrictMonotone,
            "zero exponent maps every input key to `1`",
            mode,
        );
    }
    if exp == 1 {
        return InjectivityOutcome::Proven(InjectivityWitness {
            catalog_version: INJECTIVITY_CATALOG_VERSION,
            entry: CatalogEntry::Identity,
            invertibility: EdgeInvertibility::Bijective,
            requires_collision_atom: false,
            sub_witnesses: Vec::new(),
            detail: WitnessDetail::Identity,
        });
    }
    if exp % 2 == 1 {
        return monotone_power_witness(exp);
    }
    check_even_int_pow(expr, coord, exp, domains, mode)
}

fn check_even_int_pow(
    expr: &KeyExpr,
    coord: u32,
    exp: u32,
    domains: &[KeyDomain],
    mode: CheckMode,
) -> InjectivityOutcome {
    if let KeyDomain::Int(id) = &domains[coord as usize] {
        let non_neg = id
            .interval()
            .lo()
            .is_some_and(|lo| *lo >= Bound::Finite(Int::zero()));
        let non_pos = id
            .interval()
            .hi()
            .is_some_and(|hi| *hi <= Bound::Finite(Int::zero()));
        if non_neg || non_pos {
            return monotone_power_witness(exp);
        }
        if mode.wants_collision()
            && let Some(c) = pick_symmetric_positive(id)
        {
            let mut k1 = default_witness_vec(domains);
            let mut k2 = k1.clone();
            k1[coord as usize] = WitnessVal::Int(c.neg());
            k2[coord as usize] = WitnessVal::Int(c);
            if let Some(col) = verify_collision_pair(
                expr,
                k1,
                k2,
                CatalogEntry::StrictMonotone,
                "even power maps opposite signs `-c` and `+c` to the same output",
            ) {
                return InjectivityOutcome::Collision(col);
            }
        }
    }
    InjectivityOutcome::Refused(InjectivityRefusal {
        nearest_entry: CatalogEntry::StrictMonotone,
        domain_refusal: None,
        reason: format!("even power `k^{exp}` is not strictly monotone over both signs"),
        repair_hint: "restrict the key domain to `int[0..]` or `int[..=0]`, or widen with `.group(...)`",
    })
}

fn monotone_power_witness(exp: u32) -> InjectivityOutcome {
    InjectivityWitness {
        catalog_version: INJECTIVITY_CATALOG_VERSION,
        entry: CatalogEntry::StrictMonotone,
        invertibility: EdgeInvertibility::Injective,
        requires_collision_atom: false,
        sub_witnesses: Vec::new(),
        detail: WitnessDetail::MonotonePower { exp },
    }
    .into_proven()
}

trait IntoProven {
    fn into_proven(self) -> InjectivityOutcome;
}

impl IntoProven for InjectivityWitness {
    fn into_proven(self) -> InjectivityOutcome {
        InjectivityOutcome::Proven(self)
    }
}

fn pick_symmetric_positive(id: &IntDomain) -> Option<Int> {
    let one = Int::one();
    if id.contains(&one) && id.contains(&one.neg()) {
        return Some(one);
    }
    if let Some(set) = id.finite_set() {
        return set
            .iter()
            .find(|v| v.is_positive() && set.contains(&v.neg()))
            .cloned();
    }
    let m = &id.congruence().modulus;
    let r = &id.congruence().residue;
    if m.is_zero() {
        return None;
    }
    let cand = if r.is_zero() {
        m.clone()
    } else if r.add(r).rem_positive(m).is_ok_and(|rem| rem.is_zero()) {
        r.clone()
    } else {
        return None;
    };
    (cand.is_positive() && id.contains(&cand) && id.contains(&cand.neg())).then_some(cand)
}
