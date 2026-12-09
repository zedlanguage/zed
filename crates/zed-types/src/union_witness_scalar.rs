//! Scalar witness pickers (unit, bool, integer, IEEE float, rational, string,
//! bytes) for [`crate::union_witness`].

#![forbid(unsafe_code)]

use zed_domains::{Bound, IntDomain};
use zed_hash::FastHashSet;
use zed_intern::{Interner, SymId};
use zed_num::{CanonBf16, CanonF16, CanonF32, CanonF64, Int, Rat};

use crate::dnf::{Dnf, FloatSet, IntSet};
use crate::error::TypeRefusal;
use crate::float_domain::{
    FloatKind, bf16_to_key, f16_to_key, f32_to_key, f64_to_key, format_float_endpoint, key_to_bf16,
    key_to_f16, key_to_f32, key_to_f64,
};
use crate::int_set::int_diff_is_empty;
use crate::union_witness::{TypeWitness, WitnessHints};

pub(crate) fn synth_scalar_witness(
    dnf: &Dnf,
    interner: &Interner,
    hints: &WitnessHints<'_>,
) -> Result<Option<TypeWitness>, TypeRefusal> {
    if dnf.unit {
        return Ok(Some(TypeWitness::Unit));
    }
    if (dnf.bool_bits & 0b01) != 0 {
        return Ok(Some(TypeWitness::Bool(false)));
    }
    if (dnf.bool_bits & 0b10) != 0 {
        return Ok(Some(TypeWitness::Bool(true)));
    }
    if let Some(n) = synth_int_witness(&dnf.int)? {
        return Ok(Some(TypeWitness::Int(n)));
    }
    for (kind, fset) in [
        (FloatKind::F64, &dnf.f64),
        (FloatKind::F32, &dnf.f32),
        (FloatKind::F16, &dnf.f16),
        (FloatKind::Bf16, &dnf.bf16),
    ] {
        if let Some(w) = synth_float_witness(kind, fset) {
            return Ok(Some(w));
        }
    }
    if dnf.rat {
        return Ok(Some(TypeWitness::Rat(pick_fresh_rat(hints.excluded_rats))));
    }
    if dnf.str_ty {
        return Ok(Some(TypeWitness::Str(pick_fresh_str(
            interner,
            hints.excluded_strs,
        ))));
    }
    if dnf.bytes_ty {
        return Ok(Some(TypeWitness::Bytes));
    }
    Ok(None)
}

fn synth_int_witness(set: &IntSet) -> Result<Option<Int>, TypeRefusal> {
    match set {
        IntSet::Pure(spans) => {
            for sp in spans {
                if sp.contains(&Int::zero()) {
                    return Ok(Some(Int::zero()));
                }
            }
            let Some(first) = spans.first() else {
                return Ok(None);
            };
            let pick = if let Bound::Finite(a) = &first.lo {
                a.clone()
            } else if let Bound::Finite(b) = &first.hi {
                b.clone()
            } else {
                Int::zero()
            };
            Ok(Some(pick))
        }
        IntSet::General(clauses) => {
            for clause in clauses {
                if int_diff_is_empty(&clause.pos, &clause.neg)? {
                    continue;
                }
                if let Some(n) = search_int_clause_witness(&clause.pos, &clause.neg) {
                    return Ok(Some(n));
                }
            }
            Ok(None)
        }
    }
}

fn align_up_cong(x: &Int, step: &Int, residue: &Int) -> Option<Int> {
    Some(x.add(&residue.sub(x).rem_euclid(step).ok()?))
}

fn align_down_cong(x: &Int, step: &Int, residue: &Int) -> Option<Int> {
    Some(x.sub(&x.sub(residue).rem_euclid(step).ok()?))
}

fn search_int_clause_witness(pos: &[IntDomain], neg: &[IntDomain]) -> Option<Int> {
    for p in pos {
        let cong = p.congruence();
        let step = &cong.modulus;
        if step.is_zero() {
            if p.contains(&cong.residue) && !neg.iter().any(|n| n.contains(&cong.residue)) {
                return Some(cong.residue.clone());
            }
            continue;
        }
        let mut seeds = Vec::new();
        match (p.interval().lo(), p.interval().hi()) {
            (Some(Bound::Finite(lo)), _) => {
                seeds.push(align_up_cong(lo, step, &cong.residue)?);
            }
            (_, Some(Bound::Finite(hi))) => {
                seeds.push(align_down_cong(hi, step, &cong.residue)?);
            }
            _ => seeds.push(cong.residue.clone()),
        }
        for n in neg {
            if let Some(Bound::Finite(nhi)) = n.interval().hi() {
                seeds.push(align_up_cong(&nhi.add(&Int::one()), step, &cong.residue)?);
            }
            if let Some(Bound::Finite(nlo)) = n.interval().lo() {
                seeds.push(align_down_cong(&nlo.sub(&Int::one()), step, &cong.residue)?);
            }
        }
        for s in &seeds {
            if p.contains(s) && !neg.iter().any(|n| n.contains(s)) {
                return Some(s.clone());
            }
        }
        let seed = &seeds[0];
        for k in 1i64..4096 {
            let offset = step.mul(&Int::from(k));
            let up = seed.add(&offset);
            if p.contains(&up) && !neg.iter().any(|n| n.contains(&up)) {
                return Some(up);
            }
            let down = seed.sub(&offset);
            if p.contains(&down) && !neg.iter().any(|n| n.contains(&down)) {
                return Some(down);
            }
        }
    }
    None
}

fn synth_float_witness(kind: FloatKind, fset: &FloatSet) -> Option<TypeWitness> {
    if !fset.ranges.is_empty() {
        for key in preferred_float_keys(kind) {
            if fset.ranges.iter().any(|&(lo, hi)| key >= lo && key <= hi) {
                return Some(TypeWitness::Float {
                    kind,
                    text: format_key_float(kind, key),
                });
            }
        }
        let (lo, _) = fset.ranges[0];
        return Some(TypeWitness::Float {
            kind,
            text: format_key_float(kind, lo),
        });
    }
    if fset.may_nan {
        return Some(TypeWitness::Float {
            kind,
            text: "NaN".to_owned(),
        });
    }
    None
}

fn preferred_float_keys(kind: FloatKind) -> [u64; 3] {
    match kind {
        FloatKind::F64 => [
            f64_to_key(CanonF64::new(0.0)),
            f64_to_key(CanonF64::new(1.0)),
            f64_to_key(CanonF64::new(-1.0)),
        ],
        FloatKind::F32 => [
            f32_to_key(CanonF32::new(0.0)),
            f32_to_key(CanonF32::new(1.0)),
            f32_to_key(CanonF32::new(-1.0)),
        ],
        FloatKind::F16 => [
            f16_to_key(CanonF16::from_f32(0.0)),
            f16_to_key(CanonF16::from_f32(1.0)),
            f16_to_key(CanonF16::from_f32(-1.0)),
        ],
        FloatKind::Bf16 => [
            bf16_to_key(CanonBf16::from_f32(0.0)),
            bf16_to_key(CanonBf16::from_f32(1.0)),
            bf16_to_key(CanonBf16::from_f32(-1.0)),
        ],
    }
}

fn format_key_float(kind: FloatKind, key: u64) -> String {
    match kind {
        FloatKind::F64 => format_float_endpoint(key_to_f64(key)),
        FloatKind::F32 => format_float_endpoint(key_to_f32(key)),
        FloatKind::F16 => format_float_endpoint(key_to_f16(key)),
        FloatKind::Bf16 => format_float_endpoint(key_to_bf16(key)),
    }
}

fn pick_fresh_str(interner: &Interner, excluded: &FastHashSet<SymId>) -> String {
    let excluded_text: FastHashSet<&str> = excluded
        .iter()
        .filter_map(|&s| interner.resolve(s))
        .collect();
    for cand in ["", "a", "b", "c", "x", "other"] {
        if !excluded_text.contains(cand) && !excluded_text.contains(format!("\"{cand}\"").as_str())
        {
            return cand.to_owned();
        }
    }
    let mut i = 0usize;
    loop {
        let cand = format!("s{i}");
        if !excluded_text.contains(cand.as_str())
            && !excluded_text.contains(format!("\"{cand}\"").as_str())
        {
            return cand;
        }
        i += 1;
    }
}

fn pick_fresh_rat(excluded: &[Rat]) -> Rat {
    let excluded_set: FastHashSet<&Rat> = excluded.iter().collect();
    let mut k = 0u64;
    loop {
        let cand = Rat::from_int(Int::from(k));
        if !excluded_set.contains(&cand) {
            return cand;
        }
        k += 1;
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn excluded_singleton_falls_through_to_next_domain() {
        let five = IntDomain::singleton(Int::from(5));
        let seven = IntDomain::singleton(Int::from(7));
        let excluded = std::slice::from_ref(&five);
        assert_eq!(search_int_clause_witness(excluded, excluded), None);
        assert_eq!(
            search_int_clause_witness(&[five.clone(), seven], excluded),
            Some(Int::from(7))
        );
    }

    #[test]
    fn alignment_handles_negative_bounds_and_refuses_zero_step() {
        let x = Int::from(-7);
        let step = Int::from(4);
        let residue = Int::from(2);
        assert_eq!(align_up_cong(&x, &step, &residue), Some(Int::from(-6)));
        assert_eq!(align_down_cong(&x, &step, &residue), Some(Int::from(-10)));
        assert_eq!(align_up_cong(&x, &Int::zero(), &residue), None);
        assert_eq!(align_down_cong(&x, &Int::zero(), &residue), None);
    }

    #[test]
    fn excluded_residue_at_an_upper_bound_searches_downward() {
        use zed_domains::{Congruence, Interval};
        let nonpositive =
            IntDomain::reduce(Interval::at_most(Int::zero()), Congruence::top(), None)
                .expect("nonempty half-line");
        let evens = IntDomain::reduce(
            Interval::top(),
            Congruence::new(Int::from(2), Int::zero()),
            None,
        )
        .expect("nonempty even integers");
        assert_eq!(
            search_int_clause_witness(&[nonpositive], &[evens]),
            Some(Int::from(-1))
        );
    }
}
