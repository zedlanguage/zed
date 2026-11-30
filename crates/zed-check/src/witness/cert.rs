//! Spec-versioned framed BLAKE3-256 hashing for [`super::InjectivityCertificate`]
//! under `Domain::Cert`.

use zed_domains::{EdgeInvertibility, FacetProofGrade, InjectivityWitness, WitnessDetail};
use zed_hash::{ContentAddress, Domain, Hasher};
use zed_num::{Int, Rat};

/// Computes the canonical framed BLAKE3-256 certificate digest of `witness`
/// under `Domain::Cert`.
#[must_use]
pub fn hash_witness_certificate(witness: &InjectivityWitness) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.witness.injectivity.v1");
    hash_witness_into(&mut h, witness);
    h.finish()
}

fn hash_witness_into(h: &mut Hasher, witness: &InjectivityWitness) {
    let mut stack = vec![witness];
    while let Some(w) = stack.pop() {
        h.write_u32(w.catalog_version);
        h.write_tag(w.entry.number());
        h.write_tag(invertibility_tag(w.invertibility));
        h.write_bool(w.requires_collision_atom);
        hash_detail(h, &w.detail);
        h.write_u64(w.sub_witnesses.len() as u64);
        for sub in w.sub_witnesses.iter().rev() {
            stack.push(sub);
        }
    }
}

fn invertibility_tag(inv: EdgeInvertibility) -> u8 {
    match inv {
        EdgeInvertibility::Bijective => 1,
        EdgeInvertibility::Injective => 2,
        EdgeInvertibility::FinitelyInvertible => 3,
        EdgeInvertibility::Backlinked => 4,
    }
}

fn grade_tag(g: FacetProofGrade) -> u8 {
    match g {
        FacetProofGrade::Axiom => 1,
        FacetProofGrade::CheckedExhaustive => 2,
        FacetProofGrade::Proved => 3,
        FacetProofGrade::Bounded => 4,
        FacetProofGrade::Obligated => 5,
        FacetProofGrade::Assumed => 6,
        FacetProofGrade::Unknown => 7,
    }
}

fn hash_int(h: &mut Hasher, n: &Int) {
    h.write_str(&n.to_string());
}

fn hash_rat(h: &mut Hasher, r: &Rat) {
    hash_int(h, r.num_ref());
    hash_int(h, r.den_ref());
}

fn hash_detail(h: &mut Hasher, detail: &WitnessDetail) {
    match detail {
        WitnessDetail::Identity => h.write_tag(1),
        WitnessDetail::Tagged { tag_id } => {
            h.write_tag(2);
            h.write_u32(*tag_id);
        }
        WitnessDetail::Permutation { order } => {
            h.write_tag(3);
            h.write_u64(order.len() as u64);
            for &c in order {
                h.write_u32(c);
            }
        }
        WitnessDetail::ComponentProduct { groups } => {
            h.write_tag(4);
            h.write_u64(*groups as u64);
        }
        WitnessDetail::Residue { output_arity } => {
            h.write_tag(5);
            h.write_u64(*output_arity as u64);
        }
        WitnessDetail::MonotoneIntAffine { slope, offset } => {
            h.write_tag(6);
            hash_int(h, slope);
            hash_int(h, offset);
        }
        WitnessDetail::MonotoneRatAffine { slope, offset } => {
            h.write_tag(7);
            hash_rat(h, slope);
            hash_rat(h, offset);
        }
        WitnessDetail::MonotonePower { exp } => {
            h.write_tag(8);
            h.write_u32(*exp);
        }
        WitnessDetail::PiecewiseMonotone { branch_count } => {
            h.write_tag(9);
            h.write_u64(*branch_count as u64);
        }
        WitnessDetail::ContiguousMod { modulus } => {
            h.write_tag(10);
            hash_int(h, modulus);
        }
        WitnessDetail::EuclideanStride { stride } => {
            h.write_tag(11);
            hash_int(h, stride);
        }
        WitnessDetail::EuclideanUnpack { divisor } => {
            h.write_tag(12);
            hash_int(h, divisor);
        }
        WitnessDetail::AffineRank { rank, rows } => {
            h.write_tag(13);
            h.write_u64(*rank as u64);
            h.write_u64(*rows as u64);
        }
        WitnessDetail::VerifiedCall { target_id, grade } => {
            h.write_tag(14);
            h.write_u32(*target_id);
            h.write_tag(grade_tag(*grade));
        }
        WitnessDetail::UniqueField {
            field_id,
            grade,
            transactional,
        } => {
            h.write_tag(15);
            h.write_u32(*field_id);
            h.write_tag(grade_tag(*grade));
            h.write_bool(*transactional);
        }
    }
}
