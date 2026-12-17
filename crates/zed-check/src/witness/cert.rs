//! Spec-versioned framed BLAKE3-256 hashing for [`super::InjectivityCertificate`]
//! under `Domain::Cert`.
//!
//! Symbol-bearing witnesses (`Tagged`, `UniqueField`) and `@injective`
//! call targets (`VerifiedCall`) hash canonical UTF-8 spellings and stable
//! target identities rather than ephemeral `SymId`/`DefId` slot indices, so
//! certificate digests are invariant to interning and declaration order.

use zed_domains::{EdgeInvertibility, FacetProofGrade, InjectivityWitness, WitnessDetail};
use zed_hash::{ContentAddress, Domain, Hasher};
use zed_intern::{Interner, SymId};
use zed_num::{Int, Rat};

use crate::witness::InjectiveFnInfo;

#[derive(Clone, Copy)]
enum SymLookup<'a> {
    Interner(&'a Interner),
    Table(&'a [(u32, String)]),
}

impl<'a> SymLookup<'a> {
    fn resolve(self, raw_id: u32) -> Option<&'a str> {
        match self {
            Self::Interner(interner) => interner.resolve(SymId(raw_id)),
            Self::Table(entries) => entries
                .binary_search_by_key(&raw_id, entry_id)
                .ok()
                .map(|idx| entries[idx].1.as_str()),
        }
    }
}

fn entry_id(entry: &(u32, String)) -> u32 {
    entry.0
}

/// Computes the canonical framed BLAKE3-256 certificate digest of `witness`
/// under `Domain::Cert`.
#[must_use]
pub fn hash_witness_certificate(witness: &InjectivityWitness) -> ContentAddress {
    hash_witness_canonical(witness, SymLookup::Table(&[]), &[])
}

/// Computes the canonical framed BLAKE3-256 certificate digest of `witness`,
/// resolving every symbol ID through `interner` so the digest depends only on
/// canonical symbol spellings and never on ephemeral `SymId` slot indices.
#[must_use]
pub fn hash_witness_certificate_with_interner(
    witness: &InjectivityWitness,
    interner: &Interner,
) -> ContentAddress {
    hash_witness_canonical(witness, SymLookup::Interner(interner), &[])
}

pub(crate) fn hash_witness_with_tables(
    witness: &InjectivityWitness,
    syms: &[(u32, String)],
    targets: &[(u32, String)],
) -> ContentAddress {
    hash_witness_canonical(witness, SymLookup::Table(syms), targets)
}

pub(crate) fn hash_witness_with_interner_and_targets(
    witness: &InjectivityWitness,
    interner: &Interner,
    targets: &[(u32, String)],
) -> ContentAddress {
    hash_witness_canonical(witness, SymLookup::Interner(interner), targets)
}

/// Canonical interner-independent key identifying an `@injective` callable target.
pub(crate) fn canonical_verified_call_key(info: &InjectiveFnInfo, interner: &Interner) -> String {
    let name = interner.resolve(info.name).unwrap_or("");
    format!(
        "{name}|{}|{}",
        grade_tag(info.grade),
        u8::from(info.bijective)
    )
}

/// Deterministic `u32` target identifier derived from canonical callable identity
/// (never from ephemeral `DefId` or `SymId` indices).
pub(crate) fn stable_verified_call_id(info: &InjectiveFnInfo, interner: &Interner) -> u32 {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.witness.verified_call_id.v1");
    h.write_str(&canonical_verified_call_key(info, interner));
    let bytes = h.finish().into_bytes();
    u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
}

/// Sorted `(id, canonical_text)` table stored on certificates.
pub(crate) type CanonicalIdTable = Vec<(u32, String)>;

/// Iteratively collects sorted canonical `(id, spelling)` tables for every symbol
/// and verified-call target referenced anywhere in `witness`.
pub(crate) fn collect_canonical_tables(
    witness: &InjectivityWitness,
    interner: &Interner,
    extracted_targets: &[(u32, String)],
) -> (CanonicalIdTable, CanonicalIdTable) {
    let target_map: zed_hash::FastHashMap<u32, &str> = extracted_targets
        .iter()
        .map(|(id, k)| (*id, k.as_str()))
        .collect();
    let mut syms: Vec<(u32, String)> = Vec::new();
    let mut targets: Vec<(u32, String)> = Vec::new();
    let mut stack = vec![witness];
    while let Some(w) = stack.pop() {
        match &w.detail {
            WitnessDetail::Tagged { tag_id } => {
                if let Some(name) = interner.resolve(SymId(*tag_id)) {
                    syms.push((*tag_id, name.to_string()));
                }
            }
            WitnessDetail::UniqueField { field_id, .. } => {
                if let Some(name) = interner.resolve(SymId(*field_id)) {
                    syms.push((*field_id, name.to_string()));
                }
            }
            WitnessDetail::VerifiedCall { target_id, .. } => {
                if let Some(&key) = target_map.get(target_id) {
                    targets.push((*target_id, key.to_string()));
                }
            }
            _ => {}
        }
        for sub in &w.sub_witnesses {
            stack.push(sub);
        }
    }
    syms.sort_unstable_by_key(entry_id);
    syms.dedup_by_key(|e| e.0);
    targets.sort_unstable_by_key(entry_id);
    targets.dedup_by_key(|e| e.0);
    (syms, targets)
}

fn hash_witness_canonical(
    witness: &InjectivityWitness,
    syms: SymLookup<'_>,
    targets: &[(u32, String)],
) -> ContentAddress {
    let mut h = Hasher::new(Domain::Cert);
    h.write_str("zed.witness.injectivity.v1");
    hash_witness_into(&mut h, witness, syms, targets);
    h.finish()
}

fn hash_witness_into(
    h: &mut Hasher,
    witness: &InjectivityWitness,
    syms: SymLookup<'_>,
    targets: &[(u32, String)],
) {
    let mut stack = vec![witness];
    while let Some(w) = stack.pop() {
        h.write_u32(w.catalog_version);
        h.write_tag(w.entry.number());
        h.write_tag(invertibility_tag(w.invertibility));
        h.write_bool(w.requires_collision_atom);
        hash_detail(h, &w.detail, syms, targets);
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

/// Canonical `O(B)` sign + minimal little-endian magnitude hashing (no radix-10 formatting).
fn hash_int(h: &mut Hasher, n: &Int) {
    if n.is_zero() {
        h.write_tag(0);
        h.write_bytes(&[]);
        return;
    }
    h.write_tag(if n.is_negative() { 2 } else { 1 });
    if let Some(v) = n.as_small() {
        let abs = v.unsigned_abs();
        let bytes = abs.to_le_bytes();
        let len = 8 - (abs.leading_zeros() as usize / 8);
        h.write_bytes(&bytes[..len]);
    } else {
        let (_, mag) = n.to_bigint().to_bytes_le();
        h.write_bytes(&mag);
    }
}

fn hash_rat(h: &mut Hasher, r: &Rat) {
    hash_int(h, r.num_ref());
    hash_int(h, r.den_ref());
}

fn hash_sym_or_id(h: &mut Hasher, raw_id: u32, syms: SymLookup<'_>) {
    if let Some(name) = syms.resolve(raw_id) {
        h.write_tag(1);
        h.write_str(name);
    } else {
        h.write_tag(0);
        h.write_u32(raw_id);
    }
}

fn hash_detail(
    h: &mut Hasher,
    detail: &WitnessDetail,
    syms: SymLookup<'_>,
    targets: &[(u32, String)],
) {
    match detail {
        WitnessDetail::Identity => h.write_tag(1),
        WitnessDetail::Tagged { tag_id } => {
            h.write_tag(2);
            hash_sym_or_id(h, *tag_id, syms);
        }
        WitnessDetail::Permutation { order } => hash_permutation_detail(h, order),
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
            hash_verified_call(h, *target_id, *grade, targets);
        }
        WitnessDetail::UniqueField {
            field_id,
            grade,
            transactional,
        } => hash_unique_field_detail(h, *field_id, *grade, *transactional, syms),
        WitnessDetail::BitSwizzle {
            width_bits,
            basis_masks,
            inverse_masks,
            outer_affine,
        } => hash_bit_swizzle_detail(
            h,
            *width_bits,
            basis_masks,
            inverse_masks,
            outer_affine.as_ref(),
        ),
    }
}

fn hash_permutation_detail(h: &mut Hasher, order: &[u32]) {
    h.write_tag(3);
    h.write_u64(order.len() as u64);
    for &c in order {
        h.write_u32(c);
    }
}

fn hash_unique_field_detail(
    h: &mut Hasher,
    field_id: u32,
    grade: FacetProofGrade,
    transactional: bool,
    syms: SymLookup<'_>,
) {
    h.write_tag(15);
    hash_sym_or_id(h, field_id, syms);
    h.write_tag(grade_tag(grade));
    h.write_bool(transactional);
}

fn hash_bit_swizzle_detail(
    h: &mut Hasher,
    width_bits: u8,
    basis_masks: &[u64],
    inverse_masks: &[u64],
    outer_affine: Option<&(Int, Int)>,
) {
    h.write_tag(17);
    h.write_tag(width_bits);
    h.write_slice(basis_masks, |h, &m| h.write_u64(m));
    h.write_slice(inverse_masks, |h, &m| h.write_u64(m));
    match outer_affine {
        None => h.write_tag(0),
        Some((stride, offset)) => {
            h.write_tag(1);
            hash_int(h, stride);
            hash_int(h, offset);
        }
    }
}

fn hash_verified_call(
    h: &mut Hasher,
    target_id: u32,
    grade: FacetProofGrade,
    targets: &[(u32, String)],
) {
    h.write_tag(14);
    if let Ok(idx) = targets.binary_search_by_key(&target_id, entry_id) {
        h.write_tag(1);
        h.write_str(&targets[idx].1);
    } else {
        h.write_tag(0);
        h.write_u32(target_id);
    }
    h.write_tag(grade_tag(grade));
}
