//! Iterative framed BLAKE3-256 content addressing for ZIR [`ScanPlan`] and
//! [`ScanLoweredIr`] descriptors (`Domain::Zir`).

use zed_hash::{Digest, Domain, Hasher};

use crate::ir::FuncId;
use crate::scan::{
    AssociativeCombiner, AtomicCombiner, BlellochPhase, ScanCombineSlot, ScanIdentity, ScanPlan,
};

/// Domain-separation version tag for [`ScanPlan`] BLAKE3 digests.
pub const SCAN_PLAN_HASH_TAG: &str = "zed.zir.scan_plan.v1";

/// Domain-separation version tag for [`crate::scan::ScanLoweredIr`] BLAKE3 digests.
pub const SCAN_LOWER_HASH_TAG: &str = "zed.zir.scan_lower.v1";

/// Computes the deterministic framed BLAKE3-256 digest of `plan` under `Domain::Zir`.
#[must_use]
pub fn compute_scan_plan_digest(plan: &ScanPlan) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(SCAN_PLAN_HASH_TAG);
    h.write_u8(plan.direction.tag());
    write_associative_combiner(&mut h, &plan.combiner);
    h.write_u8(plan.strategy.tag());
    write_identity_iter(&mut h, &plan.identity);
    h.write_u8(u8::from(plan.proof.associative));
    h.write_u8(u8::from(plan.proof.commutative));
    h.write_u8(u8::from(plan.proof.idempotent));
    h.write_u8(u8::from(plan.proof.has_identity));
    h.write_u8(u8::from(plan.proof.monotone_non_decreasing));
    h.write_u8(u8::from(plan.proof.strictly_increasing));
    h.finish()
}

/// Computes the deterministic framed BLAKE3-256 digest of a lowered Blelloch
/// scan bundle combining `plan_digest`, ordered `phases`, the four lowered
/// kernel `FuncId`s `(lift, combine, project, driver)`, and the α-invariant
/// `module_digest`.
#[must_use]
pub fn compute_scan_lowered_digest(
    plan_digest: Digest,
    phases: &[BlellochPhase],
    funcs: [FuncId; 4],
    module_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(SCAN_LOWER_HASH_TAG);
    h.write_bytes(plan_digest.as_bytes());
    h.write_u64(phases.len() as u64);
    for &p in phases {
        h.write_u8(p.tag());
    }
    for f in funcs {
        h.write_u32(f.0);
    }
    h.write_bytes(module_digest.as_bytes());
    h.finish()
}

fn write_associative_combiner(h: &mut Hasher, comb: &AssociativeCombiner) {
    match comb {
        AssociativeCombiner::Single(atom) => {
            h.write_u8(1);
            write_atomic_combiner(h, *atom);
        }
        AssociativeCombiner::Tupled(slots) => {
            h.write_u8(2);
            h.write_u64(slots.len() as u64);
            for slot in slots {
                write_slot(h, slot);
            }
        }
    }
}

fn write_slot(h: &mut Hasher, slot: &ScanCombineSlot) {
    h.write_u32(slot.slot_index);
    h.write_u8(slot.carrier.tag());
    write_atomic_combiner(h, slot.combiner);
    write_identity_iter(h, &slot.identity);
    h.write_u64(slot.depends_on_slots.len() as u64);
    for &dep in &slot.depends_on_slots {
        h.write_u32(dep);
    }
}

fn write_atomic_combiner(h: &mut Hasher, atom: AtomicCombiner) {
    match atom {
        AtomicCombiner::DirectMonoid { op, carrier } => {
            h.write_u8(1);
            h.write_u8(op.tag());
            h.write_u8(carrier.tag());
        }
        AtomicCombiner::AffineLinear { semiring, carrier } => {
            h.write_u8(2);
            h.write_u8(semiring.tag());
            h.write_u8(carrier.tag());
        }
        AtomicCombiner::MatrixAffine {
            semiring,
            carrier,
            dim,
        } => {
            h.write_u8(3);
            h.write_u8(semiring.tag());
            h.write_u8(carrier.tag());
            h.write_u8(dim);
        }
        AtomicCombiner::FiniteStateMap { states } => {
            h.write_u8(4);
            h.write_u32(states);
        }
        AtomicCombiner::SequentialFallback { carrier } => {
            h.write_u8(5);
            h.write_u8(carrier.tag());
        }
    }
}

fn write_identity_iter(h: &mut Hasher, root: &ScanIdentity) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match id {
            ScanIdentity::IntZero => h.write_u8(1),
            ScanIdentity::IntOne => h.write_u8(2),
            ScanIdentity::IntMinusOne => h.write_u8(3),
            ScanIdentity::RatZero => h.write_u8(4),
            ScanIdentity::RatOne => h.write_u8(5),
            ScanIdentity::BoolTrue => h.write_u8(6),
            ScanIdentity::BoolFalse => h.write_u8(7),
            ScanIdentity::FloatNegZero => h.write_u8(8),
            ScanIdentity::FloatOne => h.write_u8(9),
            ScanIdentity::FloatPosInf => h.write_u8(18),
            ScanIdentity::FloatNegInf => h.write_u8(19),
            ScanIdentity::EmptyStr => h.write_u8(10),
            ScanIdentity::EmptyBytes => h.write_u8(11),
            ScanIdentity::EmptyArray => h.write_u8(12),
            ScanIdentity::AffineIdentity(sr) => {
                h.write_u8(13);
                h.write_u8(sr.tag());
            }
            ScanIdentity::MatrixIdentity { dim, semiring } => {
                h.write_u8(14);
                h.write_u8(*dim);
                h.write_u8(semiring.tag());
            }
            ScanIdentity::FsmIdentity { states } => {
                h.write_u8(15);
                h.write_u32(*states);
            }
            ScanIdentity::Tuple(elems) => {
                h.write_u8(16);
                h.write_u64(elems.len() as u64);
                for elem in elems.iter().rev() {
                    stack.push(elem);
                }
            }
            ScanIdentity::NoIdentity => h.write_u8(17),
        }
    }
}
