//! Iterative α-invariant framed BLAKE3-256 content addressing for
//! [`PatchPlan`], [`SplicePlan`], and [`crate::patch::PatchLoweredIr`]
//! (`Domain::Zir`).
//!
//! All debug names, source spans, and raw `SymId` indices are excluded so
//! renaming binders or interning in a different order yields bit-identical
//! digests.

use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::hash_facts::hash_type;
use crate::ir::FuncId;
use crate::patch::{PatchEditSpec, PatchPlan, PatchUpdateOp, SplicePlan};

/// Domain-separation version tag for [`PatchPlan`] / [`SplicePlan`] BLAKE3 digests.
pub const PATCH_PLAN_HASH_TAG: &str = "zed.zir.patch_plan.v1";

/// Domain-separation version tag for [`crate::patch::PatchLoweredIr`] BLAKE3 digests.
pub const PATCH_LOWER_HASH_TAG: &str = "zed.zir.patch_lower.v1";

/// Computes the α-invariant framed BLAKE3-256 digest of `plan` under `Domain::Zir`.
#[must_use]
pub fn compute_patch_plan_digest(plan: &PatchPlan, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(PATCH_PLAN_HASH_TAG);
    h.write_u8(plan.op_kind.tag());
    h.write_u8(plan.target_kind.tag());
    hash_type(&mut h, &plan.key_ty, interner);
    hash_type(&mut h, &plan.val_ty, interner);
    h.write_option(plan.static_target_len.as_ref(), |h, &len| h.write_u64(len));
    h.write_u8(u8::from(plan.domain_prune.may_emit_exists));
    h.write_u8(u8::from(plan.domain_prune.may_emit_missing));
    h.write_u8(u8::from(plan.domain_prune.may_emit_oob));
    h.write_u64(plan.edits.len() as u64);
    for edit in &plan.edits {
        write_edit_spec(&mut h, edit);
    }
    h.finish()
}

/// Computes the α-invariant framed BLAKE3-256 digest of a [`SplicePlan`].
#[must_use]
pub fn compute_splice_plan_digest(plan: &SplicePlan, interner: &Interner) -> Digest {
    compute_patch_plan_digest(&plan.inner, interner)
}

/// Computes the deterministic framed BLAKE3-256 digest of a lowered RVSDG
/// patch/splice bundle over `(plan_digest, driver_fn, module_digest)`.
#[must_use]
pub fn compute_patch_lowered_digest(
    plan_digest: Digest,
    driver_fn: FuncId,
    module_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_str(PATCH_LOWER_HASH_TAG);
    h.write_bytes(plan_digest.as_bytes());
    h.write_u32(driver_fn.0);
    h.write_bytes(module_digest.as_bytes());
    h.finish()
}

fn write_edit_spec(h: &mut Hasher, edit: &PatchEditSpec) {
    h.write_u32(edit.slot);
    h.write_u64(edit.key.cast_unsigned());
    h.write_u8(u8::from(edit.is_seq_end));
    h.write_u64(edit.rank.cast_unsigned());
    h.write_u8(edit.kind.tag());
    h.write_option(edit.value.as_ref(), |h, &v| h.write_u64(v.cast_unsigned()));
    h.write_option(edit.update_op.as_ref(), |h, &op| write_update_op(h, op));
    h.write_option(edit.insert_origin_key.as_ref(), |h, &k| {
        h.write_u64(k.cast_unsigned());
    });
    h.write_u8(edit.presence.tag());
}

fn write_update_op(h: &mut Hasher, op: PatchUpdateOp) {
    h.write_u8(op.tag());
    match op {
        PatchUpdateOp::Identity => {}
        PatchUpdateOp::AddConst(d) | PatchUpdateOp::MulConst(d) => h.write_u64(d.cast_unsigned()),
        PatchUpdateOp::EmitFailureAtom(id) => h.write_u32(id),
    }
}
