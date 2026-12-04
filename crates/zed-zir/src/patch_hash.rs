//! Iterative α-invariant framed BLAKE3-256 content addressing for
//! [`PatchPlan`], [`SplicePlan`], and [`crate::patch::PatchLoweredIr`]
//! (`Domain::Zir`).
//!
//! All debug names, source spans, and raw `SymId` indices are excluded so
//! renaming binders or interning in a different order yields bit-identical
//! digests.

use zed_ds::DenseMap;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::hash_facts::hash_type;
use crate::ir::{FuncId, ValueId};
use crate::patch::{PatchEditSpec, PatchPlan, PatchUpdateOp, SplicePlan};
use crate::patch_dynamic::{write_dynamic_patch_alpha_hash, write_dynamic_patch_hash};

/// Domain-separation version tag for [`PatchPlan`] / [`SplicePlan`] BLAKE3 digests.
pub const PATCH_PLAN_HASH_TAG: &str = "zed.zir.patch_plan.v1";

/// Domain-separation version tag for [`crate::patch::PatchLoweredIr`] BLAKE3 digests.
pub const PATCH_LOWER_HASH_TAG: &str = "zed.zir.patch_lower.v1";

/// Computes the α-invariant framed BLAKE3-256 digest of `plan` under `Domain::Zir`.
#[must_use]
pub fn compute_patch_plan_digest(plan: &PatchPlan, interner: &Interner) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    write_patch_plan_core(&mut h, plan, interner);
    if let Some(spec) = &plan.dynamic_delta {
        write_dynamic_patch_hash(&mut h, spec);
    }
    h.finish()
}

/// Computes a module-scoped α-invariant BLAKE3-256 digest of `plan` committing
/// any attached [`crate::patch_dynamic::DynamicPatchSpec`] handles via their
/// α-invariant `value_digests` and `func_digests`.
#[must_use]
pub(crate) fn compute_patch_plan_alpha_digest(
    plan: &PatchPlan,
    interner: &Interner,
    value_digests: &DenseMap<ValueId, Digest>,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    write_patch_plan_core(&mut h, plan, interner);
    if let Some(spec) = &plan.dynamic_delta {
        write_dynamic_patch_alpha_hash(&mut h, spec, value_digests, func_digests);
    }
    h.finish()
}

/// Computes a module-scoped α-invariant BLAKE3-256 digest of a [`SplicePlan`].
#[must_use]
pub(crate) fn compute_splice_plan_alpha_digest(
    plan: &SplicePlan,
    interner: &Interner,
    value_digests: &DenseMap<ValueId, Digest>,
    func_digests: &DenseMap<FuncId, Digest>,
) -> Digest {
    compute_patch_plan_alpha_digest(&plan.inner, interner, value_digests, func_digests)
}

fn write_patch_plan_core(h: &mut Hasher, plan: &PatchPlan, interner: &Interner) {
    h.write_str(PATCH_PLAN_HASH_TAG);
    h.write_u8(plan.op_kind.tag());
    h.write_u8(plan.target_kind.tag());
    hash_type(h, &plan.key_ty, interner);
    hash_type(h, &plan.val_ty, interner);
    h.write_option(plan.static_target_len.as_ref(), |h, &len| h.write_u64(len));
    h.write_u8(u8::from(plan.domain_prune.may_emit_exists));
    h.write_u8(u8::from(plan.domain_prune.may_emit_missing));
    h.write_u8(u8::from(plan.domain_prune.may_emit_oob));
    h.write_u64(plan.edits.len() as u64);
    for edit in &plan.edits {
        write_edit_spec(h, edit);
    }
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
