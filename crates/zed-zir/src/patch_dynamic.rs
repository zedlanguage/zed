//! Dynamic RVSDG-keyed batch specification, validation, hashing, and binary
//! codec for Tier-2 versioned `patch` / `splice` plans (`F-15`).

#![forbid(unsafe_code)]

use zed_ds::DenseMap;
use zed_hash::{Digest, Hasher};
use zed_intern::Interner;

use crate::ir::{FuncId, ValueId};
use crate::patch::{PatchEditKind, PatchOpKind, PatchPlan, PatchTargetKind};
use crate::patch_validate::PatchPlanError;
use crate::theta_codec_ty::{Reader, push_opt_u32, push_u32, push_u64};
use crate::theta_validate::ThetaError;

/// Dynamic RVSDG-keyed batch descriptor attached to a [`PatchPlan`] or [`crate::SplicePlan`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DynamicPatchSpec {
    /// RVSDG value edge supplying the runtime `(K, EditTag, V)` delta family.
    pub delta_src: ValueId,
    /// Optional ZIR function `(old_val, payload) -> new_val` for dynamic `#update(f)`.
    pub update_lambda: Option<FuncId>,
    /// Explicit pre-patch immutable collection version edge (`ver_base`).
    pub base_version_edge: Option<ValueId>,
    /// Explicit post-patch immutable collection version edge (`ver_post`).
    pub post_version_edge: Option<ValueId>,
    /// Optional statically proven upper bound on runtime delta cardinality.
    pub max_dynamic_edits: Option<u64>,
    /// `true` iff the runtime delta family may contain `#insert` edits.
    pub may_contain_insert: bool,
    /// `true` iff the runtime delta family may contain `#delete` edits.
    pub may_contain_delete: bool,
    /// `true` iff the runtime delta family may contain `#update` edits.
    pub may_contain_update: bool,
    /// `true` iff all runtime delta keys are statically proved in-domain (`k <: L`).
    pub keys_statically_in_domain: bool,
}

/// One runtime edit entry in a dynamic delta batch (`F-15`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct DynamicDeltaEntry {
    /// Target key (map key, rank index, or `Seq` origin key).
    pub key: i64,
    /// Edit operation kind (`Set`, `Insert`, `Delete`, `Update`).
    pub kind: PatchEditKind,
    /// Payload value (new value for `Set`/`Insert`, operand for `Update`, `0` for `Delete`).
    pub value: i64,
}

impl DynamicPatchSpec {
    pub(crate) fn validate_delta_len(&self, len: usize) -> Result<(), PatchPlanError> {
        if let Some(max) = self.max_dynamic_edits
            && (len as u64) > max
        {
            return Err(PatchPlanError::InvalidDynamicPatch {
                reason: "runtime delta length exceeds declared max_dynamic_edits",
            });
        }
        Ok(())
    }

    /// Creates a minimal [`DynamicPatchSpec`] over `delta_src` with conservative dynamic flags.
    #[inline]
    #[must_use]
    pub const fn new(delta_src: ValueId) -> Self {
        Self {
            delta_src,
            update_lambda: None,
            base_version_edge: None,
            post_version_edge: None,
            max_dynamic_edits: None,
            may_contain_insert: false,
            may_contain_delete: false,
            may_contain_update: false,
            keys_statically_in_domain: false,
        }
    }

    /// Attaches explicit immutable `(base_version_edge, post_version_edge)` separation.
    #[inline]
    #[must_use]
    pub const fn with_version_edges(mut self, base: ValueId, post: ValueId) -> Self {
        self.base_version_edge = Some(base);
        self.post_version_edge = Some(post);
        self
    }

    /// Attaches a ZIR `update_lambda` and marks `may_contain_update = true`.
    #[inline]
    #[must_use]
    pub const fn with_update_lambda(mut self, func: FuncId) -> Self {
        self.update_lambda = Some(func);
        self.may_contain_update = true;
        self
    }
}

impl PatchPlan {
    /// Attaches a [`DynamicPatchSpec`] and recomputes the α-invariant digest.
    #[must_use]
    pub fn with_dynamic_delta(mut self, spec: DynamicPatchSpec, interner: &Interner) -> Self {
        self.dynamic_delta = Some(spec);
        self.digest = self.compute_digest(interner);
        self
    }
}

impl crate::patch::SplicePlan {
    /// Attaches a [`DynamicPatchSpec`] to the underlying splice plan and recomputes its digest.
    #[must_use]
    pub fn with_dynamic_delta(mut self, spec: DynamicPatchSpec, interner: &Interner) -> Self {
        self.inner = self.inner.with_dynamic_delta(spec, interner);
        self
    }
}

/// Validates a [`PatchPlan`] carrying `dynamic_delta = Some(spec)` in `O(1)`.
pub(crate) fn validate_dynamic_patch_plan(
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
) -> Result<(), PatchPlanError> {
    if !plan.edits.is_empty() {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "dynamic patch plan must not mix static literal edits",
        });
    }
    validate_dynamic_version_separation(spec)?;
    validate_dynamic_target_ops(plan, spec)?;
    validate_dynamic_domain_prune(plan, spec)
}

fn validate_dynamic_version_separation(spec: &DynamicPatchSpec) -> Result<(), PatchPlanError> {
    match (spec.base_version_edge, spec.post_version_edge) {
        (Some(base), Some(post)) => {
            if base == post {
                return Err(PatchPlanError::VersionEdgeAliasing {
                    reason: "base_version_edge and post_version_edge must be distinct",
                });
            }
            if base == spec.delta_src || post == spec.delta_src {
                return Err(PatchPlanError::VersionEdgeAliasing {
                    reason: "version edges must not alias delta_src",
                });
            }
        }
        (Some(_), None) | (None, Some(_)) => {
            return Err(PatchPlanError::InvalidDynamicPatch {
                reason: "base_version_edge and post_version_edge must both be set or both None",
            });
        }
        (None, None) => {}
    }
    if spec.update_lambda.is_some() && !spec.may_contain_update {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "update_lambda requires may_contain_update = true",
        });
    }
    Ok(())
}

fn validate_dynamic_target_ops(
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
) -> Result<(), PatchPlanError> {
    if plan.op_kind == PatchOpKind::Patch
        && plan.target_kind == PatchTargetKind::RankArray
        && (spec.may_contain_insert || spec.may_contain_delete)
    {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "rank-level dynamic patch forbids #insert and #delete; use splice",
        });
    }
    if plan.op_kind == PatchOpKind::Patch
        && plan.target_kind == PatchTargetKind::Seq
        && spec.may_contain_insert
    {
        return Err(PatchPlanError::InvalidDynamicPatch {
            reason: "Seq dynamic patch forbids #insert; use splice",
        });
    }
    Ok(())
}

fn validate_dynamic_domain_prune(
    plan: &PatchPlan,
    spec: &DynamicPatchSpec,
) -> Result<(), PatchPlanError> {
    let dp = plan.domain_prune;
    if (plan.op_kind == PatchOpKind::Splice || plan.target_kind == PatchTargetKind::RankArray)
        && dp.may_emit_exists
    {
        return Err(PatchPlanError::InvalidDomainPrune {
            reason: "#exists is impossible for splice or rank-array targets",
        });
    }
    if matches!(
        plan.target_kind,
        PatchTargetKind::Map | PatchTargetKind::FunctionOverride
    ) && dp.may_emit_oob
    {
        return Err(PatchPlanError::InvalidDomainPrune {
            reason: "#outOfBounds is impossible for Map or FunctionOverride targets",
        });
    }
    let need_exists = plan.op_kind == PatchOpKind::Patch
        && spec.may_contain_insert
        && matches!(
            plan.target_kind,
            PatchTargetKind::Map | PatchTargetKind::FunctionOverride
        );
    if need_exists && !dp.may_emit_exists {
        return Err(PatchPlanError::InvalidDomainPrune {
            reason: "cannot prune undischarged #exists atom on dynamic patch",
        });
    }
    if !spec.keys_statically_in_domain {
        let need_missing = (plan.op_kind == PatchOpKind::Splice
            && plan.target_kind == PatchTargetKind::Seq)
            || ((spec.may_contain_delete || spec.may_contain_update)
                && plan.target_kind != PatchTargetKind::RankArray);
        if need_missing && !dp.may_emit_missing {
            return Err(PatchPlanError::InvalidDomainPrune {
                reason: "cannot prune undischarged #missing atom on dynamic patch",
            });
        }
        if plan.target_kind == PatchTargetKind::RankArray && !dp.may_emit_oob {
            return Err(PatchPlanError::InvalidDomainPrune {
                reason: "cannot prune undischarged #outOfBounds atom on dynamic rank patch",
            });
        }
    }
    Ok(())
}

/// Mixes `spec` into a standalone `PatchPlan` BLAKE3 hasher.
pub(crate) fn write_dynamic_patch_hash(h: &mut Hasher, spec: &DynamicPatchSpec) {
    h.write_u8(1);
    h.write_u32(spec.delta_src.0);
    h.write_option(spec.update_lambda.as_ref(), |h, f| h.write_u32(f.0));
    h.write_option(spec.base_version_edge.as_ref(), |h, v| h.write_u32(v.0));
    h.write_option(spec.post_version_edge.as_ref(), |h, v| h.write_u32(v.0));
    write_dynamic_patch_flags(h, spec);
}

/// Mixes `spec` into a module-scoped α-invariant BLAKE3 hasher committing all
/// RVSDG handles strictly via their `value_digests` and `func_digests`.
pub(crate) fn write_dynamic_patch_alpha_hash(
    h: &mut Hasher,
    spec: &DynamicPatchSpec,
    value_digests: &DenseMap<ValueId, Digest>,
    func_digests: &DenseMap<FuncId, Digest>,
) {
    h.write_u8(2);
    let delta_d = value_digests.get(spec.delta_src).copied();
    h.write_option(delta_d.as_ref(), |h, &d| h.write_digest(d));
    let lam_d = spec
        .update_lambda
        .and_then(|f| func_digests.get(f).copied());
    h.write_option(lam_d.as_ref(), |h, &d| h.write_digest(d));
    let base_d = spec
        .base_version_edge
        .and_then(|v| value_digests.get(v).copied());
    h.write_option(base_d.as_ref(), |h, &d| h.write_digest(d));
    let post_d = spec
        .post_version_edge
        .and_then(|v| value_digests.get(v).copied());
    h.write_option(post_d.as_ref(), |h, &d| h.write_digest(d));
    write_dynamic_patch_flags(h, spec);
}

fn write_dynamic_patch_flags(h: &mut Hasher, spec: &DynamicPatchSpec) {
    h.write_option(spec.max_dynamic_edits.as_ref(), |h, &n| h.write_u64(n));
    h.write_u8(u8::from(spec.may_contain_insert));
    h.write_u8(u8::from(spec.may_contain_delete));
    h.write_u8(u8::from(spec.may_contain_update));
    h.write_u8(u8::from(spec.keys_statically_in_domain));
}

/// Encodes `spec` into canonical binary bytes.
pub(crate) fn encode_dynamic_patch_spec(buf: &mut Vec<u8>, spec: &DynamicPatchSpec) {
    push_u32(buf, spec.delta_src.0);
    push_opt_u32(buf, spec.update_lambda.map(|f| f.0));
    push_opt_u32(buf, spec.base_version_edge.map(|v| v.0));
    push_opt_u32(buf, spec.post_version_edge.map(|v| v.0));
    match spec.max_dynamic_edits {
        Some(n) => {
            buf.push(1);
            push_u64(buf, n);
        }
        None => buf.push(0),
    }
    buf.push(u8::from(spec.may_contain_insert));
    buf.push(u8::from(spec.may_contain_delete));
    buf.push(u8::from(spec.may_contain_update));
    buf.push(u8::from(spec.keys_statically_in_domain));
}

/// Decodes a [`DynamicPatchSpec`] from canonical binary bytes.
pub(crate) fn decode_dynamic_patch_spec(
    r: &mut Reader<'_>,
) -> Result<DynamicPatchSpec, PatchPlanError> {
    let delta_src = ValueId(map_r(r.read_u32())?);
    let update_lambda = map_r(r.read_opt_u32())?.map(FuncId);
    let base_version_edge = map_r(r.read_opt_u32())?.map(ValueId);
    let post_version_edge = map_r(r.read_opt_u32())?.map(ValueId);
    let max_dynamic_edits = match map_r(r.read_u8())? {
        0 => None,
        1 => Some(map_r(r.read_u64())?),
        _ => {
            return Err(PatchPlanError::Codec {
                reason: "invalid dynamic edit bound tag",
            });
        }
    };
    let may_contain_insert = map_r(r.read_bool())?;
    let may_contain_delete = map_r(r.read_bool())?;
    let may_contain_update = map_r(r.read_bool())?;
    let keys_statically_in_domain = map_r(r.read_bool())?;
    Ok(DynamicPatchSpec {
        delta_src,
        update_lambda,
        base_version_edge,
        post_version_edge,
        max_dynamic_edits,
        may_contain_insert,
        may_contain_delete,
        may_contain_update,
        keys_statically_in_domain,
    })
}

fn map_r<T>(res: Result<T, ThetaError>) -> Result<T, PatchPlanError> {
    res.map_err(|err| PatchPlanError::Codec {
        reason: match err {
            ThetaError::Codec { reason } => reason,
            _ => "unexpected reader failure",
        },
    })
}
