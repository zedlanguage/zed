//! Shared attached-plan builder hooks, compaction remapping, and `PrimOp::CollPatch`
//! metadata helpers (`R4-01a/gen-zir`, `R4-01b/patch-splice`).

#![forbid(unsafe_code)]

use crate::builder::ModuleBuilder;
use crate::frames::FrameWindowPlan;
use crate::ir::{ConstVal, FuncId, NodeKind, ValueId, ValueOrigin, ZirModule};
use crate::patch::{PatchPlan, SplicePlan};
use zed_intern::Interner;

use crate::patch_dynamic::DynamicPatchSpec;
use crate::patch_hash::compute_patch_plan_digest;
use crate::stream_ir::StreamPlan;
use crate::theta::ThetaLoopPlan;

/// Mode flag on [`crate::PrimOp::CollPatch`]: positional atomic-wave `splice` (vs keyed `patch`).
pub const COLL_PATCH_FLAG_SPLICE: u32 = 1 << 0;
/// Mode flag on [`crate::PrimOp::CollPatch`]: delta values are nested `EditRank -> Edit(V)` maps.
pub const COLL_PATCH_FLAG_RANKED: u32 = 1 << 1;
/// Mode flag on [`crate::PrimOp::CollPatch`]: delta values are ordered `[Edit(V)]` arrays.
pub const COLL_PATCH_FLAG_ARRAY_EDITS: u32 = 1 << 2;
/// Mode flag on [`crate::PrimOp::CollPatch`]: enforce runtime `#outOfBounds` pre-validation.
pub const COLL_PATCH_FLAG_CHECK_OOB: u32 = 1 << 3;
/// Mode flag on [`crate::PrimOp::CollPatch`]: target collection is a keyed `PMap` (vs `PVec`).
pub const COLL_PATCH_FLAG_MAP: u32 = 1 << 4;
/// Mode flag on [`crate::PrimOp::CollPatch`]: delta may contain `#update(closure)` callbacks.
pub const COLL_PATCH_FLAG_MAY_UPDATE: u32 = 1 << 5;

impl ModuleBuilder {
    /// Attaches a validated [`ThetaLoopPlan`] to the module under construction.
    pub fn attach_theta_plan(&mut self, plan: ThetaLoopPlan) {
        self.module_mut().theta_plans.push(plan);
    }

    /// Attaches a validated [`FrameWindowPlan`] to the module under construction.
    pub fn attach_frame_plan(&mut self, plan: FrameWindowPlan) {
        self.module_mut().frame_plans.push(plan);
    }

    /// Attaches a validated [`PatchPlan`] to the module under construction.
    pub fn attach_patch_plan(&mut self, plan: PatchPlan) {
        self.module_mut().patch_plans.push(plan);
    }

    /// Attaches a validated [`SplicePlan`] to the module under construction.
    pub fn attach_splice_plan(&mut self, plan: SplicePlan) {
        self.module_mut().splice_plans.push(plan);
    }

    /// Attaches a validated [`StreamPlan`] to the module under construction.
    pub fn attach_stream_plan(&mut self, plan: StreamPlan) {
        self.module_mut().stream_plans.push(plan);
    }

    /// Extends all static attached plan tables from `src` when dynamic value IDs
    /// have already been stripped upstream.
    pub fn extend_static_plans(&mut self, src: &ZirModule) {
        let dst = self.module_mut();
        dst.theta_plans.extend_from_slice(&src.theta_plans);
        dst.frame_plans.extend_from_slice(&src.frame_plans);
        dst.patch_plans.extend_from_slice(&src.patch_plans);
        dst.splice_plans.extend_from_slice(&src.splice_plans);
        dst.stream_plans.extend_from_slice(&src.stream_plans);
    }
}

fn remap_dynamic_spec_opt(
    spec: &DynamicPatchSpec,
    map_val: &impl Fn(ValueId) -> Option<ValueId>,
    map_func: &impl Fn(FuncId) -> Option<FuncId>,
) -> Option<DynamicPatchSpec> {
    let delta_src = map_val(spec.delta_src)?;
    let update_lambda = match spec.update_lambda {
        Some(fid) => Some(map_func(fid)?),
        None => None,
    };
    let (base_version_edge, post_version_edge) =
        match (spec.base_version_edge, spec.post_version_edge) {
            (Some(b), Some(p)) => match (map_val(b), map_val(p)) {
                (Some(nb), Some(np)) if nb != np && nb != delta_src && np != delta_src => {
                    (Some(nb), Some(np))
                }
                _ => (None, None),
            },
            _ => (None, None),
        };
    Some(DynamicPatchSpec {
        delta_src,
        update_lambda,
        base_version_edge,
        post_version_edge,
        max_dynamic_edits: spec.max_dynamic_edits,
        may_contain_insert: spec.may_contain_insert,
        may_contain_delete: spec.may_contain_delete,
        may_contain_update: spec.may_contain_update,
        keys_statically_in_domain: spec.keys_statically_in_domain,
    })
}

/// Copies and remaps all specialized attached plan tables (`theta_plans`,
/// `frame_plans`, `patch_plans`, `splice_plans`, `stream_plans`) from `src`
/// into `dst` in `O(|plans|)` time using `interner` for α-invariant patch/splice digests.
pub fn copy_attached_plans_with_interner(
    src: &ZirModule,
    dst: &mut ZirModule,
    interner: &Interner,
    map_val: impl Fn(ValueId) -> Option<ValueId>,
    map_func: impl Fn(FuncId) -> Option<FuncId>,
) {
    dst.theta_plans.extend(src.theta_plans.iter().cloned());
    dst.frame_plans.extend(src.frame_plans.iter().cloned());
    dst.stream_plans.extend(src.stream_plans.iter().cloned());
    for plan in &src.patch_plans {
        match &plan.dynamic_delta {
            None => dst.patch_plans.push(plan.clone()),
            Some(spec) => {
                if let Some(remapped) = remap_dynamic_spec_opt(spec, &map_val, &map_func) {
                    let mut cloned = plan.clone();
                    cloned.dynamic_delta = Some(remapped);
                    cloned.digest = compute_patch_plan_digest(&cloned, interner);
                    dst.patch_plans.push(cloned);
                }
            }
        }
    }
    for plan in &src.splice_plans {
        match &plan.inner.dynamic_delta {
            None => dst.splice_plans.push(plan.clone()),
            Some(spec) => {
                if let Some(remapped) = remap_dynamic_spec_opt(spec, &map_val, &map_func) {
                    let mut cloned = plan.clone();
                    cloned.inner.dynamic_delta = Some(remapped);
                    cloned.inner.digest = compute_patch_plan_digest(&cloned.inner, interner);
                    dst.splice_plans.push(cloned);
                }
            }
        }
    }
}

/// Copies and remaps all specialized attached plan tables from `src` into `dst`.
///
/// Prefer [`copy_attached_plans_with_interner`] when plans carry interned `Atom`/`Record` types.
pub fn copy_attached_plans(
    src: &ZirModule,
    dst: &mut ZirModule,
    map_val: impl Fn(ValueId) -> Option<ValueId>,
    map_func: impl Fn(FuncId) -> Option<FuncId>,
) {
    copy_attached_plans_with_interner(src, dst, &Interner::new(), map_val, map_func);
}

/// Copies and remaps all specialized attached plan tables from `src` into `builder`
/// using `interner` for α-invariant patch/splice digests.
pub fn copy_attached_plans_into_builder_with_interner(
    src: &ZirModule,
    builder: &mut ModuleBuilder,
    interner: &Interner,
    map_val: impl Fn(ValueId) -> Option<ValueId>,
    map_func: impl Fn(FuncId) -> Option<FuncId>,
) {
    copy_attached_plans_with_interner(src, builder.module_mut(), interner, map_val, map_func);
}

/// Copies and remaps all specialized attached plan tables from `src` into `builder`.
pub fn copy_attached_plans_into_builder(
    src: &ZirModule,
    builder: &mut ModuleBuilder,
    map_val: impl Fn(ValueId) -> Option<ValueId>,
    map_func: impl Fn(FuncId) -> Option<FuncId>,
) {
    copy_attached_plans(src, builder.module_mut(), map_val, map_func);
}

/// Collects all [`ValueId`]s referenced by keypaths or dynamic patch/splice plans.
pub fn collect_metadata_value_deps(module: &ZirModule, out: &mut impl Extend<ValueId>) {
    out.extend(module.keypaths.iter().flat_map(|kp| {
        kp.source.into_iter().chain(
            kp.keypath
                .as_slice()
                .iter()
                .filter_map(|s| s.dynamic_value()),
        )
    }));
    for spec in module
        .patch_plans
        .iter()
        .filter_map(|p| p.dynamic_delta.as_ref())
        .chain(
            module
                .splice_plans
                .iter()
                .filter_map(|s| s.inner.dynamic_delta.as_ref()),
        )
    {
        out.extend(std::iter::once(spec.delta_src));
        out.extend(spec.base_version_edge);
        out.extend(spec.post_version_edge);
    }
}

/// Returns `true` unless `inputs[2]` on a [`crate::PrimOp::CollPatch`] node is a
/// constant flag integer with [`COLL_PATCH_FLAG_MAY_UPDATE`] cleared.
#[must_use]
pub fn coll_patch_may_update(module: &ZirModule, inputs: &[ValueId]) -> bool {
    let Some(ValueOrigin::NodeOutput { node, .. }) = inputs
        .get(2)
        .and_then(|&v| module.values.get(v))
        .map(|d| d.origin)
    else {
        return true;
    };
    !matches!(
        module.nodes.get(node).map(|n| n.kind),
        Some(NodeKind::Const(c))
            if matches!(
                module.consts.get(c),
                Some(ConstVal::Int(f))
                    if f.to_i64().is_some_and(|b| (b as u32 & COLL_PATCH_FLAG_MAY_UPDATE) == 0)
            )
    )
}
