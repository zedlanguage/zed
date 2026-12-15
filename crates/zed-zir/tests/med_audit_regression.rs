//! Regression tests for `ZIR-B-01` (recomputing canonical `PatchPlan` / `SplicePlan`
//! digests after `tree_shake_module` and `copy_attached_plans` remap dynamic IDs).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, DynamicPatchSpec, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PatchDomainPrune,
    PatchEditSpec, PatchOpKind, PatchPlan, PatchTargetKind, SplicePlan, TreeShakeRoots, ValueId,
    ZirModule, ZirType, collect_metadata_value_deps, copy_attached_plans,
    copy_attached_plans_into_builder, decode_patch_plan, decode_splice_plan, encode_patch_plan,
    encode_splice_plan, tree_shake_module, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_module_with_dead_func_and_dynamic_plans(
    interner: &mut Interner,
) -> Result<(ZirModule, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f_int = EdgeFact::typed(ZirType::Int);

    // Dead function at FuncId(0) so tree-shaking renumbers live FuncId(1) -> FuncId(0)
    // and shifts ValueIds.
    let dead_name = interner.intern("dead_helper");
    let (_, dead_root, _) = b.begin_function(dead_name, &[], false, sp)?;
    let (_, dead_c) = b.emit_const(dead_root, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?;
    b.set_region_results(dead_root, &[dead_c])?;

    // Live entry function at FuncId(1).
    let live_name = interner.intern("live_entry");
    let p_spec = ParamSpec {
        fact: f_int.clone(),
        name: None,
    };
    let (live_fid, live_root, pvs) = b.begin_function(live_name, &[p_spec], true, sp)?;
    b.set_entry(live_fid);
    let (_, base_v) = b.emit_const(live_root, ConstVal::Int(Int::from(1)), f_int.clone(), sp)?;
    let (_, post_v) = b.emit_const(live_root, ConstVal::Int(Int::from(2)), f_int.clone(), sp)?;
    b.set_region_results(live_root, &[post_v])?;

    let dyn_spec = DynamicPatchSpec {
        delta_src: pvs[0],
        update_lambda: Some(live_fid),
        base_version_edge: Some(base_v),
        post_version_edge: Some(post_v),
        max_dynamic_edits: Some(4),
        may_contain_insert: true,
        may_contain_delete: false,
        may_contain_update: true,
        keys_statically_in_domain: false,
    };

    let mut patch = PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: true,
            may_emit_missing: true,
            may_emit_oob: false,
        },
        Vec::<PatchEditSpec>::new(),
        None,
        sp,
        interner,
    );
    patch.dynamic_delta = Some(dyn_spec);
    patch.digest = patch.compute_digest(interner);
    assert!(patch.verify_digest(interner));

    let mut splice = SplicePlan::new(
        PatchTargetKind::Seq,
        ZirType::Int,
        ZirType::Int,
        None,
        PatchDomainPrune {
            may_emit_exists: false,
            may_emit_missing: true,
            may_emit_oob: true,
        },
        Vec::<PatchEditSpec>::new(),
        None,
        sp,
        interner,
    );
    splice.inner.dynamic_delta = Some(dyn_spec);
    splice.inner.digest = splice.inner.compute_digest(interner);
    assert!(splice.inner.verify_digest(interner));

    let mut m = b.finish();
    m.patch_plans.push(patch);
    m.splice_plans.push(splice);
    validate_module(&m)?;
    Ok((m, live_fid))
}

#[test]
fn zir_b_01_tree_shake_and_copy_attached_plans_recompute_dynamic_digests() -> TestRes {
    let mut interner = Interner::new();
    let (m, live_fid) = build_module_with_dead_func_and_dynamic_plans(&mut interner)?;

    let (shaken, stats) = tree_shake_module(&m, &TreeShakeRoots::Explicit(vec![live_fid]))?;
    assert_eq!(stats.funcs_removed, 1);
    assert_eq!(shaken.patch_plans.len(), 1);
    assert_eq!(shaken.splice_plans.len(), 1);

    let sp = &shaken.patch_plans[0];
    assert!(
        sp.verify_digest(&interner),
        "tree-shaken dynamic PatchPlan must have a recomputed valid digest"
    );
    let sp_bytes = encode_patch_plan(sp, &interner);
    let sp_dec = decode_patch_plan(&sp_bytes, &mut interner)?;
    assert_eq!(sp_dec.digest, sp.digest);

    let ss = &shaken.splice_plans[0];
    assert!(
        ss.inner.verify_digest(&interner),
        "tree-shaken dynamic SplicePlan must have a recomputed valid digest"
    );
    let ss_bytes = encode_splice_plan(ss, &interner);
    let ss_dec = decode_splice_plan(&ss_bytes, &mut interner)?;
    assert_eq!(ss_dec.inner.digest, ss.inner.digest);

    // Also verify `copy_attached_plans` recomputes digests when IDs shift.
    let mut dst = ZirModule::new();
    copy_attached_plans(
        &m,
        &mut dst,
        |v| Some(ValueId(v.0 + 7)),
        |f| Some(FuncId(f.0 + 3)),
    );
    assert_eq!(dst.patch_plans.len(), 1);
    assert_eq!(dst.splice_plans.len(), 1);
    assert!(dst.patch_plans[0].verify_digest(&interner));
    assert!(dst.splice_plans[0].inner.verify_digest(&interner));
    let cp_bytes = encode_patch_plan(&dst.patch_plans[0], &interner);
    let _ = decode_patch_plan(&cp_bytes, &mut interner)?;
    let cs_bytes = encode_splice_plan(&dst.splice_plans[0], &interner);
    let _ = decode_splice_plan(&cs_bytes, &mut interner)?;

    // Exercise copy_attached_plans_into_builder, pruned-edge drop, and collect_metadata_value_deps.
    let mut b2 = ModuleBuilder::new();
    copy_attached_plans_into_builder(&m, &mut b2, Some, Some);
    b2.extend_static_plans(&m);
    let m2 = b2.finish();
    assert_eq!(m2.patch_plans.len(), 2);
    assert_eq!(m2.splice_plans.len(), 2);
    let mut deps = Vec::new();
    collect_metadata_value_deps(&m2, &mut deps);
    assert!(!deps.is_empty());

    let mut dropped = ZirModule::new();
    copy_attached_plans(&m, &mut dropped, |_| None, |_| None);
    assert!(dropped.patch_plans.is_empty());
    assert!(dropped.splice_plans.is_empty());
    Ok(())
}
