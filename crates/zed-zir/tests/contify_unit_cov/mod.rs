//! Unit coverage tests for [`crate::contify_hierarchy`] and [`crate::contify_meta`]:
//! - `NodeRemapInfo` and `ValueKeyPath` provenance preservation across single-call
//!   and join-point contification rewrites (including root, derived, static,
//!   dynamic, and unmapped keypath coordinates),
//! - `RegionHierarchy::lca` (`dominates(b, a)`, depth swap, multi-bit `lift`, and
//!   binary-lifting climb),
//! - `for_each_dynamic_patch_val` (`None` vs `Some` deltas and version edges),
//! - `discover_lambdas`, `find_tail_node`, and `classify_calls` edge paths.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_ds::{BitSet, Id};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use crate::contify::{ContifySkipReason, contify_module, contify_module_in_place};
use crate::contify_dom::plan_contification;
use crate::contify_flow::{ValFlow, analyze_flow};
use crate::contify_hierarchy::{
    build_region_hierarchy, classify_calls, discover_lambdas, find_tail_node,
    for_each_dynamic_patch_val,
};
use crate::contify_meta::{ContifyMetaIndex, TailReachIndex};
use crate::contify_rewrite::rewrite_module;
use crate::ir::arena_push;
use crate::{
    ApplyTarget, ConstVal, DynamicPatchSpec, EdgeFact, EmptyLevelPolicy, IdSpan, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, Node, NodeKind, OriginDescriptor, ParamSpec, PatchDomainPrune,
    PatchOpKind, PatchPlan, PatchTargetKind, RegionKind, SplicePlan, ValueId, ValueKeyPath,
    ZirError, ZirType, analyze_liveness, validate_module,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn contify_meta_preserves_remaps_and_keypaths_and_drops_unmapped_deps() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let orig = OriginDescriptor::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let map_f = EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)));
    let pred_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Bool],
    });
    let lam_f = EdgeFact::typed(ZirType::Function {
        params: vec![map_f.ty.clone(), ZirType::Int],
        results: vec![map_f.ty.clone()],
    });
    let jp_f = EdgeFact::typed(ZirType::Function {
        params: vec![map_f.ty.clone()],
        results: vec![map_f.ty.clone()],
    });

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("remap_kp_contify"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(pred_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    // Root `emit_discard` in `r0` carrying `NodeRemapInfo` + root `ValueKeyPath`.
    let root_kp = ValueKeyPath::root(ps[1], KeyPath::from_steps(vec![KeyStep::SeqKey(0)]), orig);
    let (host_disc_nid, host_disc_v) = b.emit_discard(
        r0,
        ps[1],
        ps[2],
        true,
        EmptyLevelPolicy::PreserveEmpty,
        Some(root_kp),
        map_f.clone(),
        syn,
    )?;

    // Join-point lambda `jp(m)` with captures `[ps[2], ps[3]]` -> `jp_p[1], jp_p[2]`.
    let (jp_r, jp_p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(pred_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
    )?;
    let (_, jp_disc_v) = b.emit_discard(
        jp_r,
        jp_p[0],
        jp_p[1],
        false,
        EmptyLevelPolicy::DropExplicit,
        None,
        map_f.clone(),
        syn,
    )?;
    b.attach_keypath(ValueKeyPath::derived(
        jp_disc_v,
        jp_p[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(jp_p[2]), KeyStep::SeqKey(2)]),
        orig,
    ))?;
    b.set_region_results(jp_r, &[jp_disc_v])?;
    let (_, jp_v) = b.emit_lambda(r0, jp_r, 1, 1, &[ps[2], ps[3]], jp_f.clone(), syn)?;

    // Single-call lambda `lam(m, k)` with captures `[ps[0], ps[2], jp_v]` -> `lam_p[2..5]`.
    let (lam_r, lam_p) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(pred_f),
            ParamSpec::new(jp_f),
        ],
    )?;
    let (lam_disc_nid, lam_disc_v) = b.emit_discard(
        lam_r,
        lam_p[0],
        lam_p[3],
        true,
        EmptyLevelPolicy::PreserveEmpty,
        None,
        map_f.clone(),
        syn,
    )?;
    b.attach_keypath(ValueKeyPath::derived(
        lam_disc_v,
        lam_p[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(lam_p[1]), KeyStep::SeqKey(1)]),
        orig,
    ))?;

    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c0) = b.emit_apply(
        gb0,
        ApplyTarget::Indirect,
        &[lam_p[4], lam_disc_v],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(gb0, &c0)?;

    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c1) = b.emit_apply(
        gb1,
        ApplyTarget::Indirect,
        &[lam_p[4], lam_p[0]],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(gb1, &c1)?;

    let (_, g_outs) = b.emit_gamma(
        lam_r,
        lam_p[2],
        &[],
        &[gb0, gb1],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(lam_r, &g_outs)?;
    let (_, lam_v) = b.emit_lambda(r0, lam_r, 2, 1, &[ps[0], ps[2], jp_v], lam_f, syn)?;

    let (_, top_call) = b.emit_apply(
        r0,
        ApplyTarget::Indirect,
        &[lam_v, host_disc_v, ps[3]],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(r0, &top_call)?;

    let module = b.finish();
    validate_module(&module)?;

    let meta = ContifyMetaIndex::build(&module);
    assert!(meta.remap_index(host_disc_nid).is_some());
    assert!(meta.remap_index(lam_disc_nid).is_some());
    assert!(meta.keypath_index(host_disc_v).is_some());
    assert!(meta.keypath_index(ps[0]).is_none());
    assert!(meta.par_fork_index(host_disc_nid).is_none());

    let (rewritten, stats) = contify_module(&module)?;
    validate_module(&rewritten)?;
    assert_eq!(stats.lambdas_contified, 2);
    assert_eq!(rewritten.remaps.len(), 3);
    assert_eq!(rewritten.keypaths.len(), 3);

    let mut in_place = module.clone();
    let stats_ip = contify_module_in_place(&mut in_place)?;
    assert_eq!(stats_ip.lambdas_contified, 2);

    // Exercise `remap_keypath` `None` returns for unmapped `source` and `DynamicKey`,
    // plus `TailReachIndex` edge branches when `call_site` / `member_group` are cleared.
    let flow = analyze_flow(&module)?;
    let mut planned = plan_contification(&module, flow)?;
    let mut unmapped_mod = module.clone();
    unmapped_mod.keypaths.push(ValueKeyPath::derived(
        ps[0],
        ValueId(9999),
        LineageTransform::Preserve,
        KeyPath::root(),
        orig,
    ));
    unmapped_mod.keypaths.push(ValueKeyPath::root(
        ps[3],
        KeyPath::from_steps(vec![KeyStep::DynamicKey(ValueId(9999))]),
        orig,
    ));
    let dropped_kp_mod = rewrite_module(&unmapped_mod, &planned)?;
    assert_eq!(dropped_kp_mod.keypaths.len(), 3);

    planned.member_group[0] = None;
    let _ = TailReachIndex::build(&module, &planned);
    Ok(())
}

#[test]
fn contify_hierarchy_lca_dynamic_patches_tail_node_and_orphan_calls() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // Build a deep asymmetric Gamma tree (`depth(deep) == 4`, `depth(shallow) == 1`)
    // to exercise `lca(deep, ancestor)` (`dominates(b, a)`), `depth[a] < depth[b]` swap,
    // multi-bit `lift`, and binary-lifting climb.
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("deep_lca"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let make_leaf = |b: &mut ModuleBuilder, k: i64| -> Result<crate::RegionId, ZirError> {
        let (r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, c) = b.emit_const(r, ConstVal::Int(Int::from(k)), int_f.clone(), syn)?;
        b.set_region_results(r, &[c])?;
        Ok(r)
    };

    let d4_a = make_leaf(&mut b, 1)?;
    let d4_b = make_leaf(&mut b, 2)?;
    let (d3_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g3) = b.emit_gamma(
        d3_a,
        ps[0],
        &[],
        &[d4_a, d4_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d3_a, &g3)?;
    let d3_b = make_leaf(&mut b, 3)?;

    let (d2_a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g2) = b.emit_gamma(
        d2_a,
        ps[0],
        &[],
        &[d3_a, d3_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d2_a, &g2)?;
    let d2_b = make_leaf(&mut b, 4)?;

    let (d1_left, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1_l) = b.emit_gamma(
        d1_left,
        ps[0],
        &[],
        &[d2_a, d2_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1_left, &g1_l)?;

    let s2_a = make_leaf(&mut b, 5)?;
    let s2_b = make_leaf(&mut b, 6)?;
    let (d1_right, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1_r) = b.emit_gamma(
        d1_right,
        ps[0],
        &[],
        &[s2_a, s2_b],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(d1_right, &g1_r)?;

    let (_, g_top) = b.emit_gamma(
        r0,
        ps[0],
        &[],
        &[d1_left, d1_right],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &g_top)?;

    // Attach static (`dynamic_delta: None`) AND dynamic (`None` vs `Some` version edges)
    // `PatchPlan` and `SplicePlan` entries.
    let prune = PatchDomainPrune {
        may_emit_exists: true,
        may_emit_missing: false,
        may_emit_oob: false,
    };
    b.attach_patch_plan(PatchPlan::new(
        PatchOpKind::Patch,
        PatchTargetKind::Map,
        ZirType::Int,
        ZirType::Int,
        None,
        prune,
        vec![],
        None,
        syn,
        &interner,
    ));
    let spec_no_ver = DynamicPatchSpec {
        delta_src: ps[1],
        update_lambda: None,
        base_version_edge: None,
        post_version_edge: None,
        max_dynamic_edits: Some(2),
        may_contain_insert: true,
        may_contain_delete: false,
        may_contain_update: false,
        keys_statically_in_domain: true,
    };
    let spec_with_ver = DynamicPatchSpec {
        base_version_edge: Some(ps[0]),
        post_version_edge: Some(g_top[0]),
        ..spec_no_ver
    };
    b.attach_patch_plan(
        PatchPlan::new(
            PatchOpKind::Patch,
            PatchTargetKind::Map,
            ZirType::Int,
            ZirType::Int,
            None,
            prune,
            vec![],
            None,
            syn,
            &interner,
        )
        .with_dynamic_delta(spec_no_ver, &interner),
    );
    let splice_prune = PatchDomainPrune {
        may_emit_exists: false,
        may_emit_missing: false,
        may_emit_oob: true,
    };
    b.attach_splice_plan(SplicePlan::new(
        PatchTargetKind::RankArray,
        ZirType::Int,
        ZirType::Int,
        Some(2),
        splice_prune,
        vec![],
        None,
        syn,
        &interner,
    ));
    b.attach_splice_plan(
        SplicePlan::new(
            PatchTargetKind::RankArray,
            ZirType::Int,
            ZirType::Int,
            Some(2),
            splice_prune,
            vec![],
            None,
            syn,
            &interner,
        )
        .with_dynamic_delta(spec_with_ver, &interner),
    );

    let module = b.finish();
    validate_module(&module)?;

    let mut patch_vals = Vec::new();
    for_each_dynamic_patch_val(&module, |v| patch_vals.push(v));
    assert_eq!(patch_vals, vec![ps[1], ps[1], ps[0], g_top[0]]);

    let (_, lambda_by_node) = discover_lambdas(&module)?;
    let liveness = analyze_liveness(&module)?;
    let hierarchy = build_region_hierarchy(&module, &lambda_by_node, &liveness)?;

    // `dominates(b, a)` where `b` strictly dominates `a` (`lca(d4_a, d1_left) == Some(d1_left)`).
    assert_eq!(hierarchy.lca(d4_a, d1_left), Some(d1_left));
    assert_eq!(hierarchy.lca(d1_left, d4_a), Some(d1_left));
    // `depth[a] < depth[b]` swap + multi-bit `lift` (`diff = 2`) + binary-lifting climb (`r0`).
    assert_eq!(hierarchy.lca(s2_a, d4_b), Some(r0));
    assert_eq!(hierarchy.lca(d4_b, s2_b), Some(r0));
    assert_eq!(hierarchy.lca(d4_a, d2_b), Some(d1_left));

    // `find_tail_node`: empty-results region and `RegionParam` result region.
    let mut empty_reg = module.regions.get(d4_a).ok_or("d4_a")?.clone();
    empty_reg.results.clear();
    let used = BitSet::with_capacity(module.values.len());
    assert!(find_tail_node(&module, d4_a, &empty_reg, &empty_reg.nodes, &used).is_none());

    // Orphan region containing a saturated indirect `Apply` (`enclosing_callable == None`)
    // hits the `None` caller arm of `classify_calls`, and zero-output `Lambda` hits
    // `ZirError::OutputArityMismatch` in `discover_lambdas`.
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let mut ob = ModuleBuilder::new();
    let (ofid, or0, ops) = ob.begin_function(
        interner.intern("orphan_host"),
        &[ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    ob.set_entry(ofid);
    let (lr, lp) = ob.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    ob.set_region_results(lr, &lp)?;
    let (_, lv) = ob.emit_lambda(or0, lr, 1, 1, &[], fn_f, syn)?;
    ob.set_region_results(or0, &ops)?;

    let (orphan_r, _) = ob.create_region(RegionKind::GammaBranch, &[])?;
    let (_, o_outs) = ob.emit_apply(
        orphan_r,
        ApplyTarget::Indirect,
        &[lv, ops[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    ob.set_region_results(orphan_r, &o_outs)?;
    let orphan_mod = ob.finish();

    let (o_lambdas, o_by_node) = discover_lambdas(&orphan_mod)?;
    let o_live = analyze_liveness(&orphan_mod)?;
    let o_hier = build_region_hierarchy(&orphan_mod, &o_by_node, &o_live)?;
    let mut vf = vec![ValFlow::None; orphan_mod.values.len()];
    vf[lv.index()] = ValFlow::Lambda(0);
    let (skips, tcalls) = classify_calls(&orphan_mod, &o_hier, &o_lambdas, &vf, &[false]);
    assert_eq!(skips, vec![Some(ContifySkipReason::NonTailCall)]);
    assert!(tcalls.is_empty());

    let mut bad_lam_mod = orphan_mod;
    let _ = arena_push(
        &mut bad_lam_mod.nodes,
        Node {
            region: or0,
            kind: NodeKind::Lambda {
                body: lr,
                param_count: 1,
                result_count: 1,
            },
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        },
        "nodes",
    )?;
    assert!(matches!(
        discover_lambdas(&bad_lam_mod),
        Err(ZirError::OutputArityMismatch { .. })
    ));
    Ok(())
}
