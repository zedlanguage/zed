//! Non-vacuous `#1077` unit tests for [`super::dead::collect_used_outside_region`]
//! and [`super::dead::collect_dead_peers`] cross-region escape detection (`R6-15`).

use zed_ds::DenseMap;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;

use super::dead::{DeadCtx, DeadScratch, collect_dead_peers, collect_used_outside_region};
use crate::builder::{ModuleBuilder, ParamSpec};
use crate::error::ZirError;
use crate::facts::{EdgeFact, ZirType};
use crate::hash_region::{LiveTag, RegionHasher};
use crate::ir::{ApplyTarget, ConstVal, FuncId, PrimOp, RegionKind};
use crate::keypath::{KeyPath, KeyStep, LineageTransform, OriginDescriptor, ValueKeyPath};
use crate::validate::validate_module;

#[test]
fn collect_used_outside_region_marks_exact_cross_region_escapes() -> Result<(), ZirError> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = std::slice::from_ref(&int_f);

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("escape_matrix"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (x0, cond0) = (ps[0], ps[1]);

    // Same-region only values (must stay `false`).
    let (_, v_local_only) = b.emit_const(r0, ConstVal::Int(Int::from(10)), int_f.clone(), sp)?;
    let (_, v_same_kp_dep) = b.emit_const(r0, ConstVal::Int(Int::from(11)), int_f.clone(), sp)?;
    let (_, v_same_kp_owner) =
        b.emit_prim(r0, PrimOp::Add, &[x0, v_local_only], int_f.clone(), sp)?;
    b.attach_keypath(ValueKeyPath::derived(
        v_same_kp_owner,
        v_same_kp_dep,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(0)]),
        OriginDescriptor::synthetic(),
    ))?;

    // Cross-region values (all four escape channels must be marked `true`).
    let (_, v_child_in) = b.emit_const(r0, ConstVal::Int(Int::from(20)), int_f.clone(), sp)?;
    let (_, v_child_res) = b.emit_const(r0, ConstVal::Int(Int::from(21)), int_f.clone(), sp)?;
    let (_, v_child_kp_src) = b.emit_const(r0, ConstVal::Int(Int::from(22)), int_f.clone(), sp)?;
    let (_, v_child_kp_dyn) = b.emit_const(r0, ConstVal::Int(Int::from(23)), int_f.clone(), sp)?;

    let (br0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, br0_sum) = b.emit_prim(br0, PrimOp::Add, &[bp0[0], v_child_in], int_f.clone(), sp)?;
    b.attach_keypath(ValueKeyPath::derived(
        br0_sum,
        v_child_kp_src,
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(1)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(br0, &[br0_sum])?;

    let (br1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    b.attach_keypath(ValueKeyPath::root(
        bp1[0],
        KeyPath::from_steps(vec![KeyStep::DynamicKey(v_child_kp_dyn)]),
        OriginDescriptor::synthetic(),
    ))?;
    b.set_region_results(br1, &[v_child_res])?;

    let (_, gout) = b.emit_gamma(r0, cond0, &[x0], &[br0, br1], one_int, sp)?;
    let (_, ret) = b.emit_prim(r0, PrimOp::Add, &[v_same_kp_owner, gout[0]], int_f, sp)?;
    b.set_region_results(r0, &[ret])?;

    let module = b.finish();
    validate_module(&module)?;

    let escaped = collect_used_outside_region(&module);
    assert!(!escaped[v_local_only.0 as usize]);
    assert!(!escaped[v_same_kp_dep.0 as usize]);
    assert!(!escaped[v_same_kp_owner.0 as usize]);
    assert!(escaped[v_child_in.0 as usize]);
    assert!(escaped[v_child_res.0 as usize]);
    assert!(escaped[v_child_kp_src.0 as usize]);
    assert!(escaped[v_child_kp_dyn.0 as usize]);
    Ok(())
}

#[test]
fn dead_peer_outside_region_escape_sets_complex_without_child_walk() -> Result<(), ZirError> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let one_int = std::slice::from_ref(&int_f);

    for (escape_in_other_region, via_pure_cone) in
        [(false, false), (true, false), (false, true), (true, true)]
    {
        let mut interner = Interner::new();
        let mut b = ModuleBuilder::new();
        let (f0, r0, p0) = b.begin_function(
            interner.intern("f0"),
            &[ParamSpec::new(int_f.clone())],
            true,
            sp,
        )?;
        let (f1, r1, p1) = b.begin_function(
            interner.intern("f1"),
            &[ParamSpec::new(int_f.clone())],
            false,
            sp,
        )?;
        b.set_entry(f0);

        let (_, ca) = b.emit_apply(r0, ApplyTarget::Direct(f1), &[p0[0]], one_int, sp)?;
        let target_val = if via_pure_cone {
            let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
            b.emit_prim(r0, PrimOp::Add, &[ca[0], c1], int_f.clone(), sp)?
                .1
        } else {
            ca[0]
        };
        b.set_region_results(r0, &[p0[0]])?;

        if escape_in_other_region {
            // Unwalked sibling region `r1` references `target_val`, so `mark_consumer`
            // never runs during `walk_tree(r0)` — `complex` relies strictly on `used_outside`.
            let _ = b.emit_prim(r1, PrimOp::Add, &[p1[0], target_val], int_f.clone(), sp)?;
        }
        b.set_region_results(r1, &[p1[0]])?;

        let module = b.finish();
        let mut comp_index: DenseMap<FuncId, usize> = DenseMap::with_capacity(2);
        comp_index.insert(f0, 0);
        comp_index.insert(f1, 1);
        let mut base_ranks: DenseMap<FuncId, u32> = DenseMap::with_capacity(2);
        base_ranks.insert(f0, 0);
        base_ranks.insert(f1, 0);
        let digests: DenseMap<FuncId, Digest> = DenseMap::new();
        let visited_nodes = vec![0u64; module.nodes.len()];
        let live_slot = vec![0u32; module.nodes.len()];
        let mut hasher = RegionHasher::new(&module, &interner);
        let tag = LiveTag {
            visited: &visited_nodes,
            stamp: 1,
            slots: &live_slot,
        };
        let _ = hasher.hash_region_tree_peer_neutral(r0, &digests, &base_ranks, f0, tag)?;
        let dctx = DeadCtx {
            module: &module,
            interner: &interner,
            hasher: &hasher,
            comp_index: &comp_index,
            visited_nodes: &visited_nodes,
            live_slot: &live_slot,
            self_idx: 0,
            stamp: 1,
        };
        let mut scratch = DeadScratch::default();
        let (edges, has_complex_dead) = collect_dead_peers(&dctx, r0, &mut scratch)?;
        assert_eq!(edges.len(), 1);
        assert_eq!(
            has_complex_dead, escape_in_other_region,
            "via_pure_cone={via_pure_cone} escape={escape_in_other_region}"
        );
    }
    Ok(())
}
