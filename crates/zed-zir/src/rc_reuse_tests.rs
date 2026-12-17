//! Unit tests for `ReusePool` input-overlap skipping, stamp wrap-around, `remove_indices`,
//! child-holder classification, algebraic union layout reuse, and param ownership promotion.

use super::*;
use crate::ZirType;
use crate::builder::{ModuleBuilder, ParamSpec};
use crate::facts::EdgeFact;
use crate::ir::{ApplyTarget, ConstVal, NodeId, PrimOp, RegionKind, ValueId};
use crate::rc_plan::OwnershipMode;
use crate::rc_verify::verify_rc_balance;
use zed_intern::{Interner, SymId};
use zed_span::Span;

fn cand(v: u32, layout: ReuseLayout, source: DropSource) -> ReuseCandidate {
    ReuseCandidate {
        from: ValueId(v),
        layout,
        source,
    }
}

#[test]
fn reuse_pool_skips_live_inputs_preserves_lifo_and_handles_stamp_wrap() {
    let mut pool = ReusePool::new(4);
    pool.push(cand(0, ReuseLayout::Tuple(1), DropSource::Entry(0)), true);
    pool.push(cand(1, ReuseLayout::Tuple(1), DropSource::Entry(1)), true);
    pool.push(
        cand(2, ReuseLayout::Array(1), DropSource::Post(NodeId(0), 0)),
        true,
    );

    // Force u32::MAX stamp wrap-around while skipping c1 (live input) on exact Tuple(1) lookup.
    pool.cur_stamp = u32::MAX;
    assert_eq!(
        pool.take(ReuseLayout::Tuple(1), &[ValueId(1)])
            .map(|c| c.from),
        Some(ValueId(0))
    );
    assert_eq!(pool.cur_stamp, 1);

    // c1 remains on top of exact Tuple(1) in LIFO order when no longer an input.
    assert_eq!(
        pool.take(ReuseLayout::Tuple(1), &[]).map(|c| c.from),
        Some(ValueId(1))
    );

    // AtomPayload misses by_exact and falls back to by_class WordSeq(1), skipping lazily-deleted entries.
    assert_eq!(
        pool.take(ReuseLayout::AtomPayload, &[]).map(|c| c.from),
        Some(ValueId(2))
    );
    assert!(pool.take(ReuseLayout::AtomPayload, &[]).is_none());
}

#[test]
fn remove_indices_compacts_unsorted_and_duplicate_positions_in_one_pass() {
    let mut ops = vec![
        RcOp::Drop(ValueId(0)),
        RcOp::Drop(ValueId(1)),
        RcOp::Drop(ValueId(2)),
        RcOp::Drop(ValueId(3)),
    ];
    remove_indices(&mut ops, &mut [2, 0, 2]);
    assert_eq!(ops, vec![RcOp::Drop(ValueId(1)), RcOp::Drop(ValueId(3))]);
}

#[test]
fn cow_mutator_evicts_child_holders_while_preserving_empty_dismantled_shells() {
    use crate::prim_meta::prim_is_cow_mutator;

    for op in [
        PrimOp::ArrayPush,
        PrimOp::ArrayPop,
        PrimOp::ArraySet,
        PrimOp::ArrayConcat,
        PrimOp::MapSet,
        PrimOp::MapRemove,
        PrimOp::SetInsert,
        PrimOp::SetRemove,
        PrimOp::SetUnion,
        PrimOp::SetInter,
        PrimOp::SetDiff,
        PrimOp::BytesConcat,
        PrimOp::SeqConcat,
        PrimOp::CollPatch,
        PrimOp::RecordWith(SymId(1)),
    ] {
        assert!(prim_is_cow_mutator(op), "{op:?} must be a CoW mutator");
    }
    assert!(!prim_is_cow_mutator(PrimOp::ArrayMake));
    assert!(!prim_is_cow_mutator(PrimOp::Add));

    let mut aliases: DenseMap<ValueId, AliasClass> = DenseMap::new();
    aliases.insert(ValueId(2), AliasClass::Unique);
    aliases.insert(ValueId(3), AliasClass::Unique);
    assert_eq!(
        drop_candidate_info(RcOp::Drop(ValueId(1)), &aliases),
        Some((ValueId(1), true))
    );
    assert_eq!(
        drop_candidate_info(
            RcOp::DropResidual {
                agg: ValueId(2),
                remaining_mask: 0,
            },
            &aliases
        ),
        Some((ValueId(2), false))
    );
    assert_eq!(
        drop_candidate_info(
            RcOp::DropResidual {
                agg: ValueId(3),
                remaining_mask: 2,
            },
            &aliases
        ),
        Some((ValueId(3), true))
    );
    assert_eq!(drop_candidate_info(RcOp::Dup(ValueId(4)), &aliases), None);

    let mut pool = ReusePool::new(4);
    pool.push(
        cand(0, ReuseLayout::Tuple(2), DropSource::Post(NodeId(0), 0)),
        false,
    );
    pool.push(
        cand(1, ReuseLayout::Array(2), DropSource::Post(NodeId(1), 0)),
        true,
    );
    pool.evict_child_holders();
    assert_eq!(
        pool.take(ReuseLayout::Tuple(2), &[]).map(|c| c.from),
        Some(ValueId(0))
    );
    assert!(pool.take(ReuseLayout::Array(2), &[]).is_none());
}

#[test]
fn zero_mask_residual_is_childless_only_for_a_statically_unique_shell() {
    let mut aliases: DenseMap<ValueId, AliasClass> = DenseMap::new();
    aliases.insert(ValueId(0), AliasClass::Unique);
    aliases.insert(ValueId(1), AliasClass::Unknown);
    aliases.insert(ValueId(2), AliasClass::Shared);
    aliases.insert(ValueId(3), AliasClass::Borrowed);
    aliases.insert(ValueId(4), AliasClass::Region(RegionId(0)));
    let residual = |agg: u32| RcOp::DropResidual {
        agg: ValueId(agg),
        remaining_mask: 0,
    };
    assert_eq!(
        drop_candidate_info(residual(0), &aliases),
        Some((ValueId(0), false))
    );
    for agg in 1..=5 {
        assert_eq!(
            drop_candidate_info(residual(agg), &aliases),
            Some((ValueId(agg), true)),
            "non-unique (or unrecorded) shell v{agg} must stay child-holding"
        );
    }
}

#[test]
fn union_single_tuple_layout_and_evict_for_infallible_call() {
    let leaf = ZirType::Atom(Some(SymId(1)));
    let tup3 = ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown, ZirType::Unknown]);
    let arr = ZirType::Array(Box::new(ZirType::Int));
    assert_eq!(
        union_single_tuple_layout(&[leaf.clone(), tup3.clone()]),
        Some(ReuseLayout::Tuple(3))
    );
    assert_eq!(
        union_single_tuple_layout(&[leaf.clone(), tup3, arr.clone()]),
        None
    );
    assert_eq!(union_single_tuple_layout(&[leaf, arr]), None);
    assert_eq!(
        union_single_tuple_layout(&[ZirType::Int, ZirType::Bool]),
        None
    );
    let rc_tup = ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown, ZirType::Unknown]);
    assert_eq!(
        union_single_tuple_layout(&[ZirType::Union(vec![ZirType::Bool, rc_tup.clone()])]),
        Some(ReuseLayout::Tuple(3))
    );
    assert_eq!(union_single_tuple_layout(&[rc_tup.clone(), rc_tup]), None);

    let mut pool = ReusePool::new(4);
    pool.evict_for_infallible_call();
    pool.evict_child_holders();
    pool.push_with_shell(
        cand(0, ReuseLayout::Tuple(3), DropSource::Post(NodeId(0), 0)),
        true,
        true,
    );
    pool.push_with_shell(
        cand(1, ReuseLayout::Tuple(2), DropSource::Post(NodeId(1), 0)),
        false,
        false,
    );
    pool.evict_for_infallible_call();
    assert_eq!(
        pool.take(ReuseLayout::Tuple(3), &[]).map(|c| c.from),
        Some(ValueId(0))
    );
    assert!(pool.take(ReuseLayout::Tuple(2), &[]).is_none());

    pool.push_with_shell(
        cand(2, ReuseLayout::Tuple(3), DropSource::Post(NodeId(2), 0)),
        false,
        true,
    );
    pool.push_with_shell(
        cand(3, ReuseLayout::Tuple(3), DropSource::Post(NodeId(3), 0)),
        true,
        false,
    );
    pool.evict_for_infallible_call();
    assert_eq!(
        pool.take(ReuseLayout::Tuple(3), &[]).map(|c| c.from),
        Some(ValueId(2))
    );
}

#[test]
fn algebraic_tree_union_promotes_gamma_param_and_indep_layout_rejects_mismatch()
-> Result<(), crate::ZirError> {
    let mut it = Interner::new();
    let leaf_sym = it.intern("leaf");
    let sp = Span::synthetic();
    let tree_ty = ZirType::Union(vec![
        ZirType::Atom(Some(leaf_sym)),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Unknown, ZirType::Unknown]),
    ]);
    let tree_f = EdgeFact::typed(tree_ty.clone());
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);

    let mut b = ModuleBuilder::new();
    let (rebuild_fid, body, ps) = b.begin_function(
        it.intern("rebuild_tree"),
        &[
            ParamSpec::new(tree_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
        true,
        sp,
    )?;
    let (t, delta, is_node) = (ps[0], ps[1], ps[2]);

    let (br_leaf, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, leaf_v) = b.emit_const(
        br_leaf,
        ConstVal::Atom(leaf_sym),
        EdgeFact::typed(ZirType::Atom(Some(leaf_sym))),
        sp,
    )?;
    b.set_region_results(br_leaf, &[leaf_v])?;

    let (br_node, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v0) = b.emit_prim(br_node, PrimOp::TupleGet(0), &[t], int_f.clone(), sp)?;
    let (_, v1) = b.emit_prim(br_node, PrimOp::TupleGet(1), &[t], tree_f.clone(), sp)?;
    let (_, v2) = b.emit_prim(br_node, PrimOp::TupleGet(2), &[t], tree_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(br_node, PrimOp::Add, &[v0, delta], int_f.clone(), sp)?;
    let tgt = ApplyTarget::Direct(rebuild_fid);
    let (_, l2s) = b.emit_apply(
        br_node,
        tgt,
        &[v1, delta, is_node],
        std::slice::from_ref(&tree_f),
        sp,
    )?;
    let (_, r2s) = b.emit_apply(
        br_node,
        tgt,
        &[v2, delta, is_node],
        std::slice::from_ref(&tree_f),
        sp,
    )?;
    let tup_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, tree_ty.clone(), tree_ty]));
    let (_, rebuilt) = b.emit_prim(
        br_node,
        PrimOp::TupleMake,
        &[sum, l2s[0], r2s[0]],
        tup_f,
        sp,
    )?;
    b.set_region_results(br_node, &[rebuilt])?;

    let (_, gamma_outs) = b.emit_gamma(
        body,
        is_node,
        &[],
        &[br_leaf, br_node],
        std::slice::from_ref(&tree_f),
        sp,
    )?;
    b.set_region_results(body, &[gamma_outs[0]])?;

    let (caller_fid, cbody, cps) = b.begin_function(
        it.intern("call_rebuild"),
        &[
            ParamSpec::new(tree_f.clone()),
            ParamSpec::new(int_f),
            ParamSpec::new(bool_f),
        ],
        true,
        sp,
    )?;
    let (_, call_res) = b.emit_apply(cbody, tgt, &[cps[0], cps[1], cps[2]], &[tree_f], sp)?;
    b.set_region_results(cbody, &[call_res[0]])?;
    b.set_entry(caller_fid);

    let module = b.finish();
    let plan = crate::plan_module_rc(&module).expect("plan_module_rc");
    assert_eq!(plan.func_params(rebuild_fid)[0], OwnershipMode::Owned);
    assert!(plan.rc_stats().reuses >= 1 && plan.rc_stats().dismantle_takes >= 3);
    verify_rc_balance(&module, &plan).expect("verify_rc_balance");

    let mut bad_mod = module.clone();
    if let Some(f) = bad_mod.edge_fact_mut(rebuilt) {
        *f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    }
    assert!(verify_rc_balance(&bad_mod, &plan).is_err());
    Ok(())
}

#[test]
fn cover_remaining_reuse_pool_and_indep_layout_guards() -> Result<(), crate::ZirError> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let tup2 = ZirType::Tuple(vec![ZirType::Int, arr_ty.clone()]);
    let tup3 = ZirType::Tuple(vec![ZirType::Int, ZirType::Int, ZirType::Int]);
    let multi_union_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Union(vec![tup2.clone()]),
        tup3,
    ]));
    let arr_union_f = EdgeFact::typed(ZirType::Union(vec![ZirType::Int, arr_ty]));
    let tup2_f = EdgeFact::typed(tup2);
    let pair_int_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]));
    let range_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let tag_sym = it.intern("tag");

    let mut b = ModuleBuilder::new();
    let (fid_u, body_u, ps_u) = b.begin_function(
        it.intern("id_multi_union"),
        &[ParamSpec::new(multi_union_f), ParamSpec::new(arr_union_f)],
        true,
        sp,
    )?;
    b.set_region_results(body_u, &[ps_u[0]])?;
    b.set_entry(fid_u);

    // Tuple param with RC child used in Gamma AND live after Gamma (hits live-after guard).
    let (fid_g, body_g, ps_g) = b.begin_function(
        it.intern("gamma_live_after"),
        &[ParamSpec::new(tup2_f), ParamSpec::new(bool_f.clone())],
        true,
        sp,
    )?;
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g0_v) = b.emit_prim(g0, PrimOp::TupleGet(0), &[ps_g[0]], int_f.clone(), sp)?;
    b.set_region_results(g0, &[g0_v])?;
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1_v) = b.emit_prim(g1, PrimOp::TupleGet(0), &[ps_g[0]], int_f.clone(), sp)?;
    b.set_region_results(g1, &[g1_v])?;
    let (_, g_out) = b.emit_gamma(
        body_g,
        ps_g[1],
        &[],
        &[g0, g1],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (_, after) = b.emit_prim(body_g, PrimOp::TupleGet(0), &[ps_g[0]], int_f.clone(), sp)?;
    let (_, tot) = b.emit_prim(body_g, PrimOp::Add, &[g_out[0], after], int_f.clone(), sp)?;
    b.set_region_results(body_g, &[tot])?;

    // RangeMake vs AtomWrap / ConstVal::Atom in Gamma (hits indep_value_may_be_atom branches).
    let (_, body_r, ps_r) = b.begin_function(
        it.intern("range_or_atom"),
        &[
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        true,
        sp,
    )?;
    let (r0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rng) = b.emit_prim(
        r0,
        PrimOp::RangeMake { inclusive: false },
        &[ps_r[0], ps_r[1]],
        range_f,
        sp,
    )?;
    b.set_region_results(r0, &[rng])?;
    let (r1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, aw) = b.emit_prim(
        r1,
        PrimOp::AtomWrap(tag_sym),
        &[ps_r[0]],
        EdgeFact::unknown(),
        sp,
    )?;
    let (_, rng_aw) = b.emit_prim(
        r1,
        PrimOp::RangeMake { inclusive: false },
        &[aw, ps_r[1]],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r1, &[rng_aw])?;
    let (r2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, ac) = b.emit_const(r2, ConstVal::Atom(tag_sym), EdgeFact::unknown(), sp)?;
    let (_, rng_ac) = b.emit_prim(
        r2,
        PrimOp::RangeMake { inclusive: false },
        &[ac, ps_r[1]],
        EdgeFact::unknown(),
        sp,
    )?;
    b.set_region_results(r2, &[rng_ac])?;
    let (_, rg_out) = b.emit_gamma(
        body_r,
        ps_r[2],
        &[],
        &[r0, r1, r2],
        &[EdgeFact::unknown()],
        sp,
    )?;
    b.set_region_results(body_r, &[rg_out[0]])?;

    // Function with direct-body TryReuse so verify_reuse_layouts_independent runs on the module.
    let (fid_re, body_re, ps_re) = b.begin_function(
        it.intern("reuse_pair_for_indep"),
        &[
            ParamSpec::new(pair_int_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, pa) = b.emit_prim(body_re, PrimOp::TupleGet(0), &[ps_re[0]], int_f.clone(), sp)?;
    let (_, pb) = b.emit_prim(body_re, PrimOp::TupleGet(1), &[ps_re[0]], int_f.clone(), sp)?;
    let (_, ps_add) = b.emit_prim(body_re, PrimOp::Add, &[pa, ps_re[1]], int_f, sp)?;
    let (_, pmk) = b.emit_prim(body_re, PrimOp::TupleMake, &[ps_add, pb], pair_int_f, sp)?;
    b.set_region_results(body_re, &[pmk])?;

    let module = b.finish();
    let plan = crate::plan_module_rc(&module).expect("plan_module_rc");
    assert!(plan.rc_stats().reuses >= 1);
    assert_eq!(plan.func_params(fid_re)[0], OwnershipMode::Owned);
    assert_eq!(plan.func_params(fid_g)[0], OwnershipMode::Borrowed);
    verify_rc_balance(&module, &plan).expect("verify_rc_balance");
    Ok(())
}
