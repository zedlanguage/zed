#![forbid(unsafe_code)]
//! Non-vacuous functional and fault-injection regression tests for `BF-4-ZIR-TY`:
//! - `S4-13`: Independent outer-reference liveness walk and `EdgeFact`-verified
//!   reuse-layout recomputation in `rc_verify`.
//! - `S4-22`: `O(V + E)` indexed `FactAddr` batch lookup (`ValueFactIndex` /
//!   `value_fact_addrs`) and `FastHashSet`-deduplicated `contify::join_zir_types`.
//! - `C4-23`: Canonical big-`Int` remap certificate hashing sensitivity and
//!   interner-order invariance across all big-`Int` witness variants.

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{Int, Rat};
use zed_span::Span;
use zed_zir::contify::{analyze_contification, join_zir_types};
use zed_zir::keypath_lineage::{ValueFactIndex, build_zir_lineage, value_fact_addrs};
use zed_zir::rc_verify::verify_rc_balance_with_assumptions;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, KeyPath, KeyStep, LineageTransform,
    ModuleBuilder, OriginDescriptor, ParamSpec, PrimOp, RcOp, RcPlanError, RegionId, RegionKind,
    ReuseLayout, ValueId, ValueKeyPath, ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry,
    ZirEdgeInvertibility, ZirError, ZirInjectivityCert, ZirModule, ZirType, ZirWitnessDetail,
    alpha_hash_cert, analyze_liveness, infer_value_layouts, plan_module_rc, value_fact_addr,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

fn build_nested_capture_module() -> Result<(ZirModule, RegionId, RegionId, ValueId), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let f_main = interner.intern("nested_cap");
    let a_err = interner.intern("err");
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let atom_any = EdgeFact::typed(ZirType::Atom(None));

    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(
        f_main,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        true,
        syn,
    )?;

    // ElseHandle -> ElseBody -> Gamma -> GammaBranch directly capturing outer `p0[1]`.
    let (r_eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (r_g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, eq0) = b.emit_prim(r_g0, PrimOp::Eq, &[p0[1], p0[1]], bool_f.clone(), syn)?;
    b.set_region_results(r_g0, &[eq0])?;
    let (r_g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_false) = b.emit_const(r_g1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b.set_region_results(r_g1, &[c_false])?;
    let (_, g_out) = b.emit_gamma(
        r_eb,
        p0[0],
        &[],
        &[r_g0, r_g1],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(r_eb, &[g_out[0]])?;

    let (r_eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_any)])?;
    let (_, fb) = b.emit_const(r_eh, ConstVal::Bool(true), bool_f.clone(), syn)?;
    b.set_region_results(r_eh, &[fb])?;

    let (_, eh_out) = b.emit_else_handle(
        r0,
        r_eb,
        &[ElseArm {
            atom: a_err,
            handler: r_eh,
        }],
        None,
        &[],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b.set_region_results(r0, &[eh_out[0]])?;
    Ok((b.finish(), r0, r_g0, p0[1]))
}

#[test]
fn s4_13_independent_liveness_rejects_corrupted_assumptions_and_nested_lambda_refs() -> TestRes {
    let (m, r0, r_inner, captured_val) = build_nested_capture_module()?;
    let plan = plan_module_rc(&m)?;
    verify_rc_balance(&m, &plan)?;
    let live = analyze_liveness(&m)?;
    let layouts = infer_value_layouts(&m, &live);
    verify_rc_balance_with_assumptions(&m, &plan, &live, &layouts)?;

    // 1. Corrupted liveness: truncated region_postorder.
    let mut bad_post = live.clone();
    bad_post.region_postorder.pop();
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &bad_post, &layouts),
        Err(RcPlanError::MissingRegionPlan { .. })
    ));

    // 2. Corrupted liveness: missing region entry (same postorder len).
    let mut bad_reg = live.clone();
    let _ = bad_reg.regions.remove(r_inner);
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &bad_reg, &layouts),
        Err(RcPlanError::MissingRegionPlan { region }) if region == r_inner
    ));

    // 3. Corrupted liveness: dropped outer_live_in entry in nested child region.
    let mut bad_drop_outer = live.clone();
    if let Some(rl) = bad_drop_outer.regions.get_mut(r_inner) {
        rl.outer_live_in.clear();
    }
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &bad_drop_outer, &layouts),
        Err(RcPlanError::UseAfterDrop { region, value, .. })
            if region == r_inner && value == captured_val
    ));

    // 4. Corrupted liveness: spurious extra outer_live_in entry appended.
    let mut bad_extra_outer = live.clone();
    let spurious = ValueId(u32::try_from(m.values.len().saturating_sub(1))?);
    if let Some(rl) = bad_extra_outer.regions.get_mut(r_inner) {
        rl.outer_live_in.push(spurious);
    }
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &bad_extra_outer, &layouts),
        Err(RcPlanError::UseAfterDrop { region, value, .. })
            if region == r_inner && value == spurious
    ));

    // 5. Corrupted liveness: replaced outer_live_in entry (same len, mismatched ID).
    let mut bad_replace = live;
    if let Some(rl) = bad_replace.regions.get_mut(r_inner) {
        rl.outer_live_in = vec![spurious];
    }
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &bad_replace, &layouts),
        Err(RcPlanError::UseAfterDrop { region, .. }) if region == r_inner
    ));

    // 6. Dropping a deeply-captured outer owned value before the enclosing node is rejected.
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b_lam = ModuleBuilder::new();
    let (_, rm, pm) = b_lam.begin_function(
        interner.intern("uncap_nested_lam"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
        true,
        syn,
    )?;
    let (r_lb, _) = b_lam.create_region(RegionKind::Lambda, &[])?;
    let (r_lg0, _) = b_lam.create_region(RegionKind::GammaBranch, &[])?;
    let (_, eq_u) = b_lam.emit_prim(r_lg0, PrimOp::Eq, &[pm[1], pm[1]], bool_f.clone(), syn)?;
    b_lam.set_region_results(r_lg0, &[eq_u])?;
    let (r_lg1, _) = b_lam.create_region(RegionKind::GammaBranch, &[])?;
    let (_, f_u) = b_lam.emit_const(r_lg1, ConstVal::Bool(false), bool_f.clone(), syn)?;
    b_lam.set_region_results(r_lg1, &[f_u])?;
    let (_, lg_o) = b_lam.emit_gamma(
        r_lb,
        pm[0],
        &[],
        &[r_lg0, r_lg1],
        std::slice::from_ref(&bool_f),
        syn,
    )?;
    b_lam.set_region_results(r_lb, &[lg_o[0]])?;
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: Vec::new(),
        results: vec![ZirType::Bool],
    });
    let (n_lam, lam_v) = b_lam.emit_lambda(rm, r_lb, 0, 1, &[], fn_f, syn)?;
    b_lam.set_region_results(rm, &[lam_v])?;
    let m_lam = b_lam.finish();
    assert!(matches!(
        verify_rc_balance(&m_lam, &plan),
        Err(RcPlanError::UncapturedLambdaOuterRef { region, node, .. })
            if region == r_lb && node == n_lam
    ));

    // Sanity: region 0 was verified.
    assert!(plan.region(r0).is_some());
    Ok(())
}

fn build_reuse_pair_module()
-> Result<(ZirModule, ValueId, ValueId, zed_zir::NodeId), Box<dyn Error>> {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let tup2_f = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Str, ZirType::Str]));
    let mut b = ModuleBuilder::new();
    let (_, r0, p0) = b.begin_function(
        interner.intern("reuse_pair"),
        &[ParamSpec::new(str_f.clone())],
        true,
        syn,
    )?;
    let (_, s_a) = b.emit_const(r0, ConstVal::Str("a".to_owned()), str_f.clone(), syn)?;
    let (_, s_b) = b.emit_const(r0, ConstVal::Str("b".to_owned()), str_f.clone(), syn)?;
    let (_, t_src) = b.emit_prim(r0, PrimOp::TupleMake, &[s_a, s_b], tup2_f.clone(), syn)?;
    let (_, s_c) = b.emit_const(r0, ConstVal::Str("c".to_owned()), str_f.clone(), syn)?;
    let (n_dst, t_dst) = b.emit_prim(r0, PrimOp::TupleMake, &[s_c, p0[0]], tup2_f, syn)?;
    b.set_region_results(r0, &[t_dst])?;
    Ok((b.finish(), t_src, t_dst, n_dst))
}

#[test]
fn s4_13_independent_layouts_reject_edge_fact_conflicts_and_corrupted_assumptions() -> TestRes {
    let (m, t_src, t_dst, n_dst) = build_reuse_pair_module()?;
    let plan = plan_module_rc(&m)?;
    let has_reuse = plan.node(n_dst).is_some_and(|n| {
        n.pre.contains(&RcOp::TryReuse {
            from: t_src,
            target_node: n_dst,
        })
    });
    assert!(has_reuse, "planner must emit TryReuse from t_src to n_dst");
    verify_rc_balance(&m, &plan)?;

    // 1. Source EdgeFact conflicts with TupleMake(2): arity-3 Tuple vs 2-input TupleMake.
    //    `rc_reuse::infer_value_layouts` blindly trusts `alloc_layout`, whereas independent
    //    verification rejects the contradictory EdgeFact!
    let mut m_bad_src_arity = m.clone();
    if let Some(f) = m_bad_src_arity.edge_fact_mut(t_src) {
        f.ty = ZirType::Tuple(vec![ZirType::Str, ZirType::Str, ZirType::Str]);
    }
    assert!(matches!(
        verify_rc_balance(&m_bad_src_arity, &plan),
        Err(RcPlanError::InvalidReuse { node, from, .. }) if node == n_dst && from == t_src
    ));

    // 2. Source EdgeFact conflicts with TupleMake(2): non-tuple heap carrier `ZirType::Str`.
    let mut m_bad_src_str = m.clone();
    if let Some(f) = m_bad_src_str.edge_fact_mut(t_src) {
        f.ty = ZirType::Str;
    }
    assert!(matches!(
        verify_rc_balance(&m_bad_src_str, &plan),
        Err(RcPlanError::InvalidReuse { node, from, .. }) if node == n_dst && from == t_src
    ));

    // 3. Target output EdgeFact conflicts with TupleMake(2): arity-3 Tuple.
    let mut m_bad_dst = m.clone();
    if let Some(f) = m_bad_dst.edge_fact_mut(t_dst) {
        f.ty = ZirType::Tuple(vec![ZirType::Str, ZirType::Str, ZirType::Str]);
    }
    assert!(matches!(
        verify_rc_balance(&m_bad_dst, &plan),
        Err(RcPlanError::InvalidReuse { node, from, .. }) if node == n_dst && from == t_src
    ));

    // 4. Corrupted planner `assumed_layouts` table passed to `verify_rc_balance_with_assumptions`.
    let live = analyze_liveness(&m)?;
    let base_layouts = infer_value_layouts(&m, &live);
    let mut bad_layouts_wrong = base_layouts.clone();
    bad_layouts_wrong.insert(t_src, Some(ReuseLayout::Tuple(3)));
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &live, &bad_layouts_wrong),
        Err(RcPlanError::InvalidReuse { node, from, .. }) if node == n_dst && from == t_src
    ));

    let mut bad_layouts_none = base_layouts;
    bad_layouts_none.insert(t_src, None);
    assert!(matches!(
        verify_rc_balance_with_assumptions(&m, &plan, &live, &bad_layouts_none),
        Err(RcPlanError::InvalidReuse { node, from, .. }) if node == n_dst && from == t_src
    ));

    // 5. Positive coverage across Array, AtomWrap, Range, Lambda, Gamma, Theta, Union, Unknown, scalar.
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let str_f = EdgeFact::typed(ZirType::Str);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let i_small = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(10)),
    ));
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let rng_f = EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int)));
    let atom_f = EdgeFact::typed(ZirType::Atom(None));
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Bool],
        results: vec![ZirType::Bool],
    });
    let union_tup_f = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Tuple(vec![ZirType::Str]),
        ZirType::Str,
    ]));
    let unk_f = EdgeFact::unknown();
    let tag_e = interner.intern("e");

    let mut b = ModuleBuilder::new();
    let (_, r_all, p_all) = b.begin_function(
        interner.intern("all_layouts"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
            ParamSpec::new(rng_f.clone()),
        ],
        true,
        syn,
    )?;
    let (_, a1) = b.emit_prim(r_all, PrimOp::ArrayMake, &[p_all[1]], arr_f.clone(), syn)?;
    let (_, a2) = b.emit_prim(r_all, PrimOp::ArrayMake, &[p_all[1]], arr_f, syn)?;
    let (_, aw) = b.emit_prim(r_all, PrimOp::AtomWrap(tag_e), &[p_all[1]], atom_f, syn)?;
    let (_, k0) = b.emit_const(r_all, ConstVal::Int(Int::from(0)), i_small.clone(), syn)?;
    let (_, k5) = b.emit_const(r_all, ConstVal::Int(Int::from(5)), i_small, syn)?;
    let (_, rg) = b.emit_prim(
        r_all,
        PrimOp::RangeMake { inclusive: true },
        &[k0, k5],
        rng_f.clone(),
        syn,
    )?;
    let (r_l, p_l) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(str_f.clone()),
        ],
    )?;
    b.set_region_results(r_l, &[p_l[0]])?;
    let (_, lam_v) = b.emit_lambda(r_all, r_l, 1, 1, &[p_all[1]], fn_f, syn)?;
    let (_, tu) = b.emit_prim(r_all, PrimOp::TupleMake, &[p_all[1]], union_tup_f, syn)?;
    let (_, tu_unk) = b.emit_prim(r_all, PrimOp::TupleMake, &[p_all[1]], unk_f.clone(), syn)?;

    // Gamma forwarding unknown-typed param that inherits Range layout, plus an unknown-typed
    // TupleMake value into a scalar branch param exercising `!fact.needs_rc()` rejection in
    // `edge_fact_allows_layout` without violating `HeapRc <-> UnboxedScalar` boundary reprs.
    let (r_ga, p_ga) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
    )?;
    b.set_region_results(r_ga, &[p_ga[0]])?;
    let (r_gb, p_gb) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(unk_f.clone()),
            ParamSpec::new(bool_f.clone()),
        ],
    )?;
    b.set_region_results(r_gb, &[p_gb[0]])?;
    let (_, go) = b.emit_gamma(
        r_all,
        p_all[0],
        &[rg, tu_unk],
        &[r_ga, r_gb],
        std::slice::from_ref(&unk_f),
        syn,
    )?;

    // Theta loop-carried unknown-typed param inheriting Range layout.
    let (r_th, p_th) = b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(unk_f.clone())])?;
    let (_, done) = b.emit_const(r_th, ConstVal::Bool(false), bool_f, syn)?;
    b.set_region_results(r_th, &[done, p_th[0]])?;
    let (_, tho) = b.emit_theta(r_all, r_th, &[p_all[2]], std::slice::from_ref(&unk_f), syn)?;

    b.set_region_results(r_all, &[a1, a2, aw, lam_v, tu, tu_unk, go[0], tho[0]])?;
    let m_all = b.finish();
    let p_all_rc = plan_module_rc(&m_all)?;
    verify_rc_balance(&m_all, &p_all_rc)?;
    Ok(())
}

#[test]
fn s4_22_value_fact_index_matches_single_lookup_and_is_alpha_invariant() -> TestRes {
    let build_pair = |pad: &[&str]| -> Result<(ZirModule, Interner, Vec<ValueId>), Box<dyn Error>> {
        let mut interner = Interner::new();
        for &s in pad {
            let _ = interner.intern(s);
        }
        let f_name = interner.intern("lineage_fn");
        let k_field = interner.intern("score");
        let syn = Span::synthetic();
        let int_f = EdgeFact::typed(ZirType::Int);
        let mut b = ModuleBuilder::new();
        let (_, rid, ps) = b.begin_function(f_name, &[ParamSpec::new(int_f.clone())], true, syn)?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), syn)?;
        let (_, v1) = b.emit_prim(rid, PrimOp::Add, &[ps[0], c1], int_f.clone(), syn)?;
        let (_, v2) = b.emit_prim(rid, PrimOp::Mul, &[v1, c1], int_f, syn)?;
        b.set_region_results(rid, &[v2])?;
        let mut m = b.finish();
        let kp_v1 = ValueKeyPath::derived(
            v1,
            ps[0],
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Field(k_field)]),
            OriginDescriptor::with_span(syn),
        );
        let kp_v2 = ValueKeyPath::derived(
            v2,
            v1,
            LineageTransform::Preserve,
            KeyPath::from_steps(vec![KeyStep::Rank(7)]),
            OriginDescriptor::with_span(syn),
        );
        m.keypaths.push(kp_v1);
        m.keypaths.push(kp_v2);
        Ok((m, interner, vec![ps[0], c1, v1, v2]))
    };

    let (m1, mut i1, vals1) = build_pair(&[])?;
    let (m2, i2, vals2) = build_pair(&["pad_a", "pad_b", "pad_c"])?;

    let idx1 = ValueFactIndex::build(&m1, &i1)?;
    let idx2 = ValueFactIndex::build(&m2, &i2)?;
    assert_eq!(idx1.value_count(), m1.values.len());
    let batch1 = value_fact_addrs(&m1, &vals1, &i1)?;
    let batch2 = value_fact_addrs(&m2, &vals2, &i2)?;

    for ((&v1, &v2), (fa1, fa2)) in vals1
        .iter()
        .zip(vals2.iter())
        .zip(batch1.iter().zip(batch2.iter()))
    {
        let single1 = value_fact_addr(&m1, v1, &i1)?;
        assert_eq!(fa1, &single1);
        assert_eq!(idx1.fact_addr(v1)?, single1);
        assert_eq!(idx1.static_node_addr(v1)?, single1.static_node_addr);
        assert_eq!(fa1.static_node_addr, fa2.static_node_addr);
        assert_eq!(idx2.static_node_addr(v2)?, fa2.static_node_addr);
    }

    // Keypaths resolve accurately per value, and unannotated values default to KeyPath::root().
    let expected_step = KeyStep::Field(i1.intern("score"));
    assert_eq!(
        batch1[2].dynamic_keypath,
        KeyPath::from_steps(vec![expected_step])
    );
    assert_eq!(
        batch1[3].dynamic_keypath,
        KeyPath::from_steps(vec![KeyStep::Rank(7)])
    );
    assert_eq!(batch1[0].dynamic_keypath, KeyPath::root());

    // Duplicate keypath annotation is rejected during validation inside ValueFactIndex::build.
    let mut m_dup = m1.clone();
    m_dup.keypaths.push(ValueKeyPath::derived(
        vals1[2],
        vals1[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::Rank(99)]),
        OriginDescriptor::with_span(Span::synthetic()),
    ));
    assert!(matches!(
        ValueFactIndex::build(&m_dup, &i1),
        Err(ZirError::InvalidKeyPath { .. })
    ));

    // Out-of-bounds ValueId returns ValueOutOfBounds.
    assert!(matches!(
        idx1.fact_addr(ValueId(999)),
        Err(ZirError::ValueOutOfBounds { .. })
    ));

    // Exercise ZirOrigin & ZirLineageEntry accessors alongside ValueFactIndex.
    let lmap = build_zir_lineage(&m1, &i1)?;
    if let Some(entry) = lmap.get(vals1[2]) {
        assert_eq!(entry.span(), Span::synthetic());
        let orig = entry.origin();
        assert_eq!(orig.fact_addr(), &batch1[2]);
        assert_eq!(orig.keypath(), &batch1[2].dynamic_keypath);
        assert_eq!(orig.span(), Span::synthetic());
        assert_eq!(orig.label(), None);
    }

    // Empty-keypaths module exercises zero-alloc keypaths DenseMap branch.
    let mut m_empty = m1;
    m_empty.keypaths.clear();
    let idx_empty = ValueFactIndex::build(&m_empty, &i1)?;
    assert_eq!(
        idx_empty.fact_addr(vals1[2])?.dynamic_keypath,
        KeyPath::root()
    );
    Ok(())
}

#[test]
fn s4_22_contify_join_zir_types_dedups_all_variants_and_preserves_order() -> TestRes {
    let mut interner = Interner::new();
    let s_a = interner.intern("a");
    let s_b = interner.intern("b");
    let s_port = interner.intern("io");
    let s_fx = interner.intern("x");

    let all_members = vec![
        ZirType::Unit,
        ZirType::Bool,
        ZirType::Int,
        ZirType::Rat,
        ZirType::F64,
        ZirType::F32,
        ZirType::Str,
        ZirType::Bytes,
        ZirType::Atom(None),
        ZirType::Atom(Some(s_a)),
        ZirType::State(s_port),
        ZirType::Tuple(vec![ZirType::Int, ZirType::Bool]),
        ZirType::Record(vec![(s_fx, ZirType::Int)]),
        ZirType::Array(Box::new(ZirType::Unknown)),
        ZirType::Array(Box::new(ZirType::Union(vec![ZirType::Int, ZirType::Bool]))),
        ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Str)),
        ZirType::Set(Box::new(ZirType::Int)),
        ZirType::Range(Box::new(ZirType::Int)),
        ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        },
    ];
    let lhs = ZirType::Union(all_members.clone());
    let mut rhs_items = all_members.clone();
    rhs_items.push(ZirType::Atom(Some(s_b)));
    let rhs = ZirType::Union(vec![ZirType::Union(rhs_items)]);

    let joined = join_zir_types(&lhs, &rhs);
    let mut expected = all_members;
    expected.push(ZirType::Atom(Some(s_b)));
    assert_eq!(joined, ZirType::Union(expected));

    assert_eq!(join_zir_types(&ZirType::Int, &ZirType::Int), ZirType::Int);
    assert_eq!(
        join_zir_types(&ZirType::Unknown, &ZirType::Int),
        ZirType::Unknown
    );
    assert_eq!(
        join_zir_types(&ZirType::Int, &ZirType::Unknown),
        ZirType::Unknown
    );

    // Exercise ContifyPlan summary accessors directly.
    let mut b_c = ModuleBuilder::new();
    let f_c = interner.intern("plain_c");
    let (_, rc, pc) = b_c.begin_function(
        f_c,
        &[ParamSpec::new(EdgeFact::typed(ZirType::Int))],
        true,
        Span::synthetic(),
    )?;
    b_c.set_region_results(rc, &[pc[0]])?;
    let plan_c = analyze_contification(&b_c.finish())?;
    assert_eq!(plan_c.lambda_count(), 0);
    assert_eq!(plan_c.contifiable_count(), 0);
    assert_eq!(plan_c.scc_count(), 0);
    assert_eq!(plan_c.stats().lambdas_inspected, 0);
    Ok(())
}

#[test]
fn c4_23_remap_hash_big_int_sensitivity_and_alpha_invariance() -> TestRes {
    let i1 = Interner::new();
    let mut i2 = Interner::new();
    let _ = i2.intern("pad_1");
    let _ = i2.intern("pad_2");

    let bit16k = Int::from(2).pow_checked(&Int::from(16_384), 32_768)?;
    let bit8k = Int::from(2).pow_checked(&Int::from(8_192), 32_768)?;
    let flip_lsb = bit16k.add(&Int::from(1));
    let flip_mid = bit16k.add(&bit8k);
    let flip_msb = bit16k.add(&bit16k);
    let neg_big = Int::zero().sub(&bit16k);

    let cert_for = |detail: ZirWitnessDetail| ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::from_bytes([0u8; 32]),
        detail,
        sub_witnesses: Vec::new(),
    };

    let c_base = cert_for(ZirWitnessDetail::MonotoneIntAffine {
        slope: bit16k.clone(),
        offset: Int::from(3),
    });
    let d_base_1 = alpha_hash_cert(&c_base, &i1);
    let d_base_2 = alpha_hash_cert(&c_base, &i2);
    assert_eq!(d_base_1, d_base_2);

    for variant in [flip_lsb, flip_mid, flip_msb, neg_big.clone()] {
        let d = alpha_hash_cert(
            &cert_for(ZirWitnessDetail::MonotoneIntAffine {
                slope: variant,
                offset: Int::from(3),
            }),
            &i1,
        );
        assert_ne!(d, d_base_1, "single-bit or sign flip must change digest");
    }

    let d_mod = alpha_hash_cert(
        &cert_for(ZirWitnessDetail::ContiguousMod {
            modulus: bit16k.clone(),
        }),
        &i1,
    );
    let d_stride = alpha_hash_cert(
        &cert_for(ZirWitnessDetail::EuclideanStride {
            stride: bit16k.clone(),
        }),
        &i1,
    );
    let d_unpack = alpha_hash_cert(
        &cert_for(ZirWitnessDetail::EuclideanUnpack {
            divisor: bit16k.clone(),
        }),
        &i1,
    );
    let d_swiz = alpha_hash_cert(
        &cert_for(ZirWitnessDetail::BitSwizzle {
            width_bits: 64,
            basis_masks: vec![1, 2],
            inverse_masks: vec![1, 2],
            outer_affine: Some((bit16k.clone(), neg_big)),
        }),
        &i1,
    );
    let d_rat = alpha_hash_cert(
        &cert_for(ZirWitnessDetail::MonotoneRatAffine {
            slope: Rat::new(bit16k, Int::from(7))?,
            offset: Rat::zero(),
        }),
        &i1,
    );

    let all = [d_base_1, d_mod, d_stride, d_unpack, d_swiz, d_rat];
    for (idx, &x) in all.iter().enumerate() {
        for &y in &all[idx + 1..] {
            assert_ne!(x, y, "distinct witness kinds must hash distinctly");
        }
    }
    Ok(())
}
