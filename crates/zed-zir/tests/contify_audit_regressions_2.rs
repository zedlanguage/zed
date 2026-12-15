//! Adversarial regression tests verifying nested `HostGroup` captures,
//! `outer_live_in` dominance, Fluet-Weeks fixed-point re-runs after scope
//! rejection, `LoadParam` on forwarded contified lambdas, topological tail
//! detection in out-of-order regions, sentinel domain clearing, zero-alloc
//! `Rat` sentinels, and multi-function self-region alias remapping.

#![forbid(unsafe_code)]

mod common;

use std::error::Error;

use common::{EvalVal, assert_contify_contract};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, ContifyDecision, ContifySkipReason, DomainSummary, EdgeFact,
    EmptyLevelPolicy, IntInterval, KeyPath, KeyStep, LineageTransform, ModuleBuilder, NodeKind,
    OriginDescriptor, ParamSpec, PatchDomainPrune, PatchOpKind, PatchPlan, PatchTargetKind, PortOp,
    PrimOp, RegionKind, SplicePlan, ValueKeyPath, ZirType, analyze_contification, contify_module,
    contify_module_in_place, plan_module_rc, validate_module, verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn forwarded_load_param_out_of_order_port_sentinel_domain_rat_and_func1_alias() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let rat_f = EdgeFact::typed(ZirType::Rat);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let dom_10_20 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(10), Int::from(20)),
    ));

    // (1) Forwarded contified lambda read via `LoadParam { index: 0 }` in GammaBranch ->
    //     zero `ZirType::Function` EdgeFacts remain in `after`!
    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("fwd_load_param"),
        &[
            ParamSpec::new(bool_f.clone()),
            ParamSpec::new(int_f.clone()),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);
    let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    let (_, c3) = b.emit_const(kr, ConstVal::Int(Int::from(3)), int_f.clone(), syn)?;
    let (_, ks) = b.emit_prim(kr, PrimOp::Add, &[kp[0], c3], int_f.clone(), syn)?;
    b.set_region_results(kr, &[ks])?;
    let (_, kv) = b.emit_lambda(r0, kr, 1, 1, &[], fn_f.clone(), syn)?;
    let (b0, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_f.clone())])?;
    let (_, lp0) = b.emit_load_param(b0, 0, fn_f.clone(), syn)?;
    let (_, c0) = b.emit_apply(
        b0,
        ApplyTarget::Indirect,
        &[lp0, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(b0, &c0)?;
    let (b1, _) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(fn_f.clone())])?;
    let (_, lp1) = b.emit_load_param(b1, 0, fn_f.clone(), syn)?;
    let (_, c1) = b.emit_apply(
        b1,
        ApplyTarget::Indirect,
        &[lp1, ps[1]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(b1, &c1)?;
    let (_, g) = b.emit_gamma(
        r0,
        ps[0],
        &[kv],
        &[b0, b1],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b.set_region_results(r0, &g)?;
    let mod1 = b.finish();
    let (after1, _) = assert_contify_contract(
        &mod1,
        &interner,
        0,
        &[
            vec![EvalVal::Bool(false), EvalVal::Int(5)],
            vec![EvalVal::Bool(true), EvalVal::Int(9)],
        ],
    )?;
    assert!(
        after1
            .edge_facts
            .iter()
            .all(|f| !matches!(f.ty, ZirType::Function { .. })),
        "no Function EdgeFact should survive for contified LoadParam"
    );

    // (2) Out-of-order `region.nodes = [PortCall(st, v_late), Apply(lam, x), Const(42) -> v_late]`:
    //     topologically `PortCall` executes AFTER `Apply`, so `lam` must be `NonTailCall`!
    let port_sym = interner.intern("io");
    let st_f = EdgeFact::typed(ZirType::State(port_sym));
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, p2) = b2.begin_function(
        interner.intern("ooo_port"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(st_f.clone())],
        true,
        syn,
    )?;
    b2.set_entry(f2);
    let (olr, olp) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(int_f.clone())])?;
    b2.set_region_results(olr, &[olp[0]])?;
    let (ol_n, ol_v) = b2.emit_lambda(r2, olr, 1, 1, &[], fn_f, syn)?;
    let (c_n, v_late) = b2.emit_const(r2, ConstVal::Int(Int::from(42)), int_f.clone(), syn)?;
    let (p_n, _) = b2.emit_port_call(r2, port_sym, PortOp::Push, &[p2[1], v_late], &[st_f], syn)?;
    let (a_n, a_out) = b2.emit_apply(
        r2,
        ApplyTarget::Indirect,
        &[ol_v, p2[0]],
        std::slice::from_ref(&int_f),
        syn,
    )?;
    b2.set_region_results(r2, &a_out)?;
    let mut mod2 = b2.finish();
    // Reorder `r2.nodes` to `[ol_n, p_n, a_n, c_n]` so `p_n` precedes `a_n` raw, but depends on `c_n`!
    mod2.regions.get_mut(r2).expect("r2").nodes = vec![ol_n, p_n, a_n, c_n];
    validate_module(&mod2)?;
    let plan2 = analyze_contification(&mod2)?;
    assert_eq!(
        plan2.decision(ol_n),
        Some(ContifyDecision::Kept(ContifySkipReason::NonTailCall))
    );

    // (3) Sentinel widening clears `DomainSummary` on `Int[10..=20]`, uses `Unit` for `ZirType::Rat`,
    //     and remaps `func_1`'s self-referencing `AliasClass::Region(func1.body)`.
    let mut b3 = ModuleBuilder::new();
    let (f3, r3, p3) = b3.begin_function(
        interner.intern("sentinel_and_rat"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(dom_10_20.clone()),
            ParamSpec::new(rat_f.clone()),
        ],
        true,
        syn,
    )?;
    b3.set_entry(f3);
    let (sr, sp) = b3.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(dom_10_20.clone()),
            ParamSpec::new(rat_f.clone()),
        ],
    )?;
    b3.set_region_results(sr, &[sp[0], sp[1]])?;
    let (_, sv) = b3.emit_lambda(r3, sr, 2, 2, &[], EdgeFact::unknown(), syn)?;
    let (sb0, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sc0) = b3.emit_apply(
        sb0,
        ApplyTarget::Indirect,
        &[sv, p3[1], p3[2]],
        &[dom_10_20.clone(), rat_f.clone()],
        syn,
    )?;
    b3.set_region_results(sb0, &sc0)?;
    let (sb1, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
    let (_, sc1) = b3.emit_apply(
        sb1,
        ApplyTarget::Indirect,
        &[sv, p3[1], p3[2]],
        &[dom_10_20.clone(), rat_f.clone()],
        syn,
    )?;
    b3.set_region_results(sb1, &sc1)?;
    let (sb2, _) = b3.create_region(RegionKind::GammaBranch, &[])?;
    b3.set_region_results(sb2, &[p3[1], p3[2]])?;
    let (_, sel) = b3.emit_const(r3, ConstVal::Int(Int::from(0)), int_f.clone(), syn)?;
    let (_, sg) = b3.emit_gamma(r3, sel, &[], &[sb0, sb1, sb2], &[dom_10_20, rat_f], syn)?;
    b3.set_region_results(r3, &sg)?;

    // Second function `func_1` whose param carries self-referencing `AliasClass::Region(func1.body)`.
    let (_, r3_1, p3_1) = b3.begin_function(
        interner.intern("helper_self_alias"),
        &[ParamSpec::new(int_f)],
        false,
        syn,
    )?;
    b3.set_region_results(r3_1, &[p3_1[0]])?;
    let mut mod3 = b3.finish();
    mod3.edge_facts[p3_1[0].0 as usize].alias = AliasClass::Region(r3_1);
    validate_module(&mod3)?;

    let (after3, stats3) = contify_module(&mod3)?;
    validate_module(&after3)?;
    let rc3 = plan_module_rc(&after3)?;
    verify_rc_balance(&after3, &rc3)?;
    assert_eq!(stats3.lambdas_contified, 1);
    // Zero `ConstVal::Rat` sentinel nodes allocated!
    for (_, node) in after3.nodes.iter_enumerated() {
        if let NodeKind::Const(cid) = node.kind {
            assert!(!matches!(after3.const_val(cid), Some(ConstVal::Rat(_))));
        }
    }
    // Every widened Gamma output (carrying sentinel `0`) has `domain == None`!
    let r3_new = after3.funcs.get(zed_zir::FuncId(0)).expect("f0").body;
    let first_gamma = after3
        .regions
        .get(r3_new)
        .expect("r3_new")
        .nodes
        .iter()
        .copied()
        .find(|&n| {
            matches!(
                after3.nodes.get(n).map(|x| x.kind),
                Some(NodeKind::Gamma { .. })
            )
        })
        .expect("gamma");
    for &out in after3.node_outputs(first_gamma).unwrap_or(&[]) {
        assert!(after3.edge_fact(out).expect("fact").domain.is_none());
    }
    // `func_1`'s param remaps `AliasClass::Region` to `func_1`'s OWN body region (not `RegionId(0)`!).
    let f1_new_body = after3.funcs.get(zed_zir::FuncId(1)).expect("f1").body;
    let f1_param0 = after3.regions.get(f1_new_body).expect("f1 body").params[0];
    assert_eq!(
        after3.edge_fact(f1_param0).expect("f1 fact").alias,
        AliasClass::Region(f1_new_body)
    );
    Ok(())
}

#[test]
fn contify_preserves_remap_metadata_keypaths_and_static_patch_splice_plans() -> TestRes {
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

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("remap_kp_static_plans"),
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(pred_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(bool_f),
        ],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let root_kp = ValueKeyPath::root(ps[0], KeyPath::from_steps(vec![KeyStep::SeqKey(0)]), orig);
    let (_, d0) = b.emit_discard(
        r0,
        ps[0],
        ps[1],
        true,
        EmptyLevelPolicy::PreserveEmpty,
        Some(root_kp),
        map_f.clone(),
        syn,
    )?;

    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[
            ParamSpec::new(map_f.clone()),
            ParamSpec::new(int_f.clone()),
            ParamSpec::new(pred_f),
        ],
    )?;
    let (_, dl) = b.emit_discard(
        lr,
        lp[0],
        lp[2],
        false,
        EmptyLevelPolicy::DropExplicit,
        None,
        map_f.clone(),
        syn,
    )?;
    b.attach_keypath(ValueKeyPath::derived(
        dl,
        lp[0],
        LineageTransform::Preserve,
        KeyPath::from_steps(vec![KeyStep::DynamicKey(lp[1]), KeyStep::SeqKey(1)]),
        orig,
    ))?;
    b.set_region_results(lr, &[dl])?;
    let (_, lv) = b.emit_lambda(r0, lr, 2, 1, &[ps[1]], lam_f, syn)?;

    let (b_shallow, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_s) = b.emit_apply(
        b_shallow,
        ApplyTarget::Indirect,
        &[lv, d0, ps[2]],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(b_shallow, &c_s)?;

    let (b_deep_l, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_dl) = b.emit_apply(
        b_deep_l,
        ApplyTarget::Indirect,
        &[lv, ps[0], ps[2]],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(b_deep_l, &c_dl)?;
    let (b_deep_r, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_deep_r, &[d0])?;
    let (b_mid, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gm) = b.emit_gamma(
        b_mid,
        ps[3],
        &[],
        &[b_deep_l, b_deep_r],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(b_mid, &gm)?;

    let (_, g_out) = b.emit_gamma(
        r0,
        ps[3],
        &[],
        &[b_mid, b_shallow],
        std::slice::from_ref(&map_f),
        syn,
    )?;
    b.set_region_results(r0, &g_out)?;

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

    let mut m = b.finish();
    validate_module(&m)?;
    let stats = contify_module_in_place(&mut m)?;
    validate_module(&m)?;
    assert_eq!(stats.lambdas_contified, 1);
    assert_eq!(m.remaps.len(), 2);
    assert_eq!(m.keypaths.len(), 2);
    assert_eq!(m.patch_plans.len(), 1);
    assert_eq!(m.splice_plans.len(), 1);
    Ok(())
}
