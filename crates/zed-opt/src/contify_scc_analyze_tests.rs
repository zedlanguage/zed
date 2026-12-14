//! Defensive unit tests for `contify_scc_analyze.rs`.

use super::*;
use zed_intern::StringInterner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, FuncDef, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType};

fn build_dangling_fixture() -> (
    zed_zir::ZirModule,
    StringInterner,
    FuncId,
    FuncId,
    RegionId,
    RegionId,
    RegionId,
    RegionId,
    NodeId,
    ValueId,
    ValueId,
    ValueId,
) {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let bt = EdgeFact::typed(ZirType::Bool);
    let (mut i, mut b) = (StringInterner::new(), ModuleBuilder::new());
    let (fb, fp) = b
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let fid = b.add_function(i.intern("f"), fb, false, sp).unwrap();
    let (_, cy) = b
        .emit_apply(
            fb,
            ApplyTarget::Direct(fid),
            &[fp[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    let (_, one) = b
        .emit_const(fb, ConstVal::Int(Int::from(1)), it.clone(), sp)
        .unwrap();
    let (gt, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (ge, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (in1, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (in2, _) = b.create_region(RegionKind::GammaBranch, &[]).unwrap();
    b.set_region_results(in1, &[one]).unwrap();
    b.set_region_results(in2, &[one]).unwrap();
    let (_, c1) = b
        .emit_const(gt, ConstVal::Bool(true), bt.clone(), sp)
        .unwrap();
    let (_, ig) = b
        .emit_gamma(gt, c1, &[], &[in1, in2], std::slice::from_ref(&it), sp)
        .unwrap();
    b.set_region_results(gt, &ig).unwrap();
    b.set_region_results(ge, &[fp[0]]).unwrap();
    let (_, gc) = b.emit_const(fb, ConstVal::Bool(false), bt, sp).unwrap();
    let (gnid, _) = b
        .emit_gamma(fb, gc, &[], &[gt, ge], std::slice::from_ref(&it), sp)
        .unwrap();
    let _ = b.emit_return(fb, &[cy[0]], sp).unwrap();
    b.set_region_results(fb, &[cy[0]]).unwrap();
    let (eb, _) = b.create_region(RegionKind::Function, &[]).unwrap();
    let eid = b.add_function(i.intern("empty"), eb, false, sp).unwrap();
    (
        b.finish(),
        i,
        fid,
        eid,
        fb,
        gt,
        ge,
        in1,
        gnid,
        fp[0],
        cy[0],
        one,
    )
}

#[test]
fn analyze_defensive_dangling_ids_and_tail_node_guards() {
    let (mut m, mut i, fid, eid, fb, gt, ge, in1, gnid, fp0, cy0, one) = build_dangling_fixture();
    let sp = Span::synthetic();
    let (bad_r, bad_n) = (RegionId::from_u32(999), NodeId::from_u32(999));
    m.regions.get_mut(fb).unwrap().nodes.push(bad_n);
    m.regions.get_mut(gt).unwrap().nodes.push(bad_n);
    assert!(find_strict_tail_node(&m, fb).is_some());
    assert!(find_strict_tail_node(&m, ge).is_none());
    assert!(find_strict_tail_node(&m, in1).is_none());
    let pb = RegionId::from_u32(0);
    let saved_res = m.regions.get(pb).unwrap().results.clone();
    m.regions.get_mut(pb).unwrap().results = vec![fp0];
    assert!(find_strict_tail_node(&m, pb).is_none());
    m.regions.get_mut(pb).unwrap().results.clear();
    assert!(find_strict_tail_node(&m, pb).is_none());
    m.regions.get_mut(pb).unwrap().results = vec![ValueId::from_u32(999)];
    assert!(find_strict_tail_node(&m, pb).is_none());
    m.regions.get_mut(pb).unwrap().results = saved_res;
    if let Some(v) = m.values.get_mut(cy0) {
        v.origin = ValueOrigin::NodeOutput {
            node: bad_n,
            index: 0,
        };
    }
    assert!(find_strict_tail_node(&m, fb).is_none());
    if let Some(n) = m.nodes.get_mut(gnid) {
        n.kind = NodeKind::Theta { body: bad_r };
    }
    assert!(!node_or_children_use_any(&m, gnid, &[cy0]));
    assert!(!node_or_children_use_any(&m, bad_n, &[cy0]));
    m.regions.get_mut(fb).unwrap().results.push(one);
    assert!(find_strict_tail_node(&m, fb).is_none());
    let _ = analyze_func(&m, FuncId::from_u32(999));
    let _ = m.funcs.push(FuncDef {
        name: i.intern("bad"),
        body: bad_r,
        exported: false,
        span: sp,
    });
    assert!(analyze_contify_sccs(&m, &ContifySccConfig::default()).is_empty());
    let infos = vec![analyze_func(&m, fid), analyze_func(&m, eid)];
    let empty_bs = BitSet::with_capacity(m.funcs.len());
    let mset: FastHashSet<FuncId> = [eid].into_iter().collect();
    assert!(
        validate_scc_members(
            &m,
            &infos,
            &empty_bs,
            &empty_bs,
            &[eid],
            &mset,
            &ContifySccConfig::default()
        )
        .is_none()
    );
}

#[test]
fn analyze_validate_mismatched_results_and_oob_outputs() {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let mut i = StringInterner::new();
    let mut b6 = ModuleBuilder::new();
    let (r6a, p6a) = b6
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let (r6b, p6b) = b6
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let f6a = b6.add_function(i.intern("m6a"), r6a, false, sp).unwrap();
    let f6b = b6.add_function(i.intern("m6b"), r6b, false, sp).unwrap();
    b6.set_region_results(r6a, &[p6a[0]]).unwrap();
    b6.set_region_results(r6b, &[p6b[0], p6b[0]]).unwrap();
    let m6 = b6.finish();
    let in6 = vec![analyze_func(&m6, f6a), analyze_func(&m6, f6b)];
    let bs6 = BitSet::with_capacity(m6.funcs.len());
    let ms6: FastHashSet<FuncId> = [f6a, f6b].into_iter().collect();
    assert!(
        validate_scc_members(
            &m6,
            &in6,
            &bs6,
            &bs6,
            &[f6a, f6b],
            &ms6,
            &ContifySccConfig::default()
        )
        .is_none()
    );
    let mut b5 = ModuleBuilder::new();
    let (r5, p5) = b5
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let f5 = b5.add_function(i.intern("z5"), r5, false, sp).unwrap();
    let (n5, c5) = b5
        .emit_apply(
            r5,
            ApplyTarget::Direct(f5),
            &[p5[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    b5.set_region_results(r5, &c5).unwrap();
    let mut m5 = b5.finish();
    m5.regions.get_mut(r5).unwrap().results.push(p5[0]);
    assert!(find_strict_tail_node(&m5, r5).is_none());
    m5.regions.get_mut(r5).unwrap().results.pop();
    m5.nodes.get_mut(n5).unwrap().outputs.start = 999;
    assert!(find_strict_tail_node(&m5, r5).is_none());
}

#[test]
fn analyze_evaluate_scc_unify_and_slot_cap_guards() {
    let (m, mut i, fid, eid, ..) = build_dangling_fixture();
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let empty_bs = BitSet::with_capacity(m.funcs.len());
    let mut infos2 = vec![analyze_func(&m, fid), analyze_func(&m, eid)];
    infos2[0].has_unsupported_node = false;
    infos2[0].tail_callees = vec![eid];
    infos2[0].all_direct_callees = vec![eid];
    infos2[1].has_unsupported_node = false;
    infos2[1].tail_callees = vec![fid];
    infos2[1].all_direct_callees = vec![fid];
    let _ = evaluate_scc(
        &m,
        &infos2,
        &empty_bs,
        &empty_bs,
        vec![fid, eid],
        &ContifySccConfig::default(),
    );

    let mut b2 = ModuleBuilder::new();
    let (r1, p1) = b2
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let (r2, p2) = b2
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Bool))],
        )
        .unwrap();
    let f1 = b2.add_function(i.intern("u1"), r1, false, sp).unwrap();
    let f2 = b2.add_function(i.intern("u2"), r2, false, sp).unwrap();
    b2.set_region_results(r1, &[p1[0]]).unwrap();
    b2.set_region_results(r2, &[p2[0]]).unwrap();
    let mut m2 = b2.finish();
    m2.regions.get_mut(r2).unwrap().results = vec![ValueId::from_u32(999)];
    let mut in2 = vec![analyze_func(&m2, f1), analyze_func(&m2, f2)];
    in2[0].tail_callees = vec![f2];
    in2[0].all_direct_callees = vec![f2];
    in2[1].tail_callees = vec![f1];
    in2[1].all_direct_callees = vec![f1];
    let bs2 = BitSet::with_capacity(m2.funcs.len());
    assert!(
        evaluate_scc(
            &m2,
            &in2,
            &bs2,
            &bs2,
            vec![f1, f2],
            &ContifySccConfig::default()
        )
        .is_none()
    );

    let mut b3 = ModuleBuilder::new();
    let many: Vec<ParamSpec> = (0..40).map(|_| ParamSpec::new(it.clone())).collect();
    let (r3a, p3a) = b3.create_region(RegionKind::Function, &many).unwrap();
    let (r3b, p3b) = b3.create_region(RegionKind::Function, &many).unwrap();
    let f3a = b3.add_function(i.intern("s1"), r3a, false, sp).unwrap();
    let f3b = b3.add_function(i.intern("s2"), r3b, false, sp).unwrap();
    b3.set_region_results(r3a, &[p3a[0]]).unwrap();
    b3.set_region_results(r3b, &[p3b[0]]).unwrap();
    let mut m3 = b3.finish();
    m3.regions
        .get_mut(r3b)
        .unwrap()
        .params
        .push(ValueId::from_u32(999));
    let mut in3 = vec![analyze_func(&m3, f3a), analyze_func(&m3, f3b)];
    in3[0].has_tail_gamma = true;
    in3[0].tail_callees = vec![f3b];
    in3[0].all_direct_callees = vec![f3b];
    in3[1].tail_callees = vec![f3a];
    in3[1].all_direct_callees = vec![f3a];
    let bs3 = BitSet::with_capacity(m3.funcs.len());
    let _ = evaluate_scc(
        &m3,
        &in3,
        &bs3,
        &bs3,
        vec![f3a, f3b],
        &ContifySccConfig::default(),
    );

    // Cover `node_or_children_use_any`: direct input, child result capture, child node capture,
    // missing child region (`continue`), and clean miss (`false`).
    let mut b4 = ModuleBuilder::new();
    let (r4, p4) = b4
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let (_, c_t) = b4
        .emit_const(
            r4,
            zed_zir::ConstVal::Bool(true),
            EdgeFact::typed(ZirType::Bool),
            sp,
        )
        .unwrap();
    let (gb_res, _) = b4.create_region(RegionKind::GammaBranch, &[]).unwrap();
    b4.set_region_results(gb_res, &[p4[0]]).unwrap();
    let (gb_nod, _) = b4.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, add_c) = b4
        .emit_prim(
            gb_nod,
            zed_zir::PrimOp::Add,
            &[p4[0], p4[0]],
            it.clone(),
            sp,
        )
        .unwrap();
    b4.set_region_results(gb_nod, &[add_c]).unwrap();
    let (gb_miss, _) = b4.create_region(RegionKind::GammaBranch, &[]).unwrap();
    let (_, c0) = b4
        .emit_const(gb_miss, zed_zir::ConstVal::Int(0.into()), it.clone(), sp)
        .unwrap();
    b4.set_region_results(gb_miss, &[c0]).unwrap();
    let (g_res, _) = b4
        .emit_gamma(
            r4,
            c_t,
            &[],
            &[gb_miss, gb_res],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    let (g_nod, _) = b4
        .emit_gamma(
            r4,
            c_t,
            &[],
            &[gb_miss, gb_nod],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    let (g_miss, _) = b4
        .emit_gamma(
            r4,
            c_t,
            &[],
            &[gb_miss, gb_miss],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    b4.set_region_results(r4, &[p4[0]]).unwrap();
    let mut m4 = b4.finish();
    assert!(node_or_children_use_any(&m4, g_res, &[p4[0]]));
    assert!(node_or_children_use_any(&m4, g_nod, &[p4[0]]));
    assert!(!node_or_children_use_any(&m4, g_miss, &[p4[0]]));
    // Corrupt one branch in g_miss to OOB RegionId(999) to hit `continue`.
    m4.region_pool.push(RegionId::from_u32(999));
    let oob_idx = (m4.region_pool.len() - 1) as u32;
    if let Some(n) = m4.nodes.get_mut(g_miss) {
        n.kind = zed_zir::NodeKind::Gamma {
            branches: zed_zir::IdSpan {
                start: oob_idx,
                len: 1,
            },
        };
    }
    assert!(!node_or_children_use_any(&m4, g_miss, &[p4[0]]));

    // Cover all 5 remaining protected-func tables (memoized_funcs, intrinsics, c_exports,
    // linalg_tags, ad_sites) + ElseHandle with Some(default_arm) in collect_lambda_called_funcs
    // and analyze_func.
    let mut b5 = ModuleBuilder::new();
    let (r_cal, p_cal) = b5
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let f_cal = b5.add_function(i.intern("cal"), r_cal, false, sp).unwrap();
    b5.set_region_results(r_cal, &[p_cal[0]]).unwrap();
    let (r_ent, p_ent) = b5
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let f_ent = b5.add_function(i.intern("ent"), r_ent, false, sp).unwrap();
    let (eb, _) = b5.create_region(RegionKind::ElseBody, &[]).unwrap();
    b5.set_region_results(eb, &[p_ent[0]]).unwrap();
    let (ed, _) = b5.create_region(RegionKind::ElseHandler, &[]).unwrap();
    let (_, ed_call) = b5
        .emit_apply(
            ed,
            ApplyTarget::Direct(f_cal),
            &[p_ent[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    b5.set_region_results(ed, &[ed_call[0]]).unwrap();
    let (_, eh_out) = b5
        .emit_else_handle(r_ent, eb, &[], Some(ed), &[], std::slice::from_ref(&it), sp)
        .unwrap();
    b5.set_region_results(r_ent, &[eh_out[0]]).unwrap();
    b5.set_entry(f_ent);
    let mut m5 = b5.finish();
    m5.memoized_funcs.push(f_cal);
    m5.intrinsics.push(zed_zir::IntrinsicTag {
        func: f_cal,
        id: zed_zir::IntrinsicId::BitPopcount,
    });
    m5.c_exports.push(zed_zir::ZirCExport {
        func: f_cal,
        c_symbol: "c_cal".to_owned(),
        zed_name: "cal".to_owned(),
        arena_mode: false,
    });
    m5.linalg_tags.push(zed_zir::ZirLinalgTag {
        func: f_cal,
        op: zed_zir::ZirLinalgOp::MatmulDense {
            m: None,
            k: None,
            n: None,
            swizzle: None,
        },
        layout: None,
        dim_mismatch_atom: i.intern("dimensionMismatch"),
        singular_atom: i.intern("singularMatrix"),
    });
    m5.ad_sites.push(zed_zir::ZirAdSite {
        func: f_cal,
        primal_func: f_ent,
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    let plan5 = analyze_contify_sccs(&m5, &ContifySccConfig::default());
    assert!(plan5.is_empty());

    // Cover direct input match in `node_or_children_use_any` (line 314), sibling-use rejection
    // in `find_strict_tail_node` (line 303), and non-tail intra-SCC rejection (`all_intra != tail_intra`, line 428).
    let mut b6 = ModuleBuilder::new();
    let (ra, pa) = b6
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let fa = b6.add_function(i.intern("fa"), ra, false, sp).unwrap();
    let (rb, pb) = b6
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let fb = b6.add_function(i.intern("fb"), rb, false, sp).unwrap();
    let (_, call_b) = b6
        .emit_apply(
            rb,
            ApplyTarget::Direct(fa),
            &[pb[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    b6.set_region_results(rb, &[call_b[0]]).unwrap();
    // fa calls fb once in non-tail position and once in tail position so {fa, fb} forms an SCC
    // with all_intra == 2 != tail_intra == 1.
    let (_, call_a) = b6
        .emit_apply(
            ra,
            ApplyTarget::Direct(fb),
            &[pa[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    let (add_nid, add_v) = b6
        .emit_prim(ra, PrimOp::Add, &[call_a[0], pa[0]], it.clone(), sp)
        .unwrap();
    let (_, call_a_tail) = b6
        .emit_apply(
            ra,
            ApplyTarget::Direct(fb),
            &[add_v],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    b6.set_region_results(ra, &[call_a_tail[0]]).unwrap();
    let (rc, pc) = b6
        .create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])
        .unwrap();
    let _fc = b6.add_function(i.intern("fc"), rc, false, sp).unwrap();
    let (_, call_c) = b6
        .emit_apply(
            rc,
            ApplyTarget::Direct(fb),
            &[pc[0]],
            std::slice::from_ref(&it),
            sp,
        )
        .unwrap();
    let _ = b6
        .emit_prim(rc, PrimOp::Add, &[call_c[0], pc[0]], it, sp)
        .unwrap();
    b6.set_region_results(rc, &[call_c[0]]).unwrap();
    b6.set_entry(fa);
    let m6 = b6.finish();
    assert!(node_or_children_use_any(&m6, add_nid, &[call_a[0]]));
    assert!(find_strict_tail_node(&m6, rc).is_none());
    assert!(analyze_contify_sccs(&m6, &ContifySccConfig::default()).is_empty());
}
