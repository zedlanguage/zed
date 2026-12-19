//! Additional branch, overflow, malformed-node, and fallback coverage tests
//! for `affine_wf`, `guard`, `analyze`, and `analyze_domain`.
#![forbid(unsafe_code)]
use super::affine_wf::{
    AffineWavefrontError, AffineWavefrontShape, skew_shear, solve_affine_wavefront,
    verify_affine_wavefront_shape,
};
use super::analyze::{BodyScan, DpMode, Reject, analyze_func, resolve_value, scan_body};
use super::analyze_domain::{DomainInput, ParamDomain, PathCond, path_conditions, plan_domain};
use super::guard::{CmpOp, DimRange, GuardArena, GuardCtx, GuardNode, const_int_of};
use super::lower_tests::{Res, b_f, call_self, i_f, int_c, sp};
use super::{RecDpConfig, rec_dp_module};
use zed_ds::DenseMap;
use zed_intern::Interner;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, IdSpan, ModuleBuilder, Node, NodeId, NodeKind, ParamSpec,
    PrimOp, RegionId, RegionKind, ValueDef, ValueId, ValueOrigin,
};
#[test]
fn affine_wavefront_overflows_and_bounds_edges() {
    let max_cone = [
        vec![i64::MAX, 0],
        vec![0, i64::MAX],
        vec![i64::MAX, i64::MAX],
    ];
    assert_eq!(
        solve_affine_wavefront(2, &max_cone),
        Err(AffineWavefrontError::Overflow)
    );
    assert_eq!(
        solve_affine_wavefront(2, &[vec![1, i64::MIN]]),
        Err(AffineWavefrontError::Overflow)
    );
    let sh = |n: Vec<i64>, pos, u| AffineWavefrontShape {
        dims: n.len(),
        normal: n,
        min_wave_step: 1,
        max_wave_lag: 1,
        is_axis_nonneg: pos,
        unimodular_shear: u,
    };
    let sh11 = sh(vec![1, 1], true, vec![vec![1, 1], vec![0, 1]]);
    assert_eq!(sh11.wave_of(&[i64::MAX, i64::MAX]), None);
    assert_eq!(sh11.skew_point(&[i64::MAX, i64::MAX]), None);
    assert_eq!(
        sh(vec![i64::MIN], false, vec![vec![-1]]).wave_bounds(&[10]),
        None
    );
    for norm_v in [i64::MIN, i64::MAX] {
        let sh2 = sh(
            vec![norm_v, norm_v],
            norm_v > 0,
            vec![vec![1, 0], vec![0, 1]],
        );
        assert_eq!(sh2.wave_bounds(&[usize::MAX, usize::MAX]), None);
    }
    let sl_ovf = sh(vec![-i64::MAX, 1], false, vec![vec![1, 0], vec![0, 1]]);
    assert_eq!(
        sl_ovf.slice_points(&[2, usize::MAX], i64::MAX),
        vec![vec![0, i64::MAX]]
    );
    let ws_ovf = sh(
        vec![i64::MIN, i64::MIN, 1],
        false,
        vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]],
    );
    assert_eq!(
        verify_affine_wavefront_shape(&ws_ovf, &[vec![i64::MIN, i64::MIN, 1]]),
        Err(AffineWavefrontError::Overflow)
    );
    assert_eq!(
        skew_shear(&[1, 0], &[vec![1]]),
        Err(AffineWavefrontError::Overflow)
    );
    assert_eq!(
        skew_shear(&[10, 1, 0], &[vec![0, 1, -2_000_000_000_000_000_000]]),
        Err(AffineWavefrontError::Overflow)
    );
    assert_eq!(
        skew_shear(&[1, 1, 1], &[vec![i64::MAX, 1, -i64::MAX]]),
        Err(AffineWavefrontError::Overflow)
    );
}
#[test]
fn guard_eval_and_malformed_zir_branches() -> Res {
    let r = (DimRange {
        lo: None,
        hi: Some(5),
    })
    .meet(DimRange {
        lo: Some(1),
        hi: None,
    });
    assert_eq!(r, DimRange::closed(1, 5));
    let mut ga = GuardArena::default();
    for (op, exp) in [
        (CmpOp::Lt, (true, false, false)),
        (CmpOp::Le, (true, true, false)),
        (CmpOp::Gt, (false, false, true)),
        (CmpOp::Ge, (false, true, true)),
        (CmpOp::Eq, (false, true, false)),
        (CmpOp::Ne, (true, false, true)),
    ] {
        let at = ga.push(GuardNode::Atom { dim: 0, op, c: 2 });
        assert_eq!(
            (ga.eval(at, &[1]), ga.eval(at, &[2]), ga.eval(at, &[3])),
            exp
        );
        assert!(!ga.eval(at, &[]));
    }
    let bad_not = ga.not(99);
    assert!(ga.eval(bad_not, &[0]));
    let (t, f) = (
        ga.push(GuardNode::Const(true)),
        ga.push(GuardNode::Const(false)),
    );
    let or_tf = ga.push(GuardNode::Or(t, f));
    assert!(ga.eval(or_tf, &[]));
    assert_eq!(ga.forall_not(f, &[]), Some(true));
    assert_malformed_guard_nodes()
}
fn emit_arity_and_gamma_guard_bads(
    b: &mut ModuleBuilder,
    body: RegionId,
    ps0: ValueId,
) -> Result<Vec<ValueId>, Box<dyn std::error::Error>> {
    let bt = b.emit_const(body, ConstVal::Bool(true), b_f(), sp())?.1;
    let (ok_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ok_br, &[bt])?;
    let (empty_br, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let bad_span = NodeKind::Gamma {
        branches: IdSpan::new(999, 2),
    };
    Ok(vec![
        b.emit_node(body, NodeKind::Const(ConstId(999)), &[], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, NodeKind::Prim(PrimOp::Not), &[], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, NodeKind::Prim(PrimOp::And), &[], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, NodeKind::Prim(PrimOp::And), &[bt], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, NodeKind::Prim(PrimOp::Lt), &[], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, NodeKind::Prim(PrimOp::Lt), &[ps0], &[b_f()], sp())?
            .1[0],
        b.emit_node(body, bad_span, &[bt], &[b_f()], sp())?.1[0],
        b.emit_gamma(body, bt, &[], &[RegionId(999), ok_br], &[b_f()], sp())?
            .1[0],
        b.emit_gamma(body, bt, &[], &[empty_br, ok_br], &[b_f()], sp())?
            .1[0],
        b.emit_gamma(body, bt, &[], &[ok_br, RegionId(999)], &[b_f()], sp())?
            .1[0],
        b.emit_gamma(body, bt, &[], &[ok_br, empty_br], &[b_f()], sp())?
            .1[0],
    ])
}
fn assert_malformed_guard_nodes() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (_, body, ps) = b.begin_function(it.intern("gm"), &[ParamSpec::new(i_f())], false, sp())?;
    let mut bads = emit_arity_and_gamma_guard_bads(&mut b, body, ps[0])?;
    b.set_region_results(body, &[ps[0]])?;
    let mut m = b.finish();
    let bad_cid = bads[0];
    let dangling = m.values.push(ValueDef {
        region: body,
        origin: ValueOrigin::NodeOutput {
            node: NodeId(999),
            index: 0,
        },
        name: None,
    });
    m.edge_facts.push(b_f());
    for (kind, inputs) in [
        (
            NodeKind::Gamma {
                branches: IdSpan::new(0, 2),
            },
            IdSpan::EMPTY,
        ),
        (NodeKind::Prim(PrimOp::Not), IdSpan::new(999, 1)),
    ] {
        let nid = m.nodes.push(Node {
            region: body,
            kind,
            inputs,
            outputs: IdSpan::EMPTY,
        });
        m.node_spans.push(sp());
        let vid = m.values.push(ValueDef {
            region: body,
            origin: ValueOrigin::NodeOutput {
                node: nid,
                index: 0,
            },
            name: None,
        });
        m.edge_facts.push(b_f());
        bads.push(vid);
    }
    bads.push(dangling);
    assert_eq!(const_int_of(&m, bad_cid), None);
    assert_eq!(const_int_of(&m, dangling), None);
    let resolve = |v: ValueId| v;
    let ctx = GuardCtx {
        module: &m,
        rec_params: &[ps[0]],
        resolve: &resolve,
    };
    assert!(!ctx.is_bool(ValueId(9999)));
    let mut arena = GuardArena::default();
    for v in bads {
        assert_eq!(ctx.parse(&mut arena, v), None);
    }
    Ok(())
}
#[test]
fn analyze_malformed_shapes_and_scan_edges() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) =
        b.begin_function(it.intern("an_m"), &[ParamSpec::new(i_f())], false, sp())?;
    let bt = b.emit_const(body, ConstVal::Bool(true), b_f(), sp())?.1;
    b.set_region_results(body, &[ps[0]])?;
    let base = b.finish();
    let mut m1 = base.clone();
    m1.funcs.get_mut(fid).ok_or("func")?.body = RegionId(999);
    assert_eq!(analyze_func(&m1, fid, &[false]).err(), Some(Reject::Shape));
    let mut m2 = base.clone();
    m2.regions.get_mut(body).ok_or("reg")?.results = vec![ValueId(9999)];
    assert_eq!(analyze_func(&m2, fid, &[false]).err(), Some(Reject::Shape));
    let mut m3 = base.clone();
    m3.regions
        .get_mut(body)
        .ok_or("reg")?
        .params
        .push(ValueId(9999));
    assert_eq!(analyze_func(&m3, fid, &[false]).err(), Some(Reject::Shape));
    let mut m4 = base.clone();
    m4.regions
        .get_mut(body)
        .ok_or("reg")?
        .nodes
        .push(NodeId(999));
    assert_eq!(scan_body(&m4, fid, body).err(), Some(Reject::Shape));
    for kind in [
        NodeKind::Gamma {
            branches: IdSpan::new(999, 2),
        },
        NodeKind::ElseHandle {
            body,
            arms: IdSpan::new(999, 1),
            default_arm: None,
        },
    ] {
        let mut mk = base.clone();
        let nid = mk.nodes.push(Node {
            region: body,
            kind,
            inputs: IdSpan::EMPTY,
            outputs: IdSpan::EMPTY,
        });
        mk.node_spans.push(sp());
        mk.regions.get_mut(body).ok_or("reg")?.nodes.push(nid);
        assert_eq!(scan_body(&mk, fid, body).err(), Some(Reject::Shape));
    }
    let mut b_gc = ModuleBuilder::from_existing(base);
    let _ = b_gc.emit_gamma(body, bt, &[], &[RegionId(999)], &[i_f()], sp())?;
    let m_gc = b_gc.finish();
    assert_eq!(scan_body(&m_gc, fid, body).err(), Some(Reject::Shape));
    Ok(())
}
#[test]
fn analyze_resolve_and_affine_arg_edges() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, _) =
        b.begin_function(it.intern("rv_fn"), &[ParamSpec::new(i_f())], false, sp())?;
    let bt = b.emit_const(body, ConstVal::Bool(true), b_f(), sp())?.1;
    let (_, lp99) = b.emit_load_param(body, 99, i_f(), sp())?;
    let (lp_nid, lp_oob) = b.emit_load_param(body, 0, i_f(), sp())?;
    let (_, lp_self) = b.emit_load_param(body, 0, i_f(), sp())?;
    let (br_ret, br_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    let _ = b.emit_return(br_ret, &[br_p[0]], sp())?;
    b.set_region_results(br_ret, &[br_p[0]])?;
    let (br_ok, br_ok_p) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(i_f())])?;
    b.set_region_results(br_ok, &[br_ok_p[0]])?;
    let (gnid, gouts) = b.emit_gamma(body, bt, &[], &[br_ret, br_ok], &[i_f()], sp())?;
    b.set_region_results(body, &gouts)?;
    let mut m = b.finish();
    assert_eq!(scan_body(&m, fid, body).err(), Some(Reject::Impure));
    m.nodes.get_mut(lp_nid).ok_or("lp")?.region = RegionId(999);
    m.regions.get_mut(body).ok_or("reg")?.params[0] = lp_self;
    let mut parent = DenseMap::with_capacity(m.regions.len());
    parent.insert(br_ret, (gnid, 0));
    parent.insert(br_ok, (NodeId(999), 1));
    for v in [lp99, lp_oob, lp_self, br_p[0], br_ok_p[0]] {
        assert_eq!(resolve_value(&m, body, &parent, v), v);
    }
    let mut ba = ModuleBuilder::new();
    let ps1 = [ParamSpec::named(it.intern("n"), i_f())];
    for kind in 0..4 {
        let (fn_id, r, p) =
            ba.begin_function(it.intern(&format!("aff_bad_{kind}")), &ps1, false, sp())?;
        let two = int_c(&mut ba, r, 2)?;
        let dyn_v = ba.emit_prim(r, PrimOp::Mul, &[p[0], two], i_f(), sp())?.1;
        let bad = match kind {
            0 => ba.emit_prim(r, PrimOp::Neg, &[p[0]], i_f(), sp())?.1,
            1 => ba.emit_prim(r, PrimOp::Sub, &[p[0], dyn_v], i_f(), sp())?.1,
            2 => ba.emit_prim(r, PrimOp::Add, &[p[0], dyn_v], i_f(), sp())?.1,
            _ => ba.emit_prim(r, PrimOp::Add, &[dyn_v, p[0]], i_f(), sp())?.1,
        };
        let (x, y) = (
            call_self(&mut ba, r, fn_id, &[bad])?,
            call_self(&mut ba, r, fn_id, &[bad])?,
        );
        let sum = ba.emit_prim(r, PrimOp::Add, &[x, y], i_f(), sp())?.1;
        ba.set_region_results(r, &[sum])?;
    }
    let mut ma = ba.finish();
    let st = rec_dp_module(&mut ma, &it, &RecDpConfig::default())?;
    assert_eq!((st.rejected_params, st.funcs_lowered), (4, 0));
    Ok(())
}
#[test]
fn direct_plan_domain_and_path_cond_edges() -> Res {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, body, ps) =
        b.begin_function(it.intern("pd_fn"), &[ParamSpec::new(i_f())], false, sp())?;
    let (c_nid, _) = b.emit_const(body, ConstVal::Bool(true), b_f(), sp())?;
    let (root_c0, cout0) =
        b.emit_apply(body, ApplyTarget::Direct(fid), &[ps[0]], &[i_f()], sp())?;
    let (leaf_empty, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (no_out_c, _) = b.emit_apply(leaf_empty, ApplyTarget::Direct(fid), &[ps[0]], &[], sp())?;
    let (ok_c, _) = b.emit_apply(
        leaf_empty,
        ApplyTarget::Direct(fid),
        &[ps[0]],
        &[i_f()],
        sp(),
    )?;
    b.set_region_results(body, &cout0)?;
    let m = b.finish();
    let resolve = |v: ValueId| v;
    let ctx = GuardCtx {
        module: &m,
        rec_params: &[ps[0]],
        resolve: &resolve,
    };
    let mut arena = GuardArena::default();
    let gt1 = arena.push(GuardNode::Atom {
        dim: 0,
        op: CmpOp::Gt,
        c: 1,
    });
    let pcs = [
        PathCond {
            guard: gt1,
            exact: true,
        },
        PathCond {
            guard: gt1,
            exact: true,
        },
    ];
    let deps = [vec![1], vec![2]];
    let doms = [ParamDomain(DimRange::FULL)];
    let empty_scan = BodyScan {
        parent: DenseMap::new(),
        else_parent: DenseMap::new(),
        calls: Vec::new(),
        max_path_calls: 0,
    };
    for calls in [
        [(root_c0, 0), (root_c0, 1)],
        [(NodeId(999), 0), (NodeId(998), 1)],
        [(no_out_c, 0), (no_out_c, 1)],
        [(ok_c, 0), (ok_c, 1)],
    ] {
        let inp = DomainInput {
            body,
            scan: &empty_scan,
            pcs: &pcs,
            calls: &calls,
            deps: &deps,
            rec_pos: &[0],
            doms: &doms,
        };
        let dp = plan_domain(&ctx, &mut arena, &inp).map_err(|_| "plan_domain")?;
        assert_eq!(dp.mode, DpMode::Rolling);
    }
    for g_nid in [c_nid, NodeId(999)] {
        let mut parent = DenseMap::new();
        parent.insert(leaf_empty, (g_nid, 0));
        let scan = BodyScan {
            parent,
            else_parent: DenseMap::new(),
            calls: vec![ok_c],
            max_path_calls: 0,
        };
        assert!(!path_conditions(&ctx, &mut arena, &scan, body, &[(ok_c, 0)])[0].exact);
    }
    Ok(())
}
pub(super) fn build_r2_body(
    b: &mut zed_zir::ModuleBuilder,
    r: zed_zir::RegionId,
    [m, n, c0, c1]: [zed_zir::ValueId; 4],
    v: u8,
) -> Result<zed_zir::ValueId, Box<dyn std::error::Error>> {
    use super::cov_a_tests::r2_pr as ip;
    use super::cov_c_tests::{push_1d_gt as g1, push_r2_pre as pre};
    use super::lower_tests::{b_f, finish_r2, i_f, int_c, sp};
    use zed_zir::{EdgeFact, ParamSpec as P, PrimOp as O, RegionKind as K, ZirType};
    let af = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let mut r0 = pre(b, r, [n, c0, c1], v)?;
    let scr = if v == 6 {
        b.emit_prim(r, O::ArrayMake, &[], af.clone(), sp())?.1
    } else {
        pre(b, r, [n, c0, c1], if v == 1 { 2 } else { 1 })?
    };
    let aset = |b: &mut zed_zir::ModuleBuilder, reg, ins: &[zed_zir::ValueId; 3]| {
        Ok::<_, Box<dyn std::error::Error>>(b.emit_prim(reg, O::ArraySet, ins, af.clone(), sp())?.1)
    };
    if v == 1 || v == 11 {
        let (idx, v7) = (if v == 11 { c1 } else { c0 }, int_c(b, r, 7)?);
        r0 = aset(b, r, &[r0, idx, v7])?;
    }
    let (rtb, rp) = b.create_region(K::ThetaBody, &[P::new(i_f()), P::new(af.clone())])?;
    let rn = ip(b, rtb, O::Add, &[rp[0], c1])?;
    let (oc, ac) = if v == 1 {
        (O::Ge, [n, rn])
    } else {
        (O::Le, [rn, n])
    };
    let rc = b.emit_prim(rtb, oc, &ac, b_f(), sp())?.1;
    let (ro, ra) = if v == 15 {
        (O::ArrayGet, [rp[1], c0])
    } else {
        (O::Add, [rp[0], c1])
    };
    let ri = ip(b, rtb, O::Sub, &[rp[0], c0])?;
    let rv = ip(b, rtb, ro, &ra)?;
    let rs = aset(b, rtb, &[rp[1], ri, rv])?;
    b.set_region_results(rtb, &[rc, rn, rs])?;
    let lo_v = match v {
        3 => int_c(b, r, 2)?,
        1 => c1,
        _ => c0,
    };
    let rpred = b.emit_prim(r, O::Ge, &[n, lo_v], b_f(), sp())?.1;
    let row0 = if v == 7 {
        r0
    } else {
        g1(b, r, [rpred, lo_v, r0], rtb)?
    };
    let ps3 = [P::new(i_f()), P::new(af.clone()), P::new(af.clone())];
    let (ob, obp) = b.create_region(K::ThetaBody, &ps3)?;
    let (bo, ba) = if v == 14 {
        (O::ArrayGet, [obp[1], c0])
    } else {
        (O::Add, [obp[0], c1])
    };
    let bias = ip(b, ob, bo, &ba)?;
    let cur0 = if v == 4 {
        obp[2]
    } else {
        aset(b, ob, &[obp[2], c0, bias])?
    };
    let cur1 = if v == 10 {
        cur0
    } else {
        super::tests::push_r2_inner(b, ob, [obp[1], cur0, n, c1, bias], v)?
    };
    let onx = ip(b, ob, O::Add, &[obp[0], c1])?;
    let oc2 = b
        .emit_prim(
            ob,
            if v == 12 { O::Lt } else { O::Le },
            &[onx, m],
            b_f(),
            sp(),
        )?
        .1;
    b.set_region_results(ob, &[oc2, onx, cur1, if v == 5 { obp[2] } else { obp[1] }])?;
    finish_r2(b, r, ob, [m, if v == 8 { m } else { n }, c1, row0, scr])
}
