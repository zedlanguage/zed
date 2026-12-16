//! Targeted negative-guard unit tests for `wavefront_tiled/extract.rs` and `extract_body.rs`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

use super::extract::{
    extract_wavefront_2d_families, has_no_conflicting_wavefront_plan, is_var_minus_one,
    is_var_plus_one, match_inner_j_loop, unwrap_inner_theta_and_pre,
};
use super::extract_body::BodyLowerCtx;
use super::find_first_nested_theta;
use crate::proof_opts::analyze_module_opts;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn extract_and_body_negative_guard_branches() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let str_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Str)));
    let p_i = ParamSpec::new(int_f.clone());
    let p_a = ParamSpec::new(arr_f.clone());
    let p_s = ParamSpec::new(str_arr);
    let (_, root, fps) = b
        .begin_function(
            it.intern("g"),
            &[p_i.clone(), p_a.clone(), p_s],
            false,
            sp(),
        )
        .expect("fn");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("c2");
    let (_, c1_p_i) = b
        .emit_prim(root, PrimOp::Add, &[c1, fps[0]], int_f.clone(), sp())
        .expect("c1pi");
    let (_, mul_v) = b
        .emit_prim(root, PrimOp::Mul, &[fps[0], c1], int_f.clone(), sp())
        .expect("mul");
    let (_, bad_unary) = b
        .emit_prim(root, PrimOp::Neg, &[fps[0], c1], int_f.clone(), sp())
        .expect("bu");
    let (_, bad_bin) = b
        .emit_prim(root, PrimOp::Add, &[fps[0]], int_f.clone(), sp())
        .expect("bb");
    let (_, bad_arr_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[fps[2], fps[0]],
            int_f.clone(),
            sp(),
        )
        .expect("bag");
    let (_, bad_idx_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[fps[1], c2], int_f.clone(), sp())
        .expect("big");
    let (_, arr_in_body) = b
        .emit_prim(root, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp())
        .expect("aib");
    let (_, local_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[arr_in_body, fps[0]],
            int_f.clone(),
            sp(),
        )
        .expect("lg");
    let (tb, tps) = b
        .create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])
        .expect("tb");
    let (_, tj1) = b
        .emit_prim(tb, PrimOp::Add, &[c1, tps[0]], int_f.clone(), sp())
        .expect("tj1");
    let (_, tcond) = b
        .emit_prim(tb, PrimOp::Le, &[tj1, c2], bool_f, sp())
        .expect("tc");
    let (_, tset) = b
        .emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tps[1], tps[0], c1],
            arr_f.clone(),
            sp(),
        )
        .expect("ts");
    b.set_region_results(tb, &[tcond, tj1, tset]).expect("tbr");
    let (_, t_outs) = b
        .emit_theta(root, tb, &[c1, fps[1]], &[int_f.clone(), arr_f], sp())
        .expect("th");
    let (g0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g0");
    b.set_region_results(g0, &[c1]).expect("g0r");
    let (g1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g1");
    b.set_region_results(g1, &[c2]).expect("g1r");
    let (g2, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g2");
    b.set_region_results(g2, &[c1]).expect("g2r");
    let (_, g3_out) = b
        .emit_gamma(
            root,
            tcond,
            &[],
            &[g0, g1, g2],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("g3");
    let (eb, eps) = b
        .create_region(RegionKind::ElseBody, &[p_a, p_i])
        .expect("eb");
    let (_, eget) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], int_f.clone(), sp())
        .expect("eg");
    b.set_region_results(eb, &[eget]).expect("ebr");
    let (eh1, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh1");
    b.set_region_results(eh1, &[c1]).expect("eh1r");
    let (eh2, _) = b.create_region(RegionKind::ElseHandler, &[]).expect("eh2");
    b.set_region_results(eh2, &[c2]).expect("eh2r");
    let (_, e2_out) = b
        .emit_else_handle(
            root,
            eb,
            &[
                ElseArm {
                    atom: it.intern("a"),
                    handler: eh1,
                },
                ElseArm {
                    atom: it.intern("b"),
                    handler: eh2,
                },
            ],
            None,
            &[fps[1], fps[0]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("e2");
    let (eb_bad, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ebb");
    b.set_region_results(eb_bad, &[mul_v]).expect("ebbr");
    let (_, ebad_out) = b
        .emit_else_handle(
            root,
            eb_bad,
            &[],
            Some(eh1),
            &[],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ebad");
    b.set_region_results(root, &[c1_p_i]).expect("rr");
    let m = b.finish();
    assert!(is_var_plus_one(&m, c1_p_i, fps[0]));
    assert!(!is_var_plus_one(&m, mul_v, fps[0]));
    assert!(!is_var_minus_one(&m, mul_v, fps[0]));
    assert!(!is_var_minus_one(&m, bad_bin, fps[0]));
    assert!(has_no_conflicting_wavefront_plan(&m, zed_zir::NodeId(999)));
    assert!(unwrap_inner_theta_and_pre(&m, fps[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, g3_out[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, t_outs[0]).is_none());
    assert!(unwrap_inner_theta_and_pre(&m, t_outs[1]).is_some());
    assert!(match_inner_j_loop(&m, t_outs[1]).is_some());
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);
    let mut ob = FastHashSet::default();
    ob.insert(root);
    let mut extras = Vec::new();
    let mut ctx = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &ob,
        aliases: &FastHashMap::default(),
        i_val: fps[0],
        j_val: Some(c2),
        prev_row: None,
        cur_row: None,
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let env = FastHashMap::default();
    for v in [
        zed_zir::ValueId(9999),
        bad_unary,
        bad_bin,
        bad_arr_get,
        bad_idx_get,
        local_get,
        g3_out[0],
        e2_out[0],
        ebad_out[0],
        t_outs[1],
    ] {
        assert!(ctx.lower_val(v, &env).is_none());
    }
    // Cover find_first_nested_theta dup-region, OOB-region, and OOB-node continues.
    let mut m_nft = m.clone();
    m_nft.region_pool.push(root);
    m_nft.region_pool.push(zed_zir::RegionId(999));
    let gs = (m_nft.region_pool.len() - 2) as u32;
    let gn = m_nft.nodes.push(zed_zir::Node {
        region: root,
        kind: zed_zir::NodeKind::Gamma {
            branches: zed_zir::IdSpan { start: gs, len: 2 },
        },
        inputs: zed_zir::IdSpan { start: 0, len: 0 },
        outputs: zed_zir::IdSpan { start: 0, len: 0 },
    });
    if let Some(r) = m_nft.regions.get_mut(root) {
        r.nodes.clear();
        r.nodes.push(zed_zir::NodeId(999));
        r.nodes.push(gn);
    }
    assert!(find_first_nested_theta(&m_nft, root).is_none());
}

#[test]
fn extract_valid_family_and_guard_mutations() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let p_i = ParamSpec::new(int_f.clone());
    let p_a = ParamSpec::new(arr_f.clone());
    let (fid, root, rps) = b
        .begin_function(
            it.intern("wf"),
            &[
                p_a.clone(),
                p_a.clone(),
                p_a.clone(),
                p_i.clone(),
                p_i.clone(),
            ],
            true,
            sp(),
        )
        .expect("fn");
    b.set_entry(fid);
    let (_, c0) = b
        .emit_const(root, ConstVal::Int(Int::from(0)), int_f.clone(), sp())
        .expect("c0");
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("c2");
    // Build valid inner theta (j, cur) -> (j+1 <= hi1, j+1, ArraySet(cur, j, prev[j] + 1))
    let (ib, ips) = b
        .create_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()])
        .expect("ib");
    let (ob, ops) = b
        .create_region(
            RegionKind::ThetaBody,
            &[p_i.clone(), p_a.clone(), p_a.clone(), p_a.clone()],
        )
        .expect("ob");
    let (_, pj_next) = b
        .emit_prim(ib, PrimOp::Add, &[ips[0], c1], int_f.clone(), sp())
        .expect("jn");
    let (cj_nid, cj_v) = b
        .emit_prim(ib, PrimOp::Le, &[pj_next, rps[4]], bool_f.clone(), sp())
        .expect("cj");
    let (_, up_v) = b
        .emit_prim(ib, PrimOp::ArrayGet, &[ops[1], ips[0]], int_f.clone(), sp())
        .expect("up");
    let (_, rhs_v) = b
        .emit_prim(ib, PrimOp::Add, &[up_v, c1], int_f.clone(), sp())
        .expect("rhs");
    let (set_nid, set_v) = b
        .emit_prim(
            ib,
            PrimOp::ArraySet,
            &[ips[1], ips[0], rhs_v],
            arr_f.clone(),
            sp(),
        )
        .expect("set");
    b.set_region_results(ib, &[cj_v, pj_next, set_v])
        .expect("ibr");

    let (_, pi_next) = b
        .emit_prim(ob, PrimOp::Add, &[ops[0], c1], int_f.clone(), sp())
        .expect("in");
    let (ci_nid, ci_v) = b
        .emit_prim(ob, PrimOp::Le, &[pi_next, rps[3]], bool_f.clone(), sp())
        .expect("ci");
    let (c0_nid, c0_set) = b
        .emit_prim(
            ob,
            PrimOp::ArraySet,
            &[ops[2], c0, ops[0]],
            arr_f.clone(),
            sp(),
        )
        .expect("c0s");
    let (_, in_outs) = b
        .emit_theta(ob, ib, &[c1, c0_set], &[int_f.clone(), arr_f.clone()], sp())
        .expect("in_th");
    let (g_nid, last_v) = b
        .emit_prim(
            ob,
            PrimOp::ArrayGet,
            &[in_outs[1], rps[4]],
            int_f.clone(),
            sp(),
        )
        .expect("lg");
    let (p_nid, col_out) = b
        .emit_prim(
            ob,
            PrimOp::ArrayPush,
            &[ops[3], last_v],
            arr_f.clone(),
            sp(),
        )
        .expect("cp");
    b.set_region_results(ob, &[ci_v, pi_next, in_outs[1], ops[1], col_out])
        .expect("obr");

    let (_, o_outs) = b
        .emit_theta(
            root,
            ob,
            &[c1, rps[0], rps[1], rps[2]],
            &[int_f.clone(), arr_f.clone(), arr_f.clone(), arr_f.clone()],
            sp(),
        )
        .expect("out_th");
    // Also add Apply and 2-branch empty-result Gamma inside ob for extract_body lines 210 & 314.
    let (b_app, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("ba");
    let (b_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("be");
    let (_, b_true) = b
        .emit_const(root, ConstVal::Bool(true), bool_f, sp())
        .expect("bt");
    let (_, g_bad_res) = b
        .emit_gamma(
            ob,
            b_true,
            &[],
            &[b_empty, b_app],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gbr");
    let (_, app_out) = b
        .emit_apply(
            ob,
            zed_zir::ApplyTarget::Direct(fid),
            &[rps[0], rps[1], rps[2], rps[3], rps[4]],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ao");
    let (_, bad_div) = b
        .emit_prim(ob, PrimOp::Div, &[ops[0], rps[3]], int_f.clone(), sp())
        .expect("bd");
    b.set_region_results(root, &[o_outs[1]]).expect("rr");
    let mut base = b.finish();
    base.ddg_ranks.push(zed_zir::ValueDdgRank {
        value: o_outs[1],
        version_rank: zed_zir::VersionRank::new(0, 1),
        edge_rank: zed_zir::DdgEdgeRank::Tier3Hyperplane { schedule_id: 1 },
        source: None,
    });
    let opt = analyze_module_opts(&base, &ModuleRcPlan::default(), false);
    assert_eq!(extract_wavefront_2d_families(&base, &opt).len(), 1);

    // Hit extract_body lines 210 (_ => None on Apply), 314 (empty Gamma branch), 263 (non-const Div).
    let mut ob_set = FastHashSet::default();
    ob_set.insert(ob);
    let mut extras = Vec::new();
    let mut bctx = BodyLowerCtx {
        zir: &base,
        opt: &opt,
        obody_regs: &ob_set,
        aliases: &FastHashMap::default(),
        i_val: ops[0],
        j_val: Some(ips[0]),
        prev_row: None,
        cur_row: None,
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let env = FastHashMap::default();
    for v in [app_out[0], g_bad_res[0], bad_div] {
        assert!(bctx.lower_val(v, &env).is_none());
    }

    // Systematically mutate each structural guard in extract.rs lines 260-350.
    let (ip0, op0, op1) = (ips[0], ops[0], ops[1]);
    type ZirMut = Box<dyn Fn(&mut zed_zir::ZirModule)>;
    let mutations: Vec<ZirMut> = vec![
        Box::new(move |m| {
            m.regions.get_mut(ib).unwrap().params.pop();
        }),
        Box::new(move |m| {
            m.regions.get_mut(ib).unwrap().results[1] = ip0;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(cj_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(cj_nid).unwrap().inputs.start as usize;
            m.value_pool[s] = ip0;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(set_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(set_nid).unwrap().inputs.start as usize;
            m.value_pool[s] = ip0;
        }),
        Box::new(move |m| {
            m.regions.get_mut(ob).unwrap().params.pop();
        }),
        Box::new(move |m| {
            m.regions.get_mut(ob).unwrap().results[1] = op0;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(ci_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(ci_nid).unwrap().inputs.start as usize;
            m.value_pool[s] = op0;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(c0_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(c0_nid).unwrap().inputs.start as usize;
            m.value_pool[s + 1] = c2;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(p_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(p_nid).unwrap().inputs.start as usize;
            m.value_pool[s] = op1;
        }),
        Box::new(move |m| {
            m.nodes.get_mut(g_nid).unwrap().kind = zed_zir::NodeKind::Prim(PrimOp::Add);
        }),
        Box::new(move |m| {
            let s = m.nodes.get(g_nid).unwrap().inputs.start as usize;
            m.value_pool[s] = op1;
        }),
    ];
    for mutate in mutations {
        let mut mc = base.clone();
        mutate(&mut mc);
        let oc = analyze_module_opts(&mc, &ModuleRcPlan::default(), false);
        assert!(extract_wavefront_2d_families(&mc, &oc).is_empty());
    }
}
