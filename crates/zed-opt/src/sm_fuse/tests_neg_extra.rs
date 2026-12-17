//! Targeted edge-case & negative-path coverage tests for `sm_fuse`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, PrimOp, RegionId,
    RegionKind, ValueId, ZirType,
};

use super::extract::extract_consumer;
use super::product::{find_inter_proc_candidate, find_intra_proc_candidate, intermediate_escapes};
use super::*;

fn facts() -> (Span, EdgeFact, EdgeFact, ZirType, EdgeFact) {
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    (
        Span::synthetic(),
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        arr_ty.clone(),
        EdgeFact::typed(arr_ty),
    )
}

#[test]
fn covers_consumer_and_product_negative_branches() {
    let mut interner = Interner::new();
    let (sp, i_f, b_f, arr_ty, a_f) = facts();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Bool),
            ],
        )
        .expect("root");
    let fid = b
        .add_function(interner.intern("cons_neg"), root, true, sp)
        .expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, mk) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");

    // Valid producer
    let (pb, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("pb");
    let (_, pa) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pp[1], pp[0]], a_f.clone(), sp)
        .expect("pu");
    let (_, pi2) = b
        .emit_prim(pb, PrimOp::Add, &[pp[0], one], i_f.clone(), sp)
        .expect("pi");
    let (_, pc) = b
        .emit_prim(pb, PrimOp::Lt, &[pi2, rp[0]], b_f.clone(), sp)
        .expect("pc");
    b.set_region_results(pb, &[pc, pi2, pa]).expect("pbr");
    let (_, po) = b
        .emit_theta(root, pb, &[zero, mk], &[i_f.clone(), a_f.clone()], sp)
        .expect("pt");
    let mid = po[1];
    let (_, mlen) = b
        .emit_prim(root, PrimOp::ArrayLen, &[mid], i_f.clone(), sp)
        .expect("len");

    // Value defined AFTER producer (breaks consumer_inits_available_before_producer!)
    let (_, after_prod) = b
        .emit_prim(root, PrimOp::Add, &[po[0], one], i_f.clone(), sp)
        .expect("ap");

    // Consumer 1: init value is `after_prod` -> consumer_inits_available_before_producer false (init)
    let (c1b, c1p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("c1b");
    let (_, e1) = b
        .emit_prim(c1b, PrimOp::ArrayGet, &[mid, c1p[0]], i_f.clone(), sp)
        .expect("g1");
    let (_, s1) = b
        .emit_prim(c1b, PrimOp::Add, &[c1p[1], e1], i_f.clone(), sp)
        .expect("a1");
    let (_, i1) = b
        .emit_prim(c1b, PrimOp::Add, &[c1p[0], one], i_f.clone(), sp)
        .expect("i1");
    let (_, lt1) = b
        .emit_prim(c1b, PrimOp::Lt, &[i1, mlen], b_f.clone(), sp)
        .expect("l1");
    b.set_region_results(c1b, &[lt1, i1, s1]).expect("c1br");
    let (c1_nid, _) = b
        .emit_theta(
            root,
            c1b,
            &[zero, after_prod],
            &[i_f.clone(), i_f.clone()],
            sp,
        )
        .expect("c1t");

    // Consumer 2: reads `after_prod` inside body + has PortCall -> violates_isolation & body-init false
    let (c2b, c2p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("c2b");
    let (_, e2) = b
        .emit_prim(c2b, PrimOp::ArrayGet, &[mid, c2p[0]], i_f.clone(), sp)
        .expect("g2");
    let _ = b
        .emit_port_call(
            c2b,
            interner.intern("q"),
            PortOp::Push,
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("pc2");
    let (_, s2) = b
        .emit_prim(c2b, PrimOp::Add, &[e2, after_prod], i_f.clone(), sp)
        .expect("a2");
    let (_, i2) = b
        .emit_prim(c2b, PrimOp::Add, &[c2p[0], one], i_f.clone(), sp)
        .expect("i2");
    let (_, lt2) = b
        .emit_prim(c2b, PrimOp::Lt, &[i2, mlen], b_f.clone(), sp)
        .expect("l2");
    b.set_region_results(c2b, &[lt2, i2, s2]).expect("c2br");
    let _ = b
        .emit_theta(root, c2b, &[zero, zero], &[i_f.clone(), i_f.clone()], sp)
        .expect("c2t");

    // Consumer 3: non-Add idx update (Sub) & non-zero init & param next -> find_consumer_index_slot None
    let (c3b, c3p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("c3b");
    let (_, sub_i) = b
        .emit_prim(c3b, PrimOp::Sub, &[c3p[1], one], i_f.clone(), sp)
        .expect("sub");
    b.set_region_results(c3b, &[rp[1], c3p[0], sub_i, c3p[2]])
        .expect("c3br");
    let (c3_nid, _) = b
        .emit_theta(
            root,
            c3b,
            &[one, zero, zero],
            &[i_f.clone(), i_f.clone(), i_f.clone()],
            sp,
        )
        .expect("c3t");

    // Consumer 4: invalid use of mid (ArrayPush on mid) -> scan_consumer_uses None
    let (c4b, c4p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c4b");
    let _ = b
        .emit_prim(c4b, PrimOp::ArrayPush, &[mid, c4p[0]], a_f.clone(), sp)
        .expect("badpu");
    let (_, i4) = b
        .emit_prim(c4b, PrimOp::Add, &[c4p[0], one], i_f.clone(), sp)
        .expect("i4");
    let (_, lt4) = b
        .emit_prim(c4b, PrimOp::Lt, &[i4, mlen], b_f.clone(), sp)
        .expect("l4");
    b.set_region_results(c4b, &[lt4, i4]).expect("c4br");
    let (c4_nid, _) = b
        .emit_theta(root, c4b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("c4t");

    // Consumer 5: no ArrayGet at all + ElseHandle with 2 nodes -> scan_consumer_uses None
    let (c5b, c5p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c5b");
    let (ehb, _) = b.create_region(RegionKind::ElseBody, &[]).expect("ehb");
    let (_, t1) = b
        .emit_prim(ehb, PrimOp::Add, &[c5p[0], one], i_f.clone(), sp)
        .expect("t1");
    let (_, t2) = b
        .emit_prim(ehb, PrimOp::Add, &[t1, one], i_f.clone(), sp)
        .expect("t2");
    b.set_region_results(ehb, &[t2]).expect("ehbr");
    let _ = b
        .emit_else_handle(c5b, ehb, &[], None, &[], std::slice::from_ref(&i_f), sp)
        .expect("eh");
    let (_, i5) = b
        .emit_prim(c5b, PrimOp::Add, &[c5p[0], one], i_f.clone(), sp)
        .expect("i5");
    b.set_region_results(c5b, &[rp[1], i5]).expect("c5br");
    let (c5_nid, _) = b
        .emit_theta(root, c5b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("c5t");

    // Consumer 6: unrecognized continuation (Eq instead of Lt) -> parse_consumer_continuation None
    let (c6b, c6p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c6b");
    let _ = b
        .emit_prim(c6b, PrimOp::ArrayGet, &[mid, c6p[0]], i_f.clone(), sp)
        .expect("g6");
    let (_, i6) = b
        .emit_prim(c6b, PrimOp::Add, &[c6p[0], one], i_f.clone(), sp)
        .expect("i6");
    let (_, eq6) = b
        .emit_prim(c6b, PrimOp::Eq, &[i6, mlen], b_f.clone(), sp)
        .expect("eq6");
    b.set_region_results(c6b, &[eq6, i6]).expect("c6br");
    let (c6_nid, _) = b
        .emit_theta(root, c6b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("c6t");

    // Deep chain on mlen (depth > 3 -> feeds_only_allowed false)
    let (_, l1) = b
        .emit_prim(root, PrimOp::Gt, &[mlen, zero], b_f.clone(), sp)
        .expect("d1");
    let (_, l2) = b
        .emit_prim(root, PrimOp::And, &[l1, rp[1]], b_f.clone(), sp)
        .expect("d2");
    let (_, l3) = b
        .emit_prim(root, PrimOp::And, &[l2, rp[1]], b_f.clone(), sp)
        .expect("d3");
    let (_, l4) = b
        .emit_prim(root, PrimOp::And, &[l3, rp[1]], b_f.clone(), sp)
        .expect("d4");
    let (_, _l5) = b
        .emit_prim(root, PrimOp::And, &[l4, rp[1]], b_f.clone(), sp)
        .expect("d5");

    // Callee with PortCall + @cryptosafe callee -> callee_eligible false
    let (pf_r, _) = b.create_region(RegionKind::Function, &[]).expect("pfr");
    let pf_id = b
        .add_function(interner.intern("port_callee"), pf_r, false, sp)
        .expect("pfid");
    let (_, pco) = b
        .emit_port_call(
            pf_r,
            interner.intern("p"),
            PortOp::Push,
            &[],
            std::slice::from_ref(&a_f),
            sp,
        )
        .expect("pco");
    b.set_region_results(pf_r, &[pco[0]]).expect("pfrr");
    let _ = b
        .emit_apply(
            root,
            ApplyTarget::Direct(pf_id),
            &[],
            std::slice::from_ref(&a_f),
            sp,
        )
        .expect("apf");

    let (cf_r, _) = b.create_region(RegionKind::Function, &[]).expect("cfr");
    let cf_id = b
        .add_function(interner.intern("crypto_callee"), cf_r, false, sp)
        .expect("cfid");
    let (_, cmk) = b
        .emit_prim(cf_r, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("cmk");
    b.set_region_results(cf_r, &[cmk]).expect("cfrr");
    let _ = b
        .emit_apply(
            root,
            ApplyTarget::Direct(cf_id),
            &[],
            std::slice::from_ref(&a_f),
            sp,
        )
        .expect("acf");

    // Producer with PortCall inside find_intra_proc_candidate -> hits product.rs L65
    let (pp_b, pp_p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("ppb");
    let _ = b
        .emit_port_call(
            pp_b,
            interner.intern("p2"),
            PortOp::Push,
            &[],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("pcp");
    let (_, pp_a) = b
        .emit_prim(pp_b, PrimOp::ArrayPush, &[pp_p[0], zero], a_f.clone(), sp)
        .expect("ppu");
    b.set_region_results(pp_b, &[rp[1], pp_a]).expect("ppbr");
    let _ = b
        .emit_theta(root, pp_b, &[mk], std::slice::from_ref(&a_f), sp)
        .expect("ppt");

    // Consumer with param cont_val -> hits extract_consumer.rs L122
    let (c7b, c7p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c7b");
    let _ = b
        .emit_prim(c7b, PrimOp::ArrayGet, &[mid, c7p[0]], i_f.clone(), sp)
        .expect("g7");
    let (_, i7) = b
        .emit_prim(c7b, PrimOp::Add, &[c7p[0], one], i_f.clone(), sp)
        .expect("i7");
    b.set_region_results(c7b, &[rp[1], i7]).expect("c7br");
    let (c7_nid, _) = b
        .emit_theta(root, c7b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("c7t");

    // Guarded consumer whose guard_pred is a region param (rp[1]) + early exit -> hits extract_consumer.rs L204
    let (c8b, c8p) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("c8b");
    let _ = b
        .emit_prim(c8b, PrimOp::ArrayGet, &[mid, c8p[0]], i_f.clone(), sp)
        .expect("g8");
    let (_, i8) = b
        .emit_prim(c8b, PrimOp::Add, &[c8p[0], one], i_f.clone(), sp)
        .expect("i8");
    let (_, lt8) = b
        .emit_prim(c8b, PrimOp::Lt, &[i8, mlen], b_f.clone(), sp)
        .expect("l8");
    let (_, and8) = b
        .emit_prim(c8b, PrimOp::And, &[lt8, rp[1]], b_f.clone(), sp)
        .expect("and8");
    b.set_region_results(c8b, &[and8, i8]).expect("c8br");
    let (g8_0, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g80");
    b.set_region_results(g8_0, &[zero]).expect("g80r");
    let (g8_1, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("g81");
    let (_, t8o) = b
        .emit_theta(g8_1, c8b, &[zero], std::slice::from_ref(&i_f), sp)
        .expect("t8");
    b.set_region_results(g8_1, &[t8o[0]]).expect("g81r");
    let (c8_nid, _) = b
        .emit_gamma(
            root,
            rp[1],
            &[],
            &[g8_0, g8_1],
            std::slice::from_ref(&i_f),
            sp,
        )
        .expect("c8g");

    b.set_region_results(root, &[mid, mlen]).expect("rr");

    let mut module = b.finish();
    module.cryptosafe_funcs.push(cf_id);
    assert!(extract_consumer(&module, c3_nid, mid).is_none());
    assert!(extract_consumer(&module, c4_nid, mid).is_none());
    assert!(extract_consumer(&module, c5_nid, mid).is_none());
    assert!(extract_consumer(&module, c6_nid, mid).is_none());
    assert!(extract_consumer(&module, c7_nid, mid).is_none());
    assert!(extract_consumer(&module, c8_nid, mid).is_some());
    let c1 = extract_consumer(&module, c1_nid, mid).expect("c1");
    assert!(intermediate_escapes(&module, fid, mid, &c1));
    assert!(find_intra_proc_candidate(&module, fid, &SmFuseConfig::default()).is_none());
    assert!(
        find_inter_proc_candidate(
            &module,
            fid,
            &SmFuseConfig {
                max_callee_nodes: 0,
                ..SmFuseConfig::default()
            }
        )
        .is_none()
    );
    let _ = (ValueId(0), RegionId(0), arr_ty, i_f);
}

#[test]
fn sm_fuse_guarded_gamma_param_and_inter_rollback_cov() {
    let mut interner = Interner::new();
    let (sp, i_f, b_f, _, _) = facts();
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[
                ParamSpec::typed(None, ZirType::Bool),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("root");
    let _fid = b
        .add_function(interner.intern("guarded_loop"), root, true, sp)
        .expect("fn");
    let (br_zero, bz_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("bz");
    b.set_region_results(br_zero, &[bz_p[0]]).expect("bzr");

    let (br_run, br_p) = b
        .create_region(
            RegionKind::GammaBranch,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("br");
    let (tbody, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("tb");
    let (_, c_false) = b
        .emit_const(tbody, ConstVal::Bool(false), b_f.clone(), sp)
        .expect("f");
    let (_, c_one) = b
        .emit_const(tbody, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, next) = b
        .emit_prim(tbody, PrimOp::Add, &[tp[0], c_one], i_f.clone(), sp)
        .expect("add");
    b.set_region_results(tbody, &[c_false, next]).expect("tbr");
    let (_, theta_outs) = b
        .emit_theta(br_run, tbody, &[br_p[0]], std::slice::from_ref(&i_f), sp)
        .expect("th");
    b.set_region_results(br_run, &[theta_outs[0]]).expect("brr");

    let (g_nid, g_outs) = b
        .emit_gamma(root, rp[0], &[rp[1]], &[br_zero, br_run], &[i_f], sp)
        .expect("gm");
    b.set_region_results(root, &[g_outs[0]]).expect("rr");
    let mut module = b.finish();

    let ul = super::extract::unwrap_loop_node(&module, g_nid);
    assert!(ul.is_some());
    if let Some(u) = ul {
        assert_eq!(u.init_values, vec![rp[1]]);
        assert!(!u.gamma_param_map.is_empty());
    }

    let mut cfg = SmFuseConfig::release();
    cfg.max_module_growth = 0.0;
    let out = fuse_state_machines(&mut module, &interner, &cfg);
    assert_eq!(out.stats.total_fusions(), 0);
}
