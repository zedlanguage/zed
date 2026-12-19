//! Unit tests for `zed-opt::sm_fuse` (Law M4).

use zed_ds::Id;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::verify_sm_fuse_cert;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, validate_module,
};

use super::*;

fn count_arr_ops(m: &ZirModule) -> usize {
    m.nodes
        .values()
        .filter(|n| {
            matches!(
                n.kind,
                NodeKind::Prim(
                    PrimOp::ArrayMake | PrimOp::ArrayPush | PrimOp::ArrayGet | PrimOp::ArrayLen
                )
            )
        })
        .count()
}

/// Builds an intra-proc producer-consumer ZIR module with configurable:
/// - `two_emit`: emits 2 items (`i` and `i * 2`) per step
/// - `early_exit`: consumer stops when `sum >= limit`
/// - `fallible_prod`: producer includes a `Div` (non-total)
/// - `escape_mid`: returns `mid.len` alongside `sum`
fn build_intra_pipeline(
    interner: &mut Interner,
    two_emit: bool,
    early_exit: bool,
    fallible_prod: bool,
    escape_mid: bool,
) -> (ZirModule, FuncId) {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();
    let (root, rp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("root");
    let n = rp[0];
    let fid = b
        .add_function(interner.intern("pipeline"), root, true, sp)
        .expect("fn");
    let (_, zero) = b
        .emit_const(root, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, one) = b
        .emit_const(root, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, two) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), i_f.clone(), sp)
        .expect("2");
    let (_, limit) = b
        .emit_const(root, ConstVal::Int(Int::from(10)), i_f.clone(), sp)
        .expect("lim");
    let (_, empty) = b
        .emit_prim(root, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");

    // Producer: i in 0..n, pushes i (and optionally i*2)
    let (p_body, pp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("pb");
    let (pi, parr) = (pp[0], pp[1]);
    if fallible_prod {
        let _ = b
            .emit_prim(p_body, PrimOp::Div, &[pi, one], i_f.clone(), sp)
            .expect("div");
    }
    let (_, parr1) = b
        .emit_prim(p_body, PrimOp::ArrayPush, &[parr, pi], a_f.clone(), sp)
        .expect("p1");
    let parr_final = if two_emit {
        let (_, dbl) = b
            .emit_prim(p_body, PrimOp::Mul, &[pi, two], i_f.clone(), sp)
            .expect("mul");
        b.emit_prim(p_body, PrimOp::ArrayPush, &[parr1, dbl], a_f.clone(), sp)
            .expect("p2")
            .1
    } else {
        parr1
    };
    let (_, pi2) = b
        .emit_prim(p_body, PrimOp::Add, &[pi, one], i_f.clone(), sp)
        .expect("inc");
    let (_, pcont) = b
        .emit_prim(p_body, PrimOp::Lt, &[pi2, n], b_f.clone(), sp)
        .expect("lt");
    b.set_region_results(p_body, &[pcont, pi2, parr_final])
        .expect("pres");
    let (_, pouts) = b
        .emit_theta(
            root,
            p_body,
            &[zero, empty],
            &[i_f.clone(), a_f.clone()],
            sp,
        )
        .expect("pt");
    let mid = pouts[1];

    // Consumer: sum items from mid, optionally stopping when sum >= 10
    let (_, mlen) = b
        .emit_prim(root, PrimOp::ArrayLen, &[mid], i_f.clone(), sp)
        .expect("len");
    let (c_body, cp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("cb");
    let (ci, csum) = (cp[0], cp[1]);
    let (_, elem) = b
        .emit_prim(c_body, PrimOp::ArrayGet, &[mid, ci], i_f.clone(), sp)
        .expect("get");
    let (_, csum2) = b
        .emit_prim(c_body, PrimOp::Add, &[csum, elem], i_f.clone(), sp)
        .expect("add");
    let (_, ci2) = b
        .emit_prim(c_body, PrimOp::Add, &[ci, one], i_f.clone(), sp)
        .expect("inc");
    let (_, in_bounds) = b
        .emit_prim(c_body, PrimOp::Lt, &[ci2, mlen], b_f.clone(), sp)
        .expect("lt");
    let ccont = if early_exit {
        let (_, alive) = b
            .emit_prim(c_body, PrimOp::Lt, &[csum2, limit], b_f.clone(), sp)
            .expect("al");
        b.emit_prim(c_body, PrimOp::And, &[in_bounds, alive], b_f.clone(), sp)
            .expect("and")
            .1
    } else {
        in_bounds
    };
    b.set_region_results(c_body, &[ccont, ci2, csum2])
        .expect("cres");
    let (_, couts) = b
        .emit_theta(root, c_body, &[zero, zero], &[i_f.clone(), i_f.clone()], sp)
        .expect("ct");
    let res = if escape_mid {
        b.emit_prim(root, PrimOp::Add, &[couts[1], mlen], i_f, sp)
            .expect("esc")
            .1
    } else {
        couts[1]
    };
    b.set_region_results(root, &[res]).expect("rres");
    (b.finish(), fid)
}

fn build_inter_proc_pipeline(interner: &mut Interner) -> ZirModule {
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let a_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();

    // Producer function: produce(n) -> Array<Int>
    let (pr, pp0) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pr");
    let p_fid = b
        .add_function(interner.intern("produce"), pr, false, sp)
        .expect("pf");
    let (_, p0) = b
        .emit_const(pr, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, p1) = b
        .emit_const(pr, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, pempty) = b
        .emit_prim(pr, PrimOp::ArrayMake, &[], a_f.clone(), sp)
        .expect("mk");
    let (pb, pbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, arr_ty.clone()),
            ],
        )
        .expect("pb");
    let (_, pa2) = b
        .emit_prim(pb, PrimOp::ArrayPush, &[pbp[1], pbp[0]], a_f.clone(), sp)
        .expect("push");
    let (_, pi2) = b
        .emit_prim(pb, PrimOp::Add, &[pbp[0], p1], i_f.clone(), sp)
        .expect("inc");
    let (_, pc) = b
        .emit_prim(pb, PrimOp::Lt, &[pi2, pp0[0]], b_f.clone(), sp)
        .expect("lt");
    b.set_region_results(pb, &[pc, pi2, pa2]).expect("pbr");
    let (_, po) = b
        .emit_theta(pr, pb, &[p0, pempty], &[i_f.clone(), a_f.clone()], sp)
        .expect("pt");
    b.set_region_results(pr, &[po[1]]).expect("prr");

    // Consumer function: consume(xs) -> Int
    let (cr, cp0) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, arr_ty.clone())],
        )
        .expect("cr");
    let c_fid = b
        .add_function(interner.intern("consume"), cr, false, sp)
        .expect("cf");
    let (_, c0) = b
        .emit_const(cr, ConstVal::Int(Int::zero()), i_f.clone(), sp)
        .expect("0");
    let (_, c1) = b
        .emit_const(cr, ConstVal::Int(Int::one()), i_f.clone(), sp)
        .expect("1");
    let (_, clen) = b
        .emit_prim(cr, PrimOp::ArrayLen, &[cp0[0]], i_f.clone(), sp)
        .expect("len");
    let (cb, cbp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::typed(None, ZirType::Int),
                ParamSpec::typed(None, ZirType::Int),
            ],
        )
        .expect("cb");
    let (_, elem) = b
        .emit_prim(cb, PrimOp::ArrayGet, &[cp0[0], cbp[0]], i_f.clone(), sp)
        .expect("get");
    let (_, sum2) = b
        .emit_prim(cb, PrimOp::Add, &[cbp[1], elem], i_f.clone(), sp)
        .expect("add");
    let (_, ci2) = b
        .emit_prim(cb, PrimOp::Add, &[cbp[0], c1], i_f.clone(), sp)
        .expect("inc");
    let (_, cc) = b
        .emit_prim(cb, PrimOp::Lt, &[ci2, clen], b_f, sp)
        .expect("lt");
    b.set_region_results(cb, &[cc, ci2, sum2]).expect("cbr");
    let (_, co) = b
        .emit_theta(cr, cb, &[c0, c0], &[i_f.clone(), i_f.clone()], sp)
        .expect("ct");
    b.set_region_results(cr, &[co[1]]).expect("crr");

    // Entry: main(n) = consume(produce(n))
    let (mr, mp0) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("mr");
    let _ = b
        .add_function(interner.intern("main"), mr, true, sp)
        .expect("mf");
    let (_, mid) = b
        .emit_apply(mr, ApplyTarget::Direct(p_fid), &[mp0[0]], &[a_f], sp)
        .expect("callp");
    let (_, ans) = b
        .emit_apply(mr, ApplyTarget::Direct(c_fid), &[mid[0]], &[i_f], sp)
        .expect("callc");
    b.set_region_results(mr, &[ans[0]]).expect("mrr");
    b.finish()
}

#[test]
fn fuses_intra_proc_single_and_multi_emission_with_parity() {
    let mut interner = Interner::new();
    for two_emit in [false, true] {
        let (pre, _) = build_intra_pipeline(&mut interner, two_emit, false, false, false);
        let mut post = pre.clone();
        let res = fuse_state_machines(&mut post, &interner, &SmFuseConfig::release());
        assert_eq!(res.stats.intra_proc_fusions, 1);
        assert_eq!(res.certs.len(), 1);
        validate_module(&post).expect("valid post");
        verify_sm_fuse_cert(&pre, &post, &res.certs[0], &interner).expect("cert ok");
        assert_eq!(count_arr_ops(&post), 0, "two_emit={two_emit}");
    }
}

#[test]
fn fuses_early_exit_short_circuit_when_total_and_drains_when_fallible() {
    let mut interner = Interner::new();
    // Total producer + early exit -> short_circuit = true
    let (pre_tot, _) = build_intra_pipeline(&mut interner, false, true, false, false);
    let mut post_tot = pre_tot.clone();
    let res_tot = fuse_state_machines(&mut post_tot, &interner, &SmFuseConfig::release());
    assert_eq!(res_tot.stats.intra_proc_fusions, 1);
    assert_eq!(res_tot.stats.early_exit_short_circuits, 1);
    assert!(res_tot.certs[0].early_exit_short_circuit);
    assert!(res_tot.certs[0].producer_proved_total);
    verify_sm_fuse_cert(&pre_tot, &post_tot, &res_tot.certs[0], &interner).expect("cert tot");
    assert_eq!(count_arr_ops(&post_tot), 0);

    // Fallible producer (Div) + early exit -> short_circuit = false (drain preserves failures!)
    let (pre_fall, _) = build_intra_pipeline(&mut interner, false, true, true, false);
    let mut post_fall = pre_fall.clone();
    let res_fall = fuse_state_machines(&mut post_fall, &interner, &SmFuseConfig::release());
    assert_eq!(res_fall.stats.intra_proc_fusions, 1);
    assert_eq!(res_fall.stats.early_exit_short_circuits, 0);
    assert!(!res_fall.certs[0].early_exit_short_circuit);
    assert!(!res_fall.certs[0].producer_proved_total);
    verify_sm_fuse_cert(&pre_fall, &post_fall, &res_fall.certs[0], &interner).expect("cert fall");
    assert_eq!(count_arr_ops(&post_fall), 0);
}

#[test]
fn fuses_inter_proc_consume_of_produce_with_parity() {
    let mut interner = Interner::new();
    let pre = build_inter_proc_pipeline(&mut interner);
    let mut post = pre.clone();
    let res = fuse_state_machines(&mut post, &interner, &SmFuseConfig::release());
    assert_eq!(res.stats.inter_proc_fusions, 1, "stats={:?}", res.stats);
    let mut tight_post = pre.clone();
    let mut tight_cfg = SmFuseConfig::release();
    tight_cfg.max_module_growth = 0.0;
    let tight_res = fuse_state_machines(&mut tight_post, &interner, &tight_cfg);
    assert_eq!(tight_res.stats.total_fusions(), 0);
    assert!(tight_res.stats.rollbacks >= 1);
    let mut state_cap_post = pre.clone();
    let mut state_cap_cfg = SmFuseConfig::release();
    state_cap_cfg.max_product_state_vars = 0;
    let state_cap_res = fuse_state_machines(&mut state_cap_post, &interner, &state_cap_cfg);
    assert_eq!(state_cap_res.stats.total_fusions(), 0);
    assert!(state_cap_res.stats.rollbacks >= 1);
    assert_eq!(res.stats.total_fusions(), 1);
    assert_eq!(res.certs.len(), 1);
    validate_module(&post).expect("valid");
    // Entry function should have zero array ops after inter-proc fusion.
    let main_body = post.funcs.get(FuncId::from_u32(2)).expect("main").body;
    assert!(
        !post
            .regions
            .get(main_body)
            .expect("r")
            .nodes
            .iter()
            .any(|&nid| matches!(
                post.nodes.get(nid).map(|n| n.kind),
                Some(NodeKind::Prim(PrimOp::ArrayMake | PrimOp::ArrayPush))
            ))
    );
}

#[test]
fn respects_disabled_budgets_escape_and_isolation_negative_controls() {
    let mut interner = Interner::new();
    // Disabled config
    let (pre, fid) = build_intra_pipeline(&mut interner, false, false, false, false);
    let mut disabled = pre.clone();
    let r_dis = fuse_state_machines(&mut disabled, &interner, &SmFuseConfig::disabled());
    assert_eq!(r_dis.stats.total_fusions(), 0);

    // Budget cap (max_product_state_vars = 1 < 2 needed)
    let mut capped = pre.clone();
    let mut cfg_cap = SmFuseConfig::release();
    cfg_cap.max_product_state_vars = 1;
    let r_cap = fuse_state_machines(&mut capped, &interner, &cfg_cap);
    assert_eq!(r_cap.stats.total_fusions(), 0);

    // Escaping intermediate collection
    let (pre_esc, _) = build_intra_pipeline(&mut interner, false, false, false, true);
    let mut post_esc = pre_esc.clone();
    let r_esc = fuse_state_machines(&mut post_esc, &interner, &SmFuseConfig::release());
    assert_eq!(r_esc.stats.total_fusions(), 0);

    // @cryptosafe isolation
    let mut crypto = pre.clone();
    crypto.cryptosafe_funcs.push(fid);
    let r_cry = fuse_state_machines(&mut crypto, &interner, &SmFuseConfig::release());
    assert_eq!(r_cry.stats.total_fusions(), 0);

    // @memoized isolation
    let mut memo = pre;
    memo.memoized_funcs.push(fid);
    let r_mem = fuse_state_machines(&mut memo, &interner, &SmFuseConfig::release());
    assert_eq!(r_mem.stats.total_fusions(), 0);
}

#[test]
fn covers_default_config_and_growth_rollback() {
    let def = SmFuseConfig::default();
    assert!(def.enabled);
    assert_eq!(
        def.max_product_state_vars,
        SmFuseConfig::release().max_product_state_vars
    );

    // Tight growth budget (1.0) forces rollback on a valid candidate without corrupting ZIR.
    let mut interner = Interner::new();
    let (mut m, _) = build_intra_pipeline(&mut interner, true, false, false, false);
    let before = m.clone();
    let tight = SmFuseConfig {
        max_module_growth: 0.1,
        ..SmFuseConfig::release()
    };
    let res = fuse_state_machines(&mut m, &interner, &tight);
    assert_eq!(res.stats.total_fusions(), 0);
    assert!(res.stats.rollbacks >= 1);
    assert_eq!(m.nodes.len(), before.nodes.len());
}

#[test]
fn skips_inter_proc_clone_when_callees_lack_theta_loops() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let i_f = EdgeFact::typed(ZirType::Int);
    let arr_ty = ZirType::Array(Box::new(ZirType::Int));
    let arr_f = EdgeFact::typed(arr_ty.clone());
    let mut b = ModuleBuilder::new();

    // Non-loop producer: make_one(x) -> [x]
    let (pr, pp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("pr");
    let (_, a0) = b
        .emit_prim(pr, PrimOp::ArrayMake, &[], arr_f.clone(), sp)
        .expect("a0");
    let (_, a1) = b
        .emit_prim(pr, PrimOp::ArrayPush, &[a0, pp[0]], arr_f.clone(), sp)
        .expect("a1");
    b.set_region_results(pr, &[a1]).expect("pr_r");
    let prod_fn = b
        .add_function(interner.intern("make_one"), pr, false, sp)
        .expect("pf");

    // Non-loop consumer: get_len(arr) -> arr.len
    let (cr, cp) = b
        .create_region(RegionKind::Function, &[ParamSpec::typed(None, arr_ty)])
        .expect("cr");
    let (_, ln) = b
        .emit_prim(cr, PrimOp::ArrayLen, &[cp[0]], i_f.clone(), sp)
        .expect("ln");
    b.set_region_results(cr, &[ln]).expect("cr_r");
    let cons_fn = b
        .add_function(interner.intern("get_len"), cr, false, sp)
        .expect("cf");

    // Caller: get_len(make_one(x)) — matches find_inter_proc_candidate but lacks Theta loops
    let (mr, mp) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::typed(None, ZirType::Int)],
        )
        .expect("mr");
    let (_, p_out) = b
        .emit_apply(mr, ApplyTarget::Direct(prod_fn), &[mp[0]], &[arr_f], sp)
        .expect("pcall");
    let (_, c_out) = b
        .emit_apply(mr, ApplyTarget::Direct(cons_fn), &[p_out[0]], &[i_f], sp)
        .expect("ccall");
    b.set_region_results(mr, &[c_out[0]]).expect("mr_r");
    let _main = b
        .add_function(interner.intern("main"), mr, true, sp)
        .expect("mf");

    let mut m = b.finish();
    let res = fuse_state_machines(&mut m, &interner, &SmFuseConfig::release());
    assert_eq!(res.stats.total_fusions(), 0);
    assert_eq!(
        res.stats.rollbacks, 0,
        "must reject without speculative clone/rollback"
    );
}
