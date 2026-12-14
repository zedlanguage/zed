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
    has_no_conflicting_wavefront_plan, is_var_minus_one, is_var_plus_one, match_inner_j_loop,
    unwrap_inner_theta_and_pre,
};
use super::extract_body::BodyLowerCtx;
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
}
