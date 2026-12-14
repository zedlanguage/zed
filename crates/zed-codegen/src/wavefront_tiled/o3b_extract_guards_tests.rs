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
    let p_i = ParamSpec {
        name: it.intern("i"),
        fact: int_f.clone(),
    };
    let p_a = ParamSpec {
        name: it.intern("a"),
        fact: arr_f.clone(),
    };
    let p_s = ParamSpec {
        name: it.intern("s"),
        fact: str_arr.clone(),
    };
    let (_fid, root, fps) = b
        .begin_function(
            it.intern("g"),
            &[p_i.clone(), p_a.clone(), p_s],
            false,
            sp(),
        )
        .unwrap();
    let (_, c1) = b
        .emit_const(root, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .unwrap();
    let (_, c2) = b
        .emit_const(root, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .unwrap();
    let (_, c1_p_i) = b
        .emit_prim(root, PrimOp::Add, &[c1, fps[0]], int_f.clone(), sp())
        .unwrap();
    let (_, mul_v) = b
        .emit_prim(root, PrimOp::Mul, &[fps[0], c1], int_f.clone(), sp())
        .unwrap();
    let (_, bad_unary) = b
        .emit_prim(root, PrimOp::Neg, &[fps[0], c1], int_f.clone(), sp())
        .unwrap();
    let (_, bad_bin) = b
        .emit_prim(root, PrimOp::Add, &[fps[0]], int_f.clone(), sp())
        .unwrap();
    let (_, bad_arr_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[fps[2], fps[0]],
            int_f.clone(),
            sp(),
        )
        .unwrap();
    let (_, bad_idx_get) = b
        .emit_prim(root, PrimOp::ArrayGet, &[fps[1], c2], int_f.clone(), sp())
        .unwrap();
    let (_, arr_in_body) = b
        .emit_prim(root, PrimOp::ArrayMake, &[c1], arr_f.clone(), sp())
        .unwrap();
    let (_, local_get) = b
        .emit_prim(
            root,
            PrimOp::ArrayGet,
            &[arr_in_body, fps[0]],
            int_f.clone(),
            sp(),
        )
        .unwrap();
    // Unwrapped inner Theta (output index 1 -> unwrap_inner_theta_and_pre Theta branch).
    let (tb, tps) = b
        .begin_region(RegionKind::ThetaBody, &[p_i.clone(), p_a.clone()], sp())
        .unwrap();
    let (_, tj1) = b
        .emit_prim(tb, PrimOp::Add, &[c1, tps[0]], int_f.clone(), sp())
        .unwrap();
    let (_, tcond) = b
        .emit_prim(tb, PrimOp::Le, &[tj1, c2], bool_f.clone(), sp())
        .unwrap();
    let (_, tset) = b
        .emit_prim(
            tb,
            PrimOp::ArraySet,
            &[tps[1], tps[0], c1],
            arr_f.clone(),
            sp(),
        )
        .unwrap();
    b.set_region_results(tb, &[tcond, tj1, tset]).unwrap();
    let (_, t_outs) = b
        .emit_theta(
            root,
            tb,
            &[c1, fps[1]],
            &[int_f.clone(), arr_f.clone()],
            sp(),
        )
        .unwrap();
    // 3-branch Gamma -> lower_gamma & unwrap_inner_theta_and_pre arity rejections.
    let (g0, _) = b.begin_region(RegionKind::GammaBranch, &[], sp()).unwrap();
    b.set_region_results(g0, &[c1]).unwrap();
    let (g1, _) = b.begin_region(RegionKind::GammaBranch, &[], sp()).unwrap();
    b.set_region_results(g1, &[c2]).unwrap();
    let (g2, _) = b.begin_region(RegionKind::GammaBranch, &[], sp()).unwrap();
    b.set_region_results(g2, &[c1]).unwrap();
    let (_, g3_out) = b
        .emit_gamma(
            root,
            tcond,
            &[],
            &[g0, g1, g2],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .unwrap();
    // ElseHandle with 2 arms -> try_else_seq_get rejection, plus non-ArrayGet body & 0-result fallback.
    let (eb, eps) = b
        .begin_region(RegionKind::ElseBody, &[p_a, p_i], sp())
        .unwrap();
    let (_, eget) = b
        .emit_prim(eb, PrimOp::ArrayGet, &[eps[0], eps[1]], int_f.clone(), sp())
        .unwrap();
    b.set_region_results(eb, &[eget]).unwrap();
    let (eh1, _) = b.begin_region(RegionKind::ElseHandler, &[], sp()).unwrap();
    b.set_region_results(eh1, &[c1]).unwrap();
    let (eh2, _) = b.begin_region(RegionKind::ElseHandler, &[], sp()).unwrap();
    b.set_region_results(eh2, &[c2]).unwrap();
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
        .unwrap();
    let (eb_bad, _) = b.begin_region(RegionKind::ElseBody, &[], sp()).unwrap();
    b.set_region_results(eb_bad, &[mul_v]).unwrap();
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
        .unwrap();
    b.set_region_results(root, &[c1_p_i]).unwrap();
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
    let rc = ModuleRcPlan { funcs: Vec::new() };
    let opt = analyze_module_opts(&m, &rc, false);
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
    assert!(ctx.lower_val(zed_zir::ValueId(9999), &env).is_none());
    assert!(ctx.lower_val(bad_unary, &env).is_none());
    assert!(ctx.lower_val(bad_bin, &env).is_none());
    assert!(ctx.lower_val(bad_arr_get, &env).is_none());
    assert!(ctx.lower_val(bad_idx_get, &env).is_none());
    assert!(ctx.lower_val(local_get, &env).is_none());
    assert!(ctx.lower_val(g3_out[0], &env).is_none());
    assert!(ctx.lower_val(e2_out[0], &env).is_none());
    assert!(ctx.lower_val(ebad_out[0], &env).is_none());
    assert!(ctx.lower_val(t_outs[1], &env).is_none());
}
