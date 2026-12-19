//! Targeted Wave O33 unit tests exercising `extract_norm` edge branches (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirType};

use super::{
    collect_passthrough_aliases, eval_const_int, is_var_minus_one_aliased,
    match_inner_j_loop_aliased, match_zero_based_gamma_split, resolve_alias, strip_sub_zero,
    unwrap_inner_theta_aliased, wrap_row0_origin_override,
};
use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest,
};
use crate::wavefront_tiled::extract::{const_bool, const_int, prim_node};
use crate::wavefront_tiled::unswitch::{
    WavefrontTileRegion, classify_tile_region_in_grid, plan_wavefront_tile_regions_2d,
};
use zed_hash::Digest;

#[test]
fn o33_extract_norm_const_fold_alias_and_guards() {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let p_spec = ParamSpec::new(int_f.clone());
    let (_, r, fps) = b
        .begin_function(it.intern("o33_norm"), &[p_spec.clone(), p_spec], false, sp)
        .expect("fn");
    let (p_i, p_j) = (fps[0], fps[1]);
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0i64)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), int_f.clone(), sp)
        .expect("c1");
    let (_, cm1) = b
        .emit_const(r, ConstVal::Int(Int::from(-1i64)), int_f.clone(), sp)
        .expect("cm1");
    let (_, c2) = b
        .emit_const(r, ConstVal::Int(Int::from(2i64)), int_f.clone(), sp)
        .expect("c2");
    let (_, add_c) = b
        .emit_prim(r, PrimOp::Add, &[c1, c2], int_f.clone(), sp)
        .expect("add");
    let (_, sub_c) = b
        .emit_prim(r, PrimOp::Sub, &[c2, c1], int_f.clone(), sp)
        .expect("sub");
    let (_, mul_c) = b
        .emit_prim(r, PrimOp::Mul, &[c1, c1], int_f.clone(), sp)
        .expect("mul");
    let (_, div_c) = b
        .emit_prim(r, PrimOp::Div, &[c2, c1], int_f.clone(), sp)
        .expect("div");
    let (_, unary_c) = b
        .emit_prim(r, PrimOp::Neg, &[c1], int_f.clone(), sp)
        .expect("neg");
    let (_, sub0) = b
        .emit_prim(r, PrimOp::Sub, &[p_i, c0], int_f.clone(), sp)
        .expect("sub0");
    let (_, add0_r) = b
        .emit_prim(r, PrimOp::Add, &[p_i, c0], int_f.clone(), sp)
        .expect("add0r");
    let (_, add0_l) = b
        .emit_prim(r, PrimOp::Add, &[c0, p_i], int_f.clone(), sp)
        .expect("add0l");
    let (_, neg_i) = b
        .emit_prim(r, PrimOp::Neg, &[p_i], int_f.clone(), sp)
        .expect("negi");
    let (_, sub_mul) = b
        .emit_prim(r, PrimOp::Sub, &[sub0, mul_c], int_f.clone(), sp)
        .expect("submul");
    let (_, add_m1_r) = b
        .emit_prim(r, PrimOp::Add, &[sub0, cm1], int_f.clone(), sp)
        .expect("addm1r");
    let (_, add_m1_l) = b
        .emit_prim(r, PrimOp::Add, &[cm1, sub0], int_f.clone(), sp)
        .expect("addm1l");
    let (_, mul_i) = b
        .emit_prim(r, PrimOp::Mul, &[p_i, c1], int_f.clone(), sp)
        .expect("muli");
    b.set_region_results(r, &[mul_i]).expect("end");
    let m = b.finish();

    let mut aliases = FastHashMap::default();
    aliases.insert(ValueId(900), p_i);
    aliases.insert(ValueId(901), ValueId(900));
    assert_eq!(resolve_alias(&aliases, ValueId(901)), p_i);

    assert_eq!(eval_const_int(&m, &aliases, add_c, 4), Some(3));
    assert_eq!(eval_const_int(&m, &aliases, sub_c, 4), Some(1));
    assert_eq!(eval_const_int(&m, &aliases, mul_c, 4), Some(1));
    assert_eq!(eval_const_int(&m, &aliases, add_c, 0), None);
    assert_eq!(eval_const_int(&m, &aliases, div_c, 4), None);
    assert_eq!(eval_const_int(&m, &aliases, unary_c, 4), None);
    assert_eq!(eval_const_int(&m, &aliases, add0_r, 4), None);
    assert_eq!(eval_const_int(&m, &aliases, add0_l, 4), None);

    assert!(!collect_passthrough_aliases(
        &[c0],
        &[p_i, p_j],
        &[c0, p_i],
        0,
        &mut aliases
    ));
    assert!(!collect_passthrough_aliases(
        &[c0, c1],
        &[p_i, p_j],
        &[c0, p_i, c1],
        1,
        &mut aliases
    ));
    assert!(collect_passthrough_aliases(
        &[c0, c1],
        &[p_i, p_j],
        &[c0, p_i, p_j],
        1,
        &mut aliases
    ));
    assert_eq!(resolve_alias(&aliases, p_j), c1);

    assert_eq!(strip_sub_zero(&m, &aliases, sub0), p_i);
    assert_eq!(strip_sub_zero(&m, &aliases, add0_r), p_i);
    assert_eq!(strip_sub_zero(&m, &aliases, add0_l), p_i);
    assert_eq!(strip_sub_zero(&m, &aliases, neg_i), neg_i);

    assert!(is_var_minus_one_aliased(&m, &aliases, sub_mul, p_i));
    assert!(is_var_minus_one_aliased(&m, &aliases, add_m1_r, p_i));
    assert!(is_var_minus_one_aliased(&m, &aliases, add_m1_l, p_i));
    assert!(!is_var_minus_one_aliased(&m, &aliases, neg_i, p_i));
    assert!(!is_var_minus_one_aliased(&m, &aliases, mul_i, p_i));
    assert!(!is_var_minus_one_aliased(&m, &aliases, p_i, p_i));

    assert!(unwrap_inner_theta_aliased(&m, p_i, &mut aliases).is_none());
    assert!(unwrap_inner_theta_aliased(&m, add_c, &mut aliases).is_none());
    assert!(match_inner_j_loop_aliased(&m, add_c, 0, &mut aliases).is_none());
    assert!(match_zero_based_gamma_split(&m, &mut aliases, p_i, p_i, p_j).is_none());
    assert!(match_zero_based_gamma_split(&m, &mut aliases, add_c, p_i, p_j).is_none());
    assert!(const_int(&m, ValueId(99999)).is_none());
    assert!(const_bool(&m, ValueId(99999)).is_none());
    assert!(prim_node(&m, ValueId(99999)).is_none());
    assert!(unwrap_inner_theta_aliased(&m, ValueId(99999), &mut aliases).is_none());
    assert!(match_zero_based_gamma_split(&m, &mut aliases, ValueId(99999), p_i, p_j).is_none());
}

#[test]
fn o33_extract_norm_gamma_and_inner_theta_guards() {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let p_spec = ParamSpec::new(int_f.clone());
    let (_, r, fps) = b
        .begin_function(
            it.intern("o33_gamma"),
            &[p_spec.clone(), p_spec.clone(), p_spec],
            false,
            sp,
        )
        .expect("fn");
    let (p_i, p_j, p_extra) = (fps[0], fps[1], fps[2]);
    let (_, c0) = b
        .emit_const(r, ConstVal::Int(Int::from(0i64)), int_f.clone(), sp)
        .expect("c0");
    let (_, c1) = b
        .emit_const(r, ConstVal::Int(Int::from(1i64)), int_f.clone(), sp)
        .expect("c1");
    let (_, eq_rev_i) = b
        .emit_prim(r, PrimOp::Eq, &[c0, p_i], bool_f.clone(), sp)
        .expect("eqi");
    let (_, eq_rev_j) = b
        .emit_prim(r, PrimOp::Eq, &[c0, p_j], bool_f.clone(), sp)
        .expect("eqj");
    let (_, lt_i) = b
        .emit_prim(r, PrimOp::Lt, &[p_i, c0], bool_f.clone(), sp)
        .expect("lti");

    let (gf_bad, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gr");
    b.set_region_results(gf_bad, &[c0]).expect("gf");
    let (gt_bad, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gr");
    b.set_region_results(gt_bad, &[c1]).expect("gt");
    let (_, g_bad_cond) = b
        .emit_gamma(
            r,
            lt_i,
            &[],
            &[gf_bad, gt_bad],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gb");

    let (gf_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gr");
    b.set_region_results(gf_empty, &[]).expect("gfe");
    let (gt_empty, _) = b.create_region(RegionKind::GammaBranch, &[]).expect("gr");
    b.set_region_results(gt_empty, &[]).expect("gte");
    let (_, g_bad_res) = b
        .emit_gamma(
            r,
            eq_rev_i,
            &[],
            &[gf_empty, gt_empty],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gr");

    let (gf_j, gfj_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gr");
    b.set_region_results(gf_j, &[gfj_p[0]]).expect("gfj");
    let (gt_j, gtj_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gr");
    b.set_region_results(gt_j, &[gtj_p[0]]).expect("gtj");
    let (_, g_inner) = b
        .emit_gamma(
            r,
            eq_rev_j,
            &[p_extra],
            &[gf_j, gt_j],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("gi");

    let (gf_i, gfi_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gr");
    b.set_region_results(gf_i, &[g_inner[0]]).expect("gfi");
    let (gt_i, gti_p) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gr");
    b.set_region_results(gt_i, &[gti_p[0]]).expect("gti");
    let (_, g_outer) = b
        .emit_gamma(
            r,
            eq_rev_i,
            &[p_extra],
            &[gf_i, gt_i],
            std::slice::from_ref(&int_f),
            sp,
        )
        .expect("go");
    let _ = gfi_p;

    let (t_body, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        )
        .expect("tb");
    b.set_region_results(t_body, &[lt_i, tp[0], tp[1]])
        .expect("tb");
    let (_, t_bad) = b
        .emit_theta(
            r,
            t_body,
            &[c1, p_extra],
            &[int_f.clone(), int_f.clone()],
            sp,
        )
        .expect("th");

    b.set_region_results(r, &[g_outer[0]]).expect("end");
    let m = b.finish();
    let mut aliases = FastHashMap::default();
    assert!(match_zero_based_gamma_split(&m, &mut aliases, g_bad_cond[0], p_i, p_j).is_none());
    assert!(match_zero_based_gamma_split(&m, &mut aliases, g_bad_res[0], p_i, p_j).is_none());
    assert!(match_zero_based_gamma_split(&m, &mut aliases, g_outer[0], p_i, p_j).is_some());
    let mut m_no_inner = m.clone();
    m_no_inner.regions.get_mut(gf_i).unwrap().results[0] = c0;
    assert!(
        match_zero_based_gamma_split(&m_no_inner, &mut aliases, g_outer[0], p_i, p_j).is_none()
    );
    let mut m_bad_eq = m.clone();
    if let zed_zir::ValueOrigin::NodeOutput { node, .. } =
        m_bad_eq.values.get(eq_rev_i).unwrap().origin
    {
        m_bad_eq.nodes.get_mut(node).unwrap().inputs = zed_zir::IdSpan::EMPTY;
    }
    assert!(match_zero_based_gamma_split(&m_bad_eq, &mut aliases, g_outer[0], p_i, p_j).is_none());
    assert!(match_inner_j_loop_aliased(&m, t_bad[1], 0, &mut aliases).is_none());
    assert!(match_inner_j_loop_aliased(&m, t_bad[1], 1, &mut aliases).is_none());
}

#[test]
fn o33_unswitch_regions_and_transposed_gamma_origin_override()
-> Result<(), Box<dyn std::error::Error>> {
    let regs = plan_wavefront_tile_regions_2d(64, 48, 1, 1, 1, 1);
    assert_eq!(
        classify_tile_region_in_grid(1, 32, 1, 32, &regs),
        WavefrontTileRegion::Interior
    );
    assert_eq!(
        classify_tile_region_in_grid(0, 32, 1, 32, &regs),
        WavefrontTileRegion::Border
    );
    assert_eq!(
        classify_tile_region_in_grid(1, 64, 1, 32, &regs),
        WavefrontTileRegion::Border
    );
    assert_eq!(
        classify_tile_region_in_grid(4, 4, 4, 8, &regs),
        WavefrontTileRegion::Border
    );

    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let (int_f, bool_f) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
    );
    let ps = ParamSpec::new(int_f.clone());
    let (_, r, fps) = b.begin_function(it.intern("o33_j_outer"), &[ps.clone(), ps], false, sp)?;
    let (p_i, p_j) = (fps[0], fps[1]);
    let (_, c0) = b.emit_const(r, ConstVal::Int(Int::from(0i64)), int_f.clone(), sp)?;
    let (_, c7) = b.emit_const(r, ConstVal::Int(Int::from(7i64)), int_f.clone(), sp)?;
    let (_, eq_i) = b.emit_prim(r, PrimOp::Eq, &[p_i, c0], bool_f.clone(), sp)?;
    let (_, eq_j) = b.emit_prim(r, PrimOp::Eq, &[p_j, c0], bool_f, sp)?;
    let (gi_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.set_region_results(gi_f, &[p_j]);
    let (gi_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.set_region_results(gi_t, &[c7]);
    let (_, inner) = b.emit_gamma(
        r,
        eq_i,
        &[],
        &[gi_f, gi_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let (gj_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.set_region_results(gj_f, &[inner[0]]);
    let (gj_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let _ = b.set_region_results(gj_t, &[p_i]);
    let (_, outer) = b.emit_gamma(
        r,
        eq_j,
        &[],
        &[gj_f, gj_t],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    let _ = b.set_region_results(r, &[outer[0]]);
    let m = b.finish();
    let mut aliases = FastHashMap::default();
    let split = match_zero_based_gamma_split(&m, &mut aliases, outer[0], p_i, p_j);
    assert_eq!(split, Some((c7, p_i, p_j, true)));

    let row0_insts = vec![BodyInst::Param(0)];
    let row0 = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 1,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            1,
            &row0_insts,
            0,
            false,
            Digest::ZERO,
        ),
        insts: row0_insts,
        result_slot: 0,
        has_guard_fail: false,
        module_alpha_digest: Digest::ZERO,
    };
    let col0_insts = vec![
        BodyInst::Param(0),
        BodyInst::ConstInt(1),
        BodyInst::Un(BodyUnOp::Neg, 1),
        BodyInst::Bin(BodyBinOp::Add, 0, 2),
        BodyInst::ConstBool(false),
        BodyInst::GuardFail {
            cond: 4,
            fail_on_true: true,
            atom_id: 1,
        },
        BodyInst::Select {
            cond: 4,
            then_val: 1,
            else_val: 3,
        },
    ];
    let col0 = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count: 1,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            1,
            &col0_insts,
            6,
            true,
            Digest::ZERO,
        ),
        insts: col0_insts,
        result_slot: 6,
        has_guard_fail: true,
        module_alpha_digest: Digest::ZERO,
    };
    let wrapped = wrap_row0_origin_override(row0, &col0);
    assert!(wrapped.has_guard_fail);
    assert!(wrapped.insts.len() > col0.insts.len());
    Ok(())
}
