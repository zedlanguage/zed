//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on
//! `wavefront_tiled/extract_body.rs` and `wavefront_tiled/extract.rs`.

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType,
};

use super::extract::{
    const_bool, const_int, extract_wavefront_2d_families, is_array_of_int, is_var_minus_one,
};
use super::extract_body::BodyLowerCtx;
use crate::proof_opts::analyze_module_opts;

fn sp() -> Span {
    Span::synthetic()
}

#[test]
fn extract_body_covers_all_ops_else_seq_gamma_extras_and_dp_taint() {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let bytes_f = EdgeFact::typed(ZirType::Bytes);
    let str_f = EdgeFact::typed(ZirType::Str);
    let atom_f = EdgeFact::typed(ZirType::Atom(None));

    let mut fn_params = vec![
        ParamSpec::new(arr_f.clone()),   // 0: a_arr
        ParamSpec::new(bytes_f.clone()), // 1: b_bytes
        ParamSpec::new(arr_f.clone()),   // 2: alt_arr (conflict test)
        ParamSpec::new(str_f.clone()),   // 3: bad_extra (non-int/bool)
    ];
    for _ in 0..17 {
        fn_params.push(ParamSpec::new(int_f.clone()));
    }
    let (fid, rid, fps) = b
        .begin_function(it.intern("wf_body_cov"), &fn_params, true, sp())
        .expect("fn");
    b.set_entry(fid);
    let (_, c1) = b
        .emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp())
        .expect("c1");
    let (_, c_neg1) = b
        .emit_const(rid, ConstVal::Int(Int::from(-1)), int_f.clone(), sp())
        .expect("cn1");
    let (_, c2) = b
        .emit_const(rid, ConstVal::Int(Int::from(2)), int_f.clone(), sp())
        .expect("c2");
    let (_, c_big) = b
        .emit_const(
            rid,
            ConstVal::Int(Int::from(2_000_000)),
            int_f.clone(),
            sp(),
        )
        .expect("cbig");
    let (_, c_true) = b
        .emit_const(rid, ConstVal::Bool(true), bool_f.clone(), sp())
        .expect("ct");
    let (_, c_str) = b
        .emit_const(rid, ConstVal::Str("x".into()), str_f, sp())
        .expect("cs");

    let (body, bps) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(int_f.clone()), // 0: i
                ParamSpec::new(int_f.clone()), // 1: j
                ParamSpec::new(arr_f.clone()), // 2: prev_row
                ParamSpec::new(arr_f.clone()), // 3: cur_row
            ],
        )
        .expect("body");
    let (pi, pj, prev_r, cur_r) = (bps[0], bps[1], bps[2], bps[3]);
    let (_, im1_sub) = b
        .emit_prim(body, PrimOp::Sub, &[pi, c1], int_f.clone(), sp())
        .expect("im1");
    let (_, im1_add_r) = b
        .emit_prim(body, PrimOp::Add, &[pi, c_neg1], int_f.clone(), sp())
        .expect("im1r");
    let (_, im1_add_l) = b
        .emit_prim(body, PrimOp::Add, &[c_neg1, pi], int_f.clone(), sp())
        .expect("im1l");
    let (_, jm1) = b
        .emit_prim(body, PrimOp::Sub, &[pj, c1], int_f.clone(), sp())
        .expect("jm1");

    // Prev/cur row DP reads (up, left, diag)
    let (_, v_up) = b
        .emit_prim(body, PrimOp::ArrayGet, &[prev_r, pj], int_f.clone(), sp())
        .expect("up");
    let (_, v_left) = b
        .emit_prim(body, PrimOp::ArrayGet, &[cur_r, jm1], int_f.clone(), sp())
        .expect("left");
    let (_, v_diag) = b
        .emit_prim(body, PrimOp::ArrayGet, &[prev_r, jm1], int_f.clone(), sp())
        .expect("diag");
    // Direct sequence reads (a[i-1], b[j-1], repeated match, conflicting seq)
    let (_, a_get1) = b
        .emit_prim(
            body,
            PrimOp::ArrayGet,
            &[fps[0], im1_sub],
            int_f.clone(),
            sp(),
        )
        .expect("ag1");
    let (_, a_get2) = b
        .emit_prim(
            body,
            PrimOp::ArrayGet,
            &[fps[0], im1_sub],
            int_f.clone(),
            sp(),
        )
        .expect("ag2");
    let (_, a_conflict) = b
        .emit_prim(
            body,
            PrimOp::ArrayGet,
            &[fps[2], im1_sub],
            int_f.clone(),
            sp(),
        )
        .expect("aconf");
    let (_, b_get1) = b
        .emit_prim(body, PrimOp::BytesGet, &[fps[1], jm1], int_f.clone(), sp())
        .expect("bg1");
    let (_, b_get2) = b
        .emit_prim(body, PrimOp::BytesGet, &[fps[1], jm1], int_f.clone(), sp())
        .expect("bg2");

    // ElseHandle seq get with named arm AND with default_arm
    let (eb1, ebp1) = b
        .create_region(
            RegionKind::ElseBody,
            &[ParamSpec::new(arr_f.clone()), ParamSpec::new(int_f.clone())],
        )
        .expect("eb1");
    let (_, eg1) = b
        .emit_prim(
            eb1,
            PrimOp::ArrayGet,
            &[ebp1[0], ebp1[1]],
            int_f.clone(),
            sp(),
        )
        .expect("eg1");
    b.set_region_results(eb1, &[eg1]).expect("eb1r");
    let (eh1, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f.clone())])
        .expect("eh1");
    b.set_region_results(eh1, &[c2]).expect("eh1r");
    let (_, else_named) = b
        .emit_else_handle(
            body,
            eb1,
            &[ElseArm {
                atom: it.intern("outOfBounds"),
                handler: eh1,
            }],
            None,
            &[fps[0], im1_sub],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("en");

    let (eb2, ebp2) = b
        .create_region(
            RegionKind::ElseBody,
            &[
                ParamSpec::new(bytes_f.clone()),
                ParamSpec::new(int_f.clone()),
            ],
        )
        .expect("eb2");
    let (_, eg2) = b
        .emit_prim(
            eb2,
            PrimOp::BytesGet,
            &[ebp2[0], ebp2[1]],
            int_f.clone(),
            sp(),
        )
        .expect("eg2");
    b.set_region_results(eb2, &[eg2]).expect("eb2r");
    let (ed2, _) = b
        .create_region(RegionKind::ElseHandler, &[ParamSpec::new(atom_f)])
        .expect("ed2");
    b.set_region_results(ed2, &[c1]).expect("ed2r");
    let (_, else_def) = b
        .emit_else_handle(
            body,
            eb2,
            &[],
            Some(ed2),
            &[fps[1], jm1],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("ed");

    // All 4 unary ops
    let mut un_vals = Vec::new();
    for (op, arg, fact) in [
        (PrimOp::Neg, v_up, int_f.clone()),
        (PrimOp::Abs, v_up, int_f.clone()),
        (PrimOp::BitNot, v_up, int_f.clone()),
        (PrimOp::Not, c_true, bool_f.clone()),
    ] {
        let (_, v) = b.emit_prim(body, op, &[arg], fact, sp()).expect("un");
        un_vals.push(v);
    }

    // All 19 binary ops + unsafe div + dp_tainted combinations
    let mut bin_vals = Vec::new();
    for op in [
        PrimOp::Add,
        PrimOp::Sub,
        PrimOp::Mul,
        PrimOp::Div,
        PrimOp::Mod,
        PrimOp::Eq,
        PrimOp::Ne,
        PrimOp::Lt,
        PrimOp::Le,
        PrimOp::Gt,
        PrimOp::Ge,
        PrimOp::BitAnd,
        PrimOp::BitOr,
        PrimOp::BitXor,
        PrimOp::Shl,
        PrimOp::Shr,
    ] {
        let (_, v) = b
            .emit_prim(body, op, &[pi, c2], int_f.clone(), sp())
            .expect("bin");
        bin_vals.push(v);
    }
    for op in [PrimOp::And, PrimOp::Or, PrimOp::Xor] {
        let (_, v) = b
            .emit_prim(body, op, &[c_true, c_true], bool_f.clone(), sp())
            .expect("bbin");
        bin_vals.push(v);
    }
    let (_, bad_div) = b
        .emit_prim(body, PrimOp::Div, &[pi, pj], int_f.clone(), sp())
        .expect("bdiv");
    let (_, bad_op) = b
        .emit_prim(body, PrimOp::StrLen, &[fps[3]], int_f.clone(), sp())
        .expect("bop");
    let (_, dp_mul) = b
        .emit_prim(body, PrimOp::Mul, &[v_up, c2], int_f.clone(), sp())
        .expect("dpmul");
    let (_, dp_sum) = b
        .emit_prim(body, PrimOp::Add, &[v_up, v_left], int_f.clone(), sp())
        .expect("dpsum");
    let (_, dp_big) = b
        .emit_prim(body, PrimOp::Add, &[v_diag, c_big], int_f.clone(), sp())
        .expect("dpbig");

    // 2-branch Gamma with forwarded param
    let (gf, gfp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gf");
    b.set_region_results(gf, &[gfp[0]]).expect("gfr");
    let (gt, gtp) = b
        .create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])
        .expect("gt");
    b.set_region_results(gt, &[gtp[0]]).expect("gtr");
    let (_, gam_v) = b
        .emit_gamma(
            body,
            c_true,
            &[v_up],
            &[gf, gt],
            std::slice::from_ref(&int_f),
            sp(),
        )
        .expect("gam");

    b.set_region_results(body, &[c_true, pi, pj, prev_r, cur_r])
        .expect("br");
    let (_, _) = b
        .emit_theta(
            rid,
            body,
            &[c1, c1, fps[0], fps[0]],
            &[int_f.clone(), int_f.clone(), arr_f.clone(), arr_f],
            sp(),
        )
        .expect("th");
    b.set_region_results(rid, &[c1]).expect("rr");
    let m = b.finish();
    let opt = analyze_module_opts(&m, &ModuleRcPlan::default(), false);

    assert_eq!(const_int(&m, c1), Some(1));
    assert_eq!(const_int(&m, c_str), None);
    assert_eq!(const_bool(&m, c_true), Some(true));
    assert_eq!(const_bool(&m, c_str), None);
    assert!(is_var_minus_one(&m, im1_sub, pi));
    assert!(is_var_minus_one(&m, im1_add_r, pi));
    assert!(is_var_minus_one(&m, im1_add_l, pi));
    assert!(!is_var_minus_one(&m, c1, pi));
    assert!(is_array_of_int(&m, fps[0]));
    assert!(!is_array_of_int(&m, fps[1]));
    assert!(!is_array_of_int(&m, ValueId(9999)));

    let mut obody_regs = FastHashSet::default();
    obody_regs.insert(body);
    obody_regs.insert(gf);
    obody_regs.insert(gt);
    obody_regs.insert(eb1);
    obody_regs.insert(eh1);
    obody_regs.insert(eb2);
    obody_regs.insert(ed2);
    let mut extras = Vec::new();
    let env = FastHashMap::default();
    let mut ctx = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &obody_regs,
        aliases: &FastHashMap::default(),
        i_val: pi,
        j_val: Some(pj),
        prev_row: Some(prev_r),
        cur_row: Some(cur_r),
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
    assert!(ctx.lower_val(a_get1, &env).is_some());
    assert!(ctx.lower_val(a_get2, &env).is_some());
    assert!(ctx.lower_val(a_conflict, &env).is_none());
    assert!(ctx.lower_val(b_get1, &env).is_some());
    assert!(ctx.lower_val(b_get2, &env).is_some());
    assert!(ctx.lower_val(gam_v[0], &env).is_some());
    for v in un_vals.into_iter().chain(bin_vals) {
        assert!(ctx.lower_val(v, &env).is_some());
    }
    assert!(ctx.lower_val(bad_div, &env).is_none());
    assert!(ctx.lower_val(bad_op, &env).is_none());
    assert!(ctx.lower_val(dp_mul, &env).is_some());
    assert!(ctx.lower_val(dp_sum, &env).is_some());
    assert!(ctx.lower_val(dp_big, &env).is_some());
    assert!(ctx.has_non_additive_dp_op);
    assert!(ctx.lower_val(fps[3], &env).is_none());
    // Bind 16 extras + 1 duplicate reuse + 17th overflows cap -> None
    for &ev in &fps[4..20] {
        assert!(ctx.lower_val(ev, &env).is_some());
    }
    assert!(ctx.lower_val(fps[4], &env).is_some());
    assert!(ctx.lower_val(fps[20], &env).is_none());

    // Test ElseHandle seq gets with a fresh ctx (no conflicting default_val)
    let mut extras2 = Vec::new();
    let mut ctx2 = BodyLowerCtx {
        zir: &m,
        opt: &opt,
        obody_regs: &obody_regs,
        aliases: &FastHashMap::default(),
        i_val: pi,
        j_val: Some(pj),
        prev_row: Some(prev_r),
        cur_row: Some(cur_r),
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extras2,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    assert!(ctx2.lower_val(else_named[0], &env).is_some());
    assert!(ctx2.lower_val(else_def[0], &env).is_some());
    assert_eq!(ctx2.a_seq.and_then(|s| s.default_val), Some(2));
    assert_eq!(ctx2.b_seq.and_then(|s| s.default_val), Some(1));

    // Cryptosafe module is skipped by extract_wavefront_2d_families
    let mut mc = m;
    mc.cryptosafe_funcs.push(fid);
    assert!(extract_wavefront_2d_families(&mc, &opt).is_empty());
    let _ = RegionId(0);
}
