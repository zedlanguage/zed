//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on `ssa_slp.rs` and `ssa_slp/plan.rs`.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueId, ZirType};

use super::{
    ModuleSlpState, RegionSlpPlan, SlpCarrier, SlpCgOp, collect_cryptosafe_regions,
    resolve_const_bits, same_pack_lanes,
};
use crate::abi_map::ValRepr;
use crate::ssa_vec_backends::BackendKernelBundle;

#[test]
fn ssa_slp_enums_helpers_and_disabled_states_cover_all_branches() {
    let ops = [
        SlpCgOp::Add,
        SlpCgOp::Sub,
        SlpCgOp::Mul,
        SlpCgOp::Div,
        SlpCgOp::Sqrt,
        SlpCgOp::Neg,
        SlpCgOp::Abs,
        SlpCgOp::BitAnd,
        SlpCgOp::BitOr,
        SlpCgOp::BitXor,
    ];
    for op in ops {
        assert!(op.arity() == 1 || op.arity() == 2);
        assert!(op.scalar_cost() >= 2);
        assert_eq!(
            op.is_var_latency(),
            matches!(op, SlpCgOp::Div | SlpCgOp::Sqrt)
        );
        assert_eq!(
            op.needs_overflow_proof(),
            matches!(
                op,
                SlpCgOp::Add | SlpCgOp::Sub | SlpCgOp::Mul | SlpCgOp::Neg | SlpCgOp::Abs
            )
        );
    }

    for (car, lanes, is_fl, repr) in [
        (SlpCarrier::F64X2, 2, true, ValRepr::UnboxedF64),
        (SlpCarrier::F32X4, 4, true, ValRepr::UnboxedF32),
        (SlpCarrier::I64X2, 2, false, ValRepr::UnboxedI64),
    ] {
        assert_eq!(car.lanes(), lanes);
        assert_eq!(car.is_float(), is_fl);
        assert_eq!(car.repr(), repr);
        assert!(car.vec_ty().is_vector());
    }

    let mut v2p: FastHashMap<ValueId, (usize, usize)> = FastHashMap::default();
    let (v0, v1, v2) = (ValueId(0), ValueId(1), ValueId(2));
    v2p.insert(v0, (0, 0));
    v2p.insert(v1, (0, 1));
    v2p.insert(v2, (1, 0));
    assert_eq!(same_pack_lanes(&[v0, v1], &v2p), Some(0));
    assert_eq!(same_pack_lanes(&[v1, v0], &v2p), None);
    assert_eq!(same_pack_lanes(&[v0, v2], &v2p), None);
    assert_eq!(same_pack_lanes(&[], &v2p), None);

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let (fid, rid, _) = b
        .begin_function(
            interner.intern("crypto_f"),
            &[ParamSpec {
                name: Some(interner.intern("x")),
                fact: f_int.clone(),
            }],
            true,
            sp,
        )
        .expect("begin_function");
    b.record_cryptosafe(fid);
    let (lam, _) = b
        .create_region(
            RegionKind::Lambda,
            &[ParamSpec {
                name: None,
                fact: f_int.clone(),
            }],
        )
        .expect("lam");
    let (_, c) = b
        .emit_const(lam, ConstVal::Int(Int::from(1)), f_int.clone(), sp)
        .expect("const");
    b.set_region_results(lam, &[c]).expect("fin lam");
    let _ = b.emit_lambda(
        rid,
        lam,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp,
    );
    let (_, rv) = b
        .emit_const(rid, ConstVal::Int(Int::from(0)), f_int, sp)
        .expect("ret");
    b.set_region_results(rid, &[rv]).expect("fin");
    let m = b.finish();

    let cregs = collect_cryptosafe_regions(&m);
    assert!(cregs.contains(&rid) && cregs.contains(&lam));

    let st_off = ModuleSlpState::new(&m, false, None);
    assert!(!st_off.enabled && st_off.crypto_regions.is_empty());

    let bundle = BackendKernelBundle {
        disable_slp: true,
        ..Default::default()
    };
    let st_dis = ModuleSlpState::new(&m, true, Some(&bundle));
    assert!(!st_dis.enabled);

    let st_on = ModuleSlpState::new(&m, true, None);
    assert!(st_on.enabled && st_on.crypto_regions.contains(&rid));
    assert!(!RegionSlpPlan::default().is_packed_node(zed_zir::NodeId(0)));
}

#[test]
fn ssa_slp_does_not_sink_div_past_gamma_capturing_it() -> Result<(), Box<dyn std::error::Error>> {
    use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
    use zed_zir::{PrimOp, plan_module_rc};

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_f64 = EdgeFact::typed(ZirType::F64);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (_fid, rid, params) = b.begin_function(
        interner.intern("div_across_gamma"),
        &[
            ParamSpec::new(f_f64.clone()),
            ParamSpec::new(f_f64.clone()),
            ParamSpec::new(f_bool.clone()),
        ],
        true,
        sp,
    )?;
    // mean = p0 / p1
    let (_, mean) = b.emit_prim(rid, PrimOp::Div, &[params[0], params[1]], f_f64.clone(), sp)?;
    // Gamma branch captures `mean` directly from outer region (not a direct node input of Gamma).
    let (b_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, diff_t) = b.emit_prim(b_t, PrimOp::Sub, &[params[0], mean], f_f64.clone(), sp)?;
    b.set_region_results(b_t, &[diff_t])?;
    let (b_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_f, &[mean])?;
    let (_, g_out) = b.emit_gamma(
        rid,
        params[2],
        &[],
        &[b_t, b_f],
        std::slice::from_ref(&f_f64),
        sp,
    )?;
    // Second div: g_out / p1
    let (_, final_div) = b.emit_prim(rid, PrimOp::Div, &[g_out[0], params[1]], f_f64, sp)?;
    b.set_region_results(rid, &[final_div])?;
    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        None,
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert!(!clifs.is_empty());
    // Must NOT emit splat.f64x2 pairing `mean` with `final_div` across the Gamma that captures `mean`.
    assert!(
        !clifs[0].clif.contains("splat.f64x2"),
        "SLP illegally paired divisions across capturing Gamma:\n{}",
        clifs[0].clif
    );
    Ok(())
}

#[test]
fn ssa_slp_resolve_const_bits_and_cross_depth_leftover_pairing()
-> Result<(), Box<dyn std::error::Error>> {
    use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
    use zed_num::{CanonF32, CanonF64};
    use zed_zir::{PrimOp, plan_module_rc};

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let f32_f = EdgeFact::typed(ZirType::F32);
    let int_f = EdgeFact::typed(ZirType::Int);
    let (_fid, rid, params) = b.begin_function(
        interner.intern("cross_depth_div_consts"),
        &[
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, c_f64_a) = b.emit_const(rid, ConstVal::F64(CanonF64::new(3.0)), f64_f.clone(), sp)?;
    let (_, c_f64_b) = b.emit_const(rid, ConstVal::F64(CanonF64::new(5.0)), f64_f.clone(), sp)?;
    let (_, c_f32) = b.emit_const(rid, ConstVal::F32(CanonF32::new(1.5)), f32_f, sp)?;
    let (_, c_int) = b.emit_const(rid, ConstVal::Int(Int::from(7)), int_f, sp)?;
    // Depth-1 div: d0 = c_f64_a / params[0]
    let (_, d0) = b.emit_prim(rid, PrimOp::Div, &[c_f64_a, params[0]], f64_f.clone(), sp)?;
    // Depth-2 independent div: t = params[1] + params[2]; d1 = c_f64_b / t
    let (_, t) = b.emit_prim(rid, PrimOp::Add, &[params[1], params[2]], f64_f.clone(), sp)?;
    let (_, d1) = b.emit_prim(rid, PrimOp::Div, &[c_f64_b, t], f64_f.clone(), sp)?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[d0, d1], f64_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    let zir = b.finish();

    assert_eq!(
        resolve_const_bits(&zir, c_f64_a, SlpCarrier::F64X2),
        Some(3.0f64.to_bits())
    );
    assert_eq!(
        resolve_const_bits(&zir, c_f32, SlpCarrier::F32X4),
        Some(u64::from(1.5f32.to_bits()))
    );
    assert_eq!(resolve_const_bits(&zir, c_int, SlpCarrier::I64X2), Some(7));
    assert_eq!(resolve_const_bits(&zir, c_f64_a, SlpCarrier::I64X2), None);
    assert_eq!(resolve_const_bits(&zir, params[0], SlpCarrier::F64X2), None);
    assert_eq!(resolve_const_bits(&zir, d0, SlpCarrier::F64X2), None);

    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        Some(&interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert!(!clifs.is_empty());
    assert!(
        clifs[0].clif.contains("vconst.f64x2") && clifs[0].clif.contains("fdiv"),
        "expected cross-depth leftover div pairing with vconst.f64x2:
{}",
        clifs[0].clif
    );
    Ok(())
}

#[test]
fn ssa_slp_covers_f32x4_const_mixed_lanes_abs_and_i64x2_ops()
-> Result<(), Box<dyn std::error::Error>> {
    use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
    use zed_num::{CanonF32, CanonF64};
    use zed_zir::{PrimOp, plan_module_rc};

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f32_f = EdgeFact::typed(ZirType::F32);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let mut i_small = EdgeFact::typed(ZirType::Int);
    i_small.domain = Some(zed_zir::DomainSummary::from_interval(
        zed_zir::IntInterval::closed(Int::from(-1000), Int::from(1000)),
    ));
    // 1. F32X4: 4 live params -> all-const vconst + mixed-const f32const + fabs + extractlane F32
    let (_fid1, rid1, p1) = b.begin_function(
        interner.intern("f32_slp_all"),
        &[
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(f32_f.clone()),
            ParamSpec::new(f32_f.clone()),
        ],
        true,
        sp,
    )?;
    let mut cs = Vec::new();
    for v in [1.0f32, 2.0, 3.0, 4.0] {
        let (_, cv) = b.emit_const(rid1, ConstVal::F32(CanonF32::new(v)), f32_f.clone(), sp)?;
        cs.push(cv);
    }
    let mut outs = Vec::new();
    for i in 0..4 {
        let (_, av) = b.emit_prim(rid1, PrimOp::Add, &[p1[i], cs[i]], f32_f.clone(), sp)?;
        let rhs = if i == 0 { p1[1] } else { cs[i] };
        let (_, mv) = b.emit_prim(rid1, PrimOp::Mul, &[av, rhs], f32_f.clone(), sp)?;
        let (_, bv) = b.emit_prim(rid1, PrimOp::Abs, &[mv], f32_f.clone(), sp)?;
        outs.push(bv);
    }
    let (_, s01) = b.emit_prim(rid1, PrimOp::Add, &[outs[0], outs[1]], f32_f.clone(), sp)?;
    let (_, s23) = b.emit_prim(rid1, PrimOp::Add, &[outs[2], outs[3]], f32_f.clone(), sp)?;
    let (_, sf) = b.emit_prim(rid1, PrimOp::Add, &[s01, s23], f32_f, sp)?;
    b.set_region_results(rid1, &[sf])?;

    // 2. I64X2: Add, Sub, Mul, Neg, BitAnd, BitOr, BitXor with mixed const/param + all-const lanes
    let (_fid2, rid2, p2) = b.begin_function(
        interner.intern("i64_slp_all"),
        &[
            ParamSpec::new(i_small.clone()),
            ParamSpec::new(i_small.clone()),
        ],
        true,
        sp,
    )?;
    let (_, k0) = b.emit_const(rid2, ConstVal::Int(Int::from(3)), i_small.clone(), sp)?;
    let (_, k1) = b.emit_const(rid2, ConstVal::Int(Int::from(5)), i_small.clone(), sp)?;
    let (_, a0) = b.emit_prim(rid2, PrimOp::Add, &[p2[0], k0], i_small.clone(), sp)?;
    let (_, a1) = b.emit_prim(rid2, PrimOp::Add, &[p2[1], k1], i_small.clone(), sp)?;
    let (_, b0) = b.emit_prim(rid2, PrimOp::Sub, &[a0, k1], i_small.clone(), sp)?;
    let (_, b1) = b.emit_prim(rid2, PrimOp::Sub, &[a1, p2[0]], i_small.clone(), sp)?;
    let (_, m0) = b.emit_prim(rid2, PrimOp::Mul, &[b0, k0], i_small.clone(), sp)?;
    let (_, m1) = b.emit_prim(rid2, PrimOp::Mul, &[b1, k1], i_small.clone(), sp)?;
    let (_, n0) = b.emit_prim(rid2, PrimOp::Neg, &[m0], i_small.clone(), sp)?;
    let (_, n1) = b.emit_prim(rid2, PrimOp::Neg, &[m1], i_small.clone(), sp)?;
    let (_, x0) = b.emit_prim(rid2, PrimOp::BitAnd, &[n0, k1], i_small.clone(), sp)?;
    let (_, x1) = b.emit_prim(rid2, PrimOp::BitAnd, &[n1, k0], i_small.clone(), sp)?;
    let (_, y0) = b.emit_prim(rid2, PrimOp::BitOr, &[x0, k0], i_small.clone(), sp)?;
    let (_, y1) = b.emit_prim(rid2, PrimOp::BitOr, &[x1, k1], i_small.clone(), sp)?;
    let (_, z0) = b.emit_prim(rid2, PrimOp::BitXor, &[y0, k1], i_small.clone(), sp)?;
    let (_, z1) = b.emit_prim(rid2, PrimOp::BitXor, &[y1, k0], i_small.clone(), sp)?;
    let (_, ir) = b.emit_prim(rid2, PrimOp::Add, &[z0, z1], i_small, sp)?;
    b.set_region_results(rid2, &[ir])?;

    // 3. F64X2 mixed const + param lane in resolve_lane_ssa
    let (_fid3, rid3, p3) = b.begin_function(
        interner.intern("f64_mixed_const"),
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(f64_f.clone())],
        true,
        sp,
    )?;
    let (_, kc) = b.emit_const(rid3, ConstVal::F64(CanonF64::new(2.5)), f64_f.clone(), sp)?;
    let (_, d0) = b.emit_prim(rid3, PrimOp::Div, &[p3[0], kc], f64_f.clone(), sp)?;
    let (_, d1) = b.emit_prim(rid3, PrimOp::Div, &[kc, p3[1]], f64_f.clone(), sp)?;
    let (_, fr) = b.emit_prim(rid3, PrimOp::Add, &[d0, d1], f64_f, sp)?;
    b.set_region_results(rid3, &[fr])?;

    let zir = b.finish();
    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        Some(&interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert_eq!(clifs.len(), 3);
    assert!(
        clifs[0].clif.contains("f32x4"),
        "expected f32x4:
{}",
        clifs[0].clif
    );
    assert!(
        clifs[1].clif.contains("i64x2"),
        "expected i64x2:
{}",
        clifs[1].clif
    );
    Ok(())
}

#[test]
fn ssa_slp_covers_oob_const_bits_and_same_cond_fused_gammas()
-> Result<(), Box<dyn std::error::Error>> {
    use crate::{AtomTable, EmitKind, InspectConfig, OptLevel, inspect_module_codegen};
    use zed_zir::{ModuleBuilder, PrimOp, ValueId, plan_module_rc};

    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (_fid, rid, p) = b.begin_function(
        interner.intern("fused_gamma_slp"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(f64_f.clone()),
            ParamSpec::new(f64_f.clone()),
        ],
        true,
        sp,
    )?;
    let (_, d0) = b.emit_prim(rid, PrimOp::Div, &[p[1], p[2]], f64_f.clone(), sp)?;
    let (_, d1) = b.emit_prim(rid, PrimOp::Div, &[p[2], p[1]], f64_f.clone(), sp)?;
    let (g1_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1_t, &[d0])?;
    let (g1_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g1_f, &[d1])?;
    let (_, g1_outs) = b.emit_gamma(
        rid,
        p[0],
        &[],
        &[g1_t, g1_f],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (g2_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2_t, &[d1])?;
    let (g2_f, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(g2_f, &[d0])?;
    let (_, g2_outs) = b.emit_gamma(
        rid,
        p[0],
        &[],
        &[g2_t, g2_f],
        std::slice::from_ref(&f64_f),
        sp,
    )?;
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[g1_outs[0], g2_outs[0]], f64_f, sp)?;
    b.set_region_results(rid, &[sum])?;
    let zir = b.finish();

    // Missing ValueId exercises `zir.values.get(vid)?` returning None.
    assert_eq!(
        resolve_const_bits(&zir, ValueId(999_999), SlpCarrier::F64X2),
        None
    );
    // Param value (non-NodeOutput) exercises the `else { return None }` path.
    assert_eq!(resolve_const_bits(&zir, p[1], SlpCarrier::F64X2), None);
    // Non-Const NodeOutput exercises `NodeKind::Const` else path.
    assert_eq!(resolve_const_bits(&zir, d0, SlpCarrier::F64X2), None);

    let rc = plan_module_rc(&zir)?;
    let clifs = inspect_module_codegen(
        &zir,
        &rc,
        AtomTable::default(),
        Some(&interner),
        InspectConfig {
            opt_level: OptLevel::Speed,
            emit: EmitKind::Clif,
            enable_proof_opts: true,
        },
    )?;
    assert_eq!(clifs.len(), 1);
    assert!(
        clifs[0].clif.contains("splat.f64x2") && clifs[0].clif.contains("fdiv "),
        "expected fdiv.f64x2:\n{}",
        clifs[0].clif
    );
    Ok(())
}
