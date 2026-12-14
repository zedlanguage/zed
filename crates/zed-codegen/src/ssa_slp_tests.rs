//! Targeted unit tests sealing `>= 95.0%` R/F/L coverage on `ssa_slp.rs` and `ssa_slp/plan.rs`.

use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ValueId, ZirType};

use super::{
    ModuleSlpState, RegionSlpPlan, SlpCarrier, SlpCgOp, collect_cryptosafe_regions,
    same_pack_lanes, scalar_ssa_value,
};
use crate::abi_map::{SsaVal, ValRepr};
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
    assert!(scalar_ssa_value(SsaVal::Unit).is_none());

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
