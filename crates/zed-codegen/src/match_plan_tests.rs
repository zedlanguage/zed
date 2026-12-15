//! Targeted unit tests for `match_plan.rs` edge branches.

use std::error::Error;

use cranelift_codegen::ir::Value;
use zed_hash::FastHashMap;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionId, RegionKind, ValueId, ZirType,
    plan_module_rc,
};

use super::{
    ScrutineeSource, SwitchAnalysisCtx, SwitchKind, analyze_switch_pred, collect_switch_chain,
    const_i64_in_region, scrut_compatible_for_switch, try_peel_else_region,
};
use crate::abi_map::SsaVal;
use crate::proof_opts::analyze_module_opts;
use crate::ssa_lower::FuncValMap;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn match_plan_rejects_missing_region_and_oversized_or_key_expansion() -> TestRes {
    let sp = Span::synthetic();
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let i_f = EdgeFact::typed(ZirType::Int);
    let b_f = EdgeFact::typed(ZirType::Bool);
    let (fid, r, ps) = b.begin_function(
        it.intern("f"),
        &[ParamSpec::new(i_f.clone()), ParamSpec::new(i_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (x, y) = (ps[0], ps[1]);
    let c = |b: &mut ModuleBuilder, v: i64| -> Result<ValueId, Box<dyn Error>> {
        Ok(
            b.emit_const(r, ConstVal::Int(Int::from(v)), i_f.clone(), sp)?
                .1,
        )
    };
    let (c0, c1) = (c(&mut b, 0)?, c(&mut b, 1)?);
    let (_, c_huge) = b.emit_const(r, ConstVal::Int(Int::from(i128::MAX)), i_f.clone(), sp)?;
    let (empty_reg, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(empty_reg, &[x])?;
    let (empty_reg2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(empty_reg2, &[x])?;
    let (_, btrue) = b.emit_const(r, ConstVal::Bool(true), b_f.clone(), sp)?;
    let _ = b.emit_gamma(
        r,
        btrue,
        &[],
        &[empty_reg, empty_reg2],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    // 17 valid 256-wide ranges OR'd together -> 4352 > MAX_SWITCH_EXPANDED_KEYS (4096).
    let mut pred_opt: Option<ValueId> = None;
    for chunk in 0..17i64 {
        let lo = c(&mut b, chunk * 256)?;
        let hi = c(&mut b, chunk * 256 + 255)?;
        let (_, ge) = b.emit_prim(r, PrimOp::Ge, &[x, lo], b_f.clone(), sp)?;
        let (_, le) = b.emit_prim(r, PrimOp::Le, &[x, hi], b_f.clone(), sp)?;
        let (_, rng) = b.emit_prim(r, PrimOp::And, &[ge, le], b_f.clone(), sp)?;
        pred_opt = Some(match pred_opt {
            None => rng,
            Some(prev) => b.emit_prim(r, PrimOp::Or, &[prev, rng], b_f.clone(), sp)?.1,
        });
    }
    let pred = pred_opt.ok_or("non-empty range chain")?;
    // DAG duplicate Or(eq0, eq0), duplicate key Or(eq0, eq0_b), and mismatched scrutinee Or(eq0, eq_y).
    let (eq0_nid, eq0) = b.emit_prim(r, PrimOp::Eq, &[x, c0], b_f.clone(), sp)?;
    let (_, eq0_b) = b.emit_prim(r, PrimOp::Eq, &[x, c0], b_f.clone(), sp)?;
    let (_, eq_y) = b.emit_prim(r, PrimOp::Eq, &[y, c1], b_f.clone(), sp)?;
    let (_, or_same_vid) = b.emit_prim(r, PrimOp::Or, &[eq0, eq0], b_f.clone(), sp)?;
    let (_, or_dup_key) = b.emit_prim(r, PrimOp::Or, &[eq0, eq0_b], b_f.clone(), sp)?;
    let (_, or_mismatch) = b.emit_prim(r, PrimOp::Or, &[eq0, eq_y], b_f.clone(), sp)?;
    let (_, eq_lhs_const) = b.emit_prim(r, PrimOp::Eq, &[c0, x], b_f.clone(), sp)?;
    let (_, eq_no_const) = b.emit_prim(r, PrimOp::Eq, &[x, y], b_f.clone(), sp)?;
    let (_, add_xy) = b.emit_prim(r, PrimOp::Add, &[x, y], i_f.clone(), sp)?;
    // Nested else-region Gamma testing `y == 1` (wrong scrutinee for `x` & wrong out_len=2).
    let (br_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (br_e_inner_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_ie) = b.emit_const(br_e_inner_e, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    b.set_region_results(br_e_inner_e, &[z_ie])?;
    let (br_e_inner_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_it) = b.emit_const(br_e_inner_t, ConstVal::Int(Int::from(3)), i_f.clone(), sp)?;
    b.set_region_results(br_e_inner_t, &[z_it])?;
    let (_, c1_e) = b.emit_const(br_e, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    let (_, eq_ye) = b.emit_prim(br_e, PrimOp::Eq, &[y, c1_e], b_f, sp)?;
    let (inner_g_nid, inner_gouts) = b.emit_gamma(
        br_e,
        eq_ye,
        &[],
        &[br_e_inner_e, br_e_inner_t],
        std::slice::from_ref(&i_f),
        sp,
    )?;
    b.set_region_results(br_e, &[inner_gouts[0]])?;
    let (br_t, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_t) = b.emit_const(br_t, ConstVal::Int(Int::from(2)), i_f.clone(), sp)?;
    b.set_region_results(br_t, &[z_t])?;
    let (_, gouts) = b.emit_gamma(r, eq0, &[], &[br_e, br_t], std::slice::from_ref(&i_f), sp)?;
    b.set_region_results(r, &[gouts[0]])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let opt = analyze_module_opts(&m, &rc, true);
    let uses = vec![1u32; m.values.len()];
    let mut val_map = FuncValMap::with_len(m.values.len());
    let ctx_empty = SwitchAnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        val_uses: &uses,
        val_map: &val_map,
        ct_scopes: None,
    };
    let aliases = FastHashMap::default();
    assert!(
        try_peel_else_region(
            &ctx_empty,
            RegionId(99_999),
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            1,
            &aliases,
        )
        .is_none()
    );
    assert!(
        try_peel_else_region(
            &ctx_empty,
            br_t,
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            1,
            &aliases,
        )
        .is_none()
    );
    // valid_shape == false (out_len mismatch: 2 != 1).
    assert!(
        try_peel_else_region(
            &ctx_empty,
            br_e,
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            2,
            &aliases,
        )
        .is_none()
    );
    // ok == false (scrutinee mismatch: y != x).
    assert!(
        try_peel_else_region(
            &ctx_empty,
            br_e,
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            1,
            &aliases,
        )
        .is_none()
    );
    // pred_vals_confined_to_region returns false when a predicate output has extra external uses.
    let mut extra_uses = uses.clone();
    extra_uses[zed_ds::Id::index(eq0)] = 9;
    let ctx_extra = SwitchAnalysisCtx {
        val_uses: &extra_uses,
        ..ctx_empty
    };
    assert!(!super::pred_vals_confined_to_region(
        &ctx_extra,
        r,
        &[eq0_nid],
        inner_g_nid,
    ));
    assert!(collect_switch_chain(&ctx_empty, eq0, &[], br_e, br_t, 1).is_none());
    assert!(analyze_switch_pred(&ctx_empty, r, pred, true, &aliases).is_none());
    assert!(analyze_switch_pred(&ctx_empty, r, or_same_vid, true, &aliases).is_some());
    assert!(analyze_switch_pred(&ctx_empty, r, or_dup_key, true, &aliases).is_some());
    assert!(analyze_switch_pred(&ctx_empty, r, or_mismatch, true, &aliases).is_none());
    assert!(analyze_switch_pred(&ctx_empty, r, eq_lhs_const, true, &aliases).is_some());
    assert!(analyze_switch_pred(&ctx_empty, r, eq_no_const, true, &aliases).is_none());
    assert!(analyze_switch_pred(&ctx_empty, r, add_xy, true, &aliases).is_none());
    let mut dummy_nodes = Vec::new();
    assert!(super::resolve_scrutinee(&m, r, x, false, &mut dummy_nodes).is_none());
    assert!(super::resolve_scrutinee(&m, r, add_xy, false, &mut dummy_nodes).is_none());
    assert!(super::resolve_scrutinee(&m, r, add_xy, true, &mut dummy_nodes).is_some());
    assert!(const_i64_in_region(&m, r, x).is_none());
    assert!(const_i64_in_region(&m, r, eq0).is_none());
    assert!(const_i64_in_region(&m, r, btrue).is_none());
    assert!(const_i64_in_region(&m, r, c_huge).is_none());
    assert!(const_i64_in_region(&m, r, ValueId(99_999)).is_none());
    assert!(super::resolve_scrutinee(&m, r, ValueId(99_999), true, &mut dummy_nodes).is_none());
    assert!(
        try_peel_else_region(
            &ctx_empty,
            empty_reg,
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            1,
            &aliases,
        )
        .is_none()
    );
    let clif_v = Value::from_u32(1);
    val_map.insert(x, SsaVal::I64(clif_v));
    let ctx = SwitchAnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        val_uses: &uses,
        val_map: &val_map,
        ct_scopes: None,
    };
    assert!(scrut_compatible_for_switch(
        &ctx,
        ScrutineeSource::RecordField(x, zed_intern::SymId(0)),
        SwitchKind::Int
    ));
    assert!(scrut_compatible_for_switch(
        &ctx,
        ScrutineeSource::TupleElem(x, 0),
        SwitchKind::Atom
    ));
    assert!(collect_switch_chain(&ctx, eq0, &[], br_e, br_t, 1).is_none());
    Ok(())
}
