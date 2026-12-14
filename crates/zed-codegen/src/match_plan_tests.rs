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
    extract_int_const, scrut_compatible_for_switch, try_peel_else_region,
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
    let (fid, r, ps) =
        b.begin_function(it.intern("f"), &[ParamSpec::new(i_f.clone())], true, sp)?;
    b.set_entry(fid);
    let x = ps[0];
    let c = |b: &mut ModuleBuilder, v: i64| -> Result<ValueId, Box<dyn Error>> {
        Ok(
            b.emit_const(r, ConstVal::Int(Int::from(v)), i_f.clone(), sp)?
                .1,
        )
    };
    let (c0, c2048, c4097) = (c(&mut b, 0)?, c(&mut b, 2048)?, c(&mut b, 4097)?);
    let (_, btrue) = b.emit_const(r, ConstVal::Bool(true), b_f.clone(), sp)?;
    // Range 1: x >= 0 && x <= 2048 (2049 keys)
    let (_, ge0) = b.emit_prim(r, PrimOp::Ge, &[x, c0], b_f.clone(), sp)?;
    let (_, le2048) = b.emit_prim(r, PrimOp::Le, &[x, c2048], b_f.clone(), sp)?;
    let (_, r1) = b.emit_prim(r, PrimOp::And, &[ge0, le2048], b_f.clone(), sp)?;
    // Range 2: x >= 2048 && x <= 4097 (2050 keys, overlapping at 2048 -> total > 4096)
    let (_, ge2048) = b.emit_prim(r, PrimOp::Ge, &[x, c2048], b_f.clone(), sp)?;
    let (_, le4097) = b.emit_prim(r, PrimOp::Le, &[x, c4097], b_f.clone(), sp)?;
    let (_, r2) = b.emit_prim(r, PrimOp::And, &[ge2048, le4097], b_f.clone(), sp)?;
    let (_, pred) = b.emit_prim(r, PrimOp::Or, &[r1, r2], b_f.clone(), sp)?;
    // Single-arm eq check (arms.len() < 2) + non-Gamma region for try_peel_else_region.
    let (_, eq0) = b.emit_prim(r, PrimOp::Eq, &[x, c0], b_f, sp)?;
    let (br_e, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, z_e) = b.emit_const(br_e, ConstVal::Int(Int::from(1)), i_f.clone(), sp)?;
    b.set_region_results(br_e, &[z_e])?;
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
            br_e,
            ScrutineeSource::Value(x),
            SwitchKind::Int,
            1,
            &aliases,
        )
        .is_none()
    );
    assert!(collect_switch_chain(&ctx_empty, eq0, &[], br_e, br_t, 1).is_none());
    assert!(analyze_switch_pred(&ctx_empty, r, pred, true, &aliases).is_none());
    assert!(extract_int_const(&m, r, x).is_none());
    assert!(extract_int_const(&m, r, eq0).is_none());
    assert!(extract_int_const(&m, r, btrue).is_none());
    let clif_v = Value::from_u32(1);
    val_map.set(x, SsaVal::I64(clif_v));
    let ctx = SwitchAnalysisCtx {
        zir: &m,
        rc: &rc,
        opt: &opt,
        val_uses: &uses,
        val_map: &val_map,
    };
    assert!(scrut_compatible_for_switch(
        &ctx,
        ScrutineeSource::RecordField(x, 0),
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
