//! Coverage tests for `ElseHandle`-wrapped element reads and short-circuit
//! `Gamma` loop conditions (both operand orders) in `stream_bridge`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{
    ConstVal, ElseArm, ModuleBuilder, NodeKind, ParamSpec, PrimOp, RegionKind, ZirError, ZirModule,
};

use super::tests_builders::{emit_stage_where, fa_int, fb, fi, sp};
use super::{StreamBridgeConfig, fuse_stream_pipelines};

type TestRes = Result<(), ZirError>;

#[derive(Clone, Copy)]
enum ScShape {
    GammaLtFirst,
    GammaKeepFirst,
    GammaTrueBr0,
    GammaNoLt,
    AndNoLt,
}

/// Builds a `where` stage followed by an early-exit consumer whose element read
/// is wrapped in `ElseHandle { body: [ArrayGet] }` and whose continuation uses `shape`.
fn build_else_sc_pipeline(shape: ScShape, bad_else: bool) -> Result<ZirModule, ZirError> {
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        SymId(810),
        &[ParamSpec::new(fa_int()), ParamSpec::new(fi())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let src = ps[0];
    let limit = ps[1];
    let mid = emit_stage_where(&mut b, root, src, PrimOp::ArrayLen, PrimOp::ArrayGet, 0);

    let c0 = b
        .emit_const(root, ConstVal::Int(Int::from(0)), fi(), sp())?
        .1;
    let c1 = b
        .emit_const(root, ConstVal::Int(Int::from(1)), fi(), sp())?
        .1;
    let ctrue = b.emit_const(root, ConstVal::Bool(true), fb(), sp())?.1;
    let mlen = b.emit_prim(root, PrimOp::ArrayLen, &[mid], fi(), sp())?.1;

    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(fi()), ParamSpec::new(fb())],
    )?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let elem_inner = b
        .emit_prim(eb, PrimOp::ArrayGet, &[mid, tp[0]], fi(), sp())?
        .1;
    if bad_else {
        let extra = b.emit_const(eb, ConstVal::Int(Int::from(1)), fi(), sp())?.1;
        let sum = b
            .emit_prim(eb, PrimOp::Add, &[elem_inner, extra], fi(), sp())?
            .1;
        b.set_region_results(eb, &[sum])?;
    } else {
        b.set_region_results(eb, &[elem_inner])?;
    }
    let (eh, _) = b.create_region(RegionKind::ElseHandler, &[ParamSpec::new(fi())])?;
    let h0 = b.emit_const(eh, ConstVal::Int(Int::from(0)), fi(), sp())?.1;
    b.set_region_results(eh, &[h0])?;
    let elem = b
        .emit_else_handle(
            tb,
            eb,
            &[ElseArm {
                atom: SymId(1),
                handler: eh,
            }],
            None,
            &[],
            &[fi()],
            sp(),
        )?
        .1[0];
    let keep = b.emit_prim(tb, PrimOp::Gt, &[elem, limit], fb(), sp())?.1;
    let j_next = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], fi(), sp())?.1;
    let in_bounds = b.emit_prim(tb, PrimOp::Lt, &[j_next, mlen], fb(), sp())?.1;

    let cont = match shape {
        ScShape::AndNoLt => b.emit_prim(tb, PrimOp::And, &[keep, keep], fb(), sp())?.1,
        ScShape::GammaLtFirst
        | ScShape::GammaKeepFirst
        | ScShape::GammaTrueBr0
        | ScShape::GammaNoLt => {
            let (g0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let b0_val = matches!(shape, ScShape::GammaTrueBr0);
            let gf = b.emit_const(g0, ConstVal::Bool(b0_val), fb(), sp())?.1;
            b.set_region_results(g0, &[gf])?;
            let (g1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
            let (pred, g1_res) = match shape {
                ScShape::GammaLtFirst | ScShape::GammaTrueBr0 => (in_bounds, keep),
                ScShape::GammaKeepFirst => (keep, in_bounds),
                ScShape::GammaNoLt | ScShape::AndNoLt => (keep, keep),
            };
            b.set_region_results(g1, &[g1_res])?;
            b.emit_gamma(tb, pred, &[], &[g0, g1], &[fb()], sp())?.1[0]
        }
    };
    b.set_region_results(tb, &[cont, j_next, keep])?;

    let (ob0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(ob0, &[ctrue])?;
    let (ob1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let touts = b
        .emit_node(
            ob1,
            NodeKind::Theta { body: tb },
            &[c0, ctrue],
            &[fi(), fb()],
            sp(),
        )?
        .1;
    b.set_region_results(ob1, &[touts[1]])?;
    let init_lt = b.emit_prim(root, PrimOp::Lt, &[c0, mlen], fb(), sp())?.1;
    let out = b
        .emit_gamma(root, init_lt, &[], &[ob0, ob1], &[fb()], sp())?
        .1[0];
    b.set_region_results(root, &[out])?;
    Ok(b.finish())
}

#[test]
fn stream_bridge_else_elem_get_and_gamma_sc_orders() -> TestRes {
    for shape in [ScShape::GammaLtFirst, ScShape::GammaKeepFirst] {
        let m = build_else_sc_pipeline(shape, false)?;
        let res = fuse_stream_pipelines(&m, &StreamBridgeConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res.report.total_elided_streams, 1);
    }
    for (shape, bad_else) in [
        (ScShape::GammaLtFirst, true),
        (ScShape::GammaTrueBr0, false),
        (ScShape::GammaNoLt, false),
        (ScShape::AndNoLt, false),
    ] {
        let bad = build_else_sc_pipeline(shape, bad_else)?;
        let res_bad = fuse_stream_pipelines(&bad, &StreamBridgeConfig::default())
            .map_err(|_| ZirError::EmptyGraph)?;
        assert_eq!(res_bad.report.total_elided_streams, 0);
    }
    Ok(())
}
