//! Unit and adversarial fail-closed tests for [`crate::bounds_elim`].

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, ElseArm, IntInterval, ModuleBuilder as ZirBuilder, NodeKind,
    ParamSpec, PrimOp, RegionKind, ValueId, ZirError, ZirModule, ZirType, validate_module,
};

use super::eliminate_bounds_checks;

type Res = Result<(), ZirError>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_int_iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

fn f_oob_union(interner: &mut Interner, inner: ZirType) -> EdgeFact {
    let oob = interner.intern("outOfBounds");
    EdgeFact::typed(ZirType::Union(vec![inner, ZirType::Atom(Some(oob))]))
}

fn count_else_handles(m: &ZirModule) -> usize {
    m.nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::ElseHandle { .. }))
        .count()
}

fn emit_oob_get(
    b: &mut ZirBuilder,
    it: &mut Interner,
    parent: zed_zir::RegionId,
    arr: ValueId,
    idx: ValueId,
) -> Result<ValueId, ZirError> {
    let oob = it.intern("outOfBounds");
    let (eb, ep) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_int())],
    )?;
    let (_, g) = b.emit_prim(
        eb,
        PrimOp::ArrayGet,
        &[ep[0], ep[1]],
        f_oob_union(it, ZirType::F64),
        sp(),
    )?;
    b.set_region_results(eb, &[g])?;
    let (eh, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, z) = b.emit_const(eh, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
    b.set_region_results(eh, &[z])?;
    let (_, outs) = b.emit_else_handle(
        parent,
        eb,
        &[ElseArm {
            atom: oob,
            handler: eh,
        }],
        None,
        &[arr, idx],
        &[f_f64()],
        sp(),
    )?;
    Ok(outs[0])
}

#[test]
fn eliminates_const_index_on_known_length_array_and_keeps_oob() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(root, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, c2) = b.emit_const(root, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
    let (_, arr) = b.emit_prim(root, PrimOp::ArrayMake, &[c1, c2], f_arr_f64(), sp())?;
    let (_, i1) = b.emit_const(root, ConstVal::Int(Int::from(1)), f_int_iv(1, 1), sp())?;
    let (_, i2) = b.emit_const(root, ConstVal::Int(Int::from(2)), f_int_iv(2, 2), sp())?;
    let (_, im1) = b.emit_const(root, ConstVal::Int(Int::from(-1)), f_int_iv(-1, -1), sp())?;

    let v_ok = emit_oob_get(&mut b, &mut it, root, arr, i1)?;
    let v_oob_hi = emit_oob_get(&mut b, &mut it, root, arr, i2)?;
    let v_oob_lo = emit_oob_get(&mut b, &mut it, root, arr, im1)?;
    let (_, s1) = b.emit_prim(root, PrimOp::Add, &[v_ok, v_oob_hi], f_f64(), sp())?;
    let (_, s2) = b.emit_prim(root, PrimOp::Add, &[s1, v_oob_lo], f_f64(), sp())?;
    b.set_region_results(root, &[s2])?;
    let _ = b.emit_return(root, &[s2], sp())?;
    let fid = b.add_function(it.intern("const_idx"), root, true, sp())?;
    b.set_entry(fid);
    let mut m = b.finish();
    assert_eq!(count_else_handles(&m), 3);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(rep.elided_else_handles, 1);
    assert_eq!(rep.proved_array_ops, 1);
    assert_eq!(count_else_handles(&m), 2);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn eliminates_theta_while_lt_len_and_preserves_mutated_len_fail_closed() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, rp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_arr_f64())])?;
    let arr = rp[0];
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let (_, f0) = b.emit_const(root, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
    let (_, len) = b.emit_prim(root, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
    let (_, cond0) = b.emit_prim(root, PrimOp::Lt, &[c0, len], f_bool(), sp())?;

    let (gf, gfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_f64())],
    )?;
    b.set_region_results(gf, &[gfp[1]])?;

    let (gt, gtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_f64())],
    )?;
    let (_, tc0) = b.emit_const(gt, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_f64()),
        ],
    )?;
    let v = emit_oob_get(&mut b, &mut it, tb, tp[1], tp[0])?;
    let (_, acc1) = b.emit_prim(tb, PrimOp::Add, &[tp[2], v], f_f64(), sp())?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), f_int_iv(1, 1), sp())?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, tlen) = b.emit_prim(tb, PrimOp::ArrayLen, &[tp[1]], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tlen], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_i, tp[1], acc1])?;
    let (_, touts) = b.emit_theta(
        gt,
        tb,
        &[tc0, gtp[0], gtp[1]],
        &[f_int(), f_arr_f64(), f_f64()],
        sp(),
    )?;
    b.set_region_results(gt, &[touts[2]])?;

    let (_, gouts) = b.emit_gamma(root, cond0, &[arr, f0], &[gf, gt], &[f_f64()], sp())?;
    b.set_region_results(root, &[gouts[0]])?;
    let _ = b.emit_return(root, &[gouts[0]], sp())?;
    let fid = b.add_function(it.intern("sum_loop"), root, true, sp())?;
    b.set_entry(fid);
    let mut m = b.finish();
    assert_eq!(count_else_handles(&m), 1);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert!(rep.changed());
    assert_eq!(rep.elided_else_handles, 1);
    assert_eq!(count_else_handles(&m), 0);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn eliminates_min_len_gamma_and_length_preserving_array_set() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(f_arr_f64()), ParamSpec::new(f_arr_f64())],
    )?;
    let (xs, ys) = (rp[0], rp[1]);
    let (_, lx) = b.emit_prim(root, PrimOp::ArrayLen, &[xs], f_int(), sp())?;
    let (_, ly) = b.emit_prim(root, PrimOp::ArrayLen, &[ys], f_int(), sp())?;
    let (_, lt_xy) = b.emit_prim(root, PrimOp::Lt, &[lx, ly], f_bool(), sp())?;
    let (mf, mfp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(mf, &[mfp[1]])?;
    let (mt, mtp) = b.create_region(
        RegionKind::GammaBranch,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    b.set_region_results(mt, &[mtp[0]])?;
    let (_, min_outs) = b.emit_gamma(root, lt_xy, &[lx, ly], &[mf, mt], &[f_int()], sp())?;
    let n = min_outs[0];

    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let (_, cond0) = b.emit_prim(root, PrimOp::Lt, &[c0, n], f_bool(), sp())?;
    let (gf, gfp) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
        ],
    )?;
    b.set_region_results(gf, &[gfp[1]])?;

    let (gt, gtp) = b.create_region(
        RegionKind::GammaBranch,
        &[
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, tc0) = b.emit_const(gt, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
        ],
    )?;
    let vx = emit_oob_get(&mut b, &mut it, tb, tp[1], tp[0])?;
    let vy = emit_oob_get(&mut b, &mut it, tb, tp[2], tp[0])?;
    let (_, sum) = b.emit_prim(tb, PrimOp::Add, &[vx, vy], f_f64(), sp())?;
    let oob = it.intern("outOfBounds");
    let (sb, spm) = b.create_region(
        RegionKind::ElseBody,
        &[
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_f64()),
        ],
    )?;
    let (_, setv) = b.emit_prim(
        sb,
        PrimOp::ArraySet,
        &[spm[0], spm[1], spm[2]],
        f_oob_union(&mut it, ZirType::Array(Box::new(ZirType::F64))),
        sp(),
    )?;
    b.set_region_results(sb, &[setv])?;
    let (sh, shp) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(f_arr_f64()),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_f64()),
        ],
    )?;
    b.set_region_results(sh, &[shp[1]])?;
    let (_, s_outs) = b.emit_else_handle(
        tb,
        sb,
        &[ElseArm {
            atom: oob,
            handler: sh,
        }],
        None,
        &[tp[2], tp[0], sum],
        &[f_arr_f64()],
        sp(),
    )?;
    let (_, c1) = b.emit_const(tb, ConstVal::Int(Int::from(1)), f_int_iv(1, 1), sp())?;
    let (_, next_i) = b.emit_prim(tb, PrimOp::Add, &[tp[0], c1], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[next_i, tp[3]], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, next_i, tp[1], s_outs[0], tp[3]])?;
    let (_, touts) = b.emit_theta(
        gt,
        tb,
        &[tc0, gtp[0], gtp[1], gtp[2]],
        &[f_int(), f_arr_f64(), f_arr_f64(), f_int()],
        sp(),
    )?;
    b.set_region_results(gt, &[touts[2]])?;

    let (_, gouts) = b.emit_gamma(root, cond0, &[xs, ys, n], &[gf, gt], &[f_arr_f64()], sp())?;
    b.set_region_results(root, &[gouts[0]])?;
    let _ = b.emit_return(root, &[gouts[0]], sp())?;
    let fid = b.add_function(it.intern("axpy_min"), root, true, sp())?;
    b.set_entry(fid);
    let mut m = b.finish();
    assert_eq!(count_else_handles(&m), 3);

    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(rep.elided_else_handles, 3);
    assert_eq!(rep.proved_array_ops, 3);
    assert_eq!(count_else_handles(&m), 0);
    validate_module(&m)?;
    Ok(())
}

#[test]
fn fail_closed_on_cryptosafe_atom_elem_and_mutated_len() -> Res {
    let mut it = Interner::new();
    let mut b = ZirBuilder::new();
    // 1. @cryptosafe function with in-bounds const index MUST NOT elide.
    let (r1, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(r1, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
    let (_, arr1) = b.emit_prim(r1, PrimOp::ArrayMake, &[c1], f_arr_f64(), sp())?;
    let (_, i0) = b.emit_const(r1, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let v1 = emit_oob_get(&mut b, &mut it, r1, arr1, i0)?;
    b.set_region_results(r1, &[v1])?;
    let _ = b.emit_return(r1, &[v1], sp())?;
    let f1 = b.add_function(it.intern("cs_fn"), r1, true, sp())?;
    b.record_cryptosafe(f1);

    // 2. Array whose element type may be Atom MUST NOT elide.
    let atom_arr_f = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
        ZirType::F64,
        ZirType::Atom(Some(it.intern("outOfBounds"))),
    ]))));
    let (r2, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c2) = b.emit_const(r2, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
    let (_, arr2) = b.emit_prim(r2, PrimOp::ArrayMake, &[c2], atom_arr_f.clone(), sp())?;
    let (_, j0) = b.emit_const(r2, ConstVal::Int(Int::from(0)), f_int_iv(0, 0), sp())?;
    let oob = it.intern("outOfBounds");
    let (eb2, ep2) = b.create_region(
        RegionKind::ElseBody,
        &[ParamSpec::new(atom_arr_f.clone()), ParamSpec::new(f_int())],
    )?;
    let (_, g2) = b.emit_prim(
        eb2,
        PrimOp::ArrayGet,
        &[ep2[0], ep2[1]],
        f_oob_union(&mut it, ZirType::F64),
        sp(),
    )?;
    b.set_region_results(eb2, &[g2])?;
    let (eh2, _) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(oob)))),
            ParamSpec::new(atom_arr_f),
            ParamSpec::new(f_int()),
        ],
    )?;
    let (_, z2) = b.emit_const(eh2, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
    b.set_region_results(eh2, &[z2])?;
    let (_, o2) = b.emit_else_handle(
        r2,
        eb2,
        &[ElseArm {
            atom: oob,
            handler: eh2,
        }],
        None,
        &[arr2, j0],
        &[f_f64()],
        sp(),
    )?;
    b.set_region_results(r2, &[o2[0]])?;
    let _ = b.emit_return(r2, &[o2[0]], sp())?;
    let _ = b.add_function(it.intern("atom_elem_fn"), r2, true, sp())?;
    b.set_entry(f1);

    let mut m = b.finish();
    let rep = eliminate_bounds_checks(&mut m)?;
    assert_eq!(rep.cryptosafe_skipped, 1);
    assert_eq!(rep.elided_else_handles, 0);
    assert_eq!(count_else_handles(&m), 2);
    Ok(())
}
