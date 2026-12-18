//! Unit and edge-case tests for `fold_plan_exact` (`to_f32`, `push_f32`,
//! `exact_dot_f32`), `fold_plan_f32` (`CanonicalF32Tree::current_prefix`,
//! `NeumaierF32Tree`, `fold_f32_exact`), `fold_plan_exec`
//! (`CanonicalF64Tree::current_prefix`), and `fold_plan_lower` (`F32` carrier
//! inference, guarded `F64` `Theta`->`ParFold`, symmetric `Gt`/`Ne`/`Ge`/`Le`,
//! and static interval non-empty guards).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::{CANON_F32_NAN_BITS, CanonF64, Int};
use zed_span::Span;
use zed_zir::par_fold_flags::{self as pf, ParFoldFlags};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirType,
};

use crate::fold_plan::Determinism;
use crate::fold_plan_exact::{ExactF64Accumulator, exact_dot_f32};
use crate::fold_plan_exec::CanonicalF64Tree;
use crate::fold_plan_f32::{CanonicalF32Tree, NeumaierF32Tree, fold_f32_exact};
use crate::fold_plan_lower::apply_fold_plans;

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn exact_accumulator_to_f32_specials_subnormals_rounding_and_overflow() {
    assert_eq!(
        ExactF64Accumulator::identity().to_f32().to_bits(),
        (-0.0f32).to_bits()
    );

    let mut negz = ExactF64Accumulator::identity();
    negz.push_f32(-0.0);
    negz.push_f32(-0.0);
    assert_eq!(negz.to_f32().to_bits(), (-0.0f32).to_bits());
    negz.push_f32(0.0);
    assert_eq!(negz.to_f32().to_bits(), 0.0f32.to_bits());

    let mut pinf = ExactF64Accumulator::identity();
    pinf.push_f32(f32::INFINITY);
    assert_eq!(pinf.to_f32(), f32::INFINITY);

    let mut ninf = ExactF64Accumulator::identity();
    ninf.push_f32(f32::NEG_INFINITY);
    assert_eq!(ninf.to_f32(), f32::NEG_INFINITY);

    pinf.push_f32(f32::NEG_INFINITY);
    assert_eq!(pinf.to_f32().to_bits(), CANON_F32_NAN_BITS);

    let mut ovf_pos = ExactF64Accumulator::identity();
    ovf_pos.push_f32(f32::MAX);
    ovf_pos.push_f32(f32::MAX);
    assert_eq!(ovf_pos.to_f32(), f32::INFINITY);

    let mut ovf_neg = ExactF64Accumulator::identity();
    ovf_neg.push_f32(-f32::MAX);
    ovf_neg.push_f32(-f32::MAX);
    assert_eq!(ovf_neg.to_f32(), f32::NEG_INFINITY);

    let tiny = f32::from_bits(1);
    let mut sub = ExactF64Accumulator::identity();
    sub.push_f32(tiny);
    assert_eq!(sub.to_f32().to_bits(), 1);

    let max_sub = f32::from_bits(0x007f_ffff);
    let mut promo = ExactF64Accumulator::identity();
    promo.push_f32(max_sub);
    promo.push_f32(tiny);
    assert_eq!(promo.to_f32().to_bits(), 0x0080_0000);

    let mut carry = ExactF64Accumulator::identity();
    carry.push(f64::from(f32::from_bits(0x3fff_ffff)));
    carry.push(2.0_f64.powi(-24) + 2.0_f64.powi(-50));
    assert_eq!(carry.to_f32(), 2.0_f32);

    let xs = [1e10_f32, 1.0_f32, -1e10_f32, 0.25_f32];
    let rev = [0.25_f32, -1e10_f32, 1.0_f32, 1e10_f32];
    assert_eq!(fold_f32_exact(&xs, None), 1.25_f32);
    assert_eq!(
        fold_f32_exact(&rev, None).to_bits(),
        fold_f32_exact(&xs, None).to_bits()
    );
    assert_eq!(fold_f32_exact(&xs, Some(0.5_f32)), 1.75_f32);

    let a = [1e5_f32, 1.0_f32, -1e5_f32];
    let b = [1e5_f32, 3.5_f32, 1e5_f32];
    assert_eq!(exact_dot_f32(&a, &b), 3.5_f32);
}

#[test]
fn neumaier_f32_tree_and_canonical_prefix_scans() {
    let mut nt = NeumaierF32Tree::default();
    assert!(nt.is_empty());
    assert_eq!(nt.len(), 0);
    assert_eq!(nt.finish(), None);
    for &x in &[1.0_f32, 1e7_f32, -1e7_f32, 2.0_f32] {
        nt.push(x);
    }
    assert!(!nt.is_empty());
    assert_eq!(nt.len(), 4);
    assert_eq!(nt.finish(), Some(3.0_f32));

    let mut nt_inf = NeumaierF32Tree::new();
    nt_inf.push(f32::INFINITY);
    assert_eq!(nt_inf.finish(), Some(f32::INFINITY));

    let mut t32 = CanonicalF32Tree::new(|a, b| a + b);
    assert_eq!(t32.current_prefix(), None);
    t32.push(1.5_f32);
    assert_eq!(t32.current_prefix(), Some(1.5_f32));
    t32.push(2.5_f32);
    assert_eq!(t32.current_prefix(), Some(4.0_f32));

    let mut t64 = CanonicalF64Tree::new(|a, b| a + b);
    assert_eq!(t64.current_prefix(), None);
    t64.push(1.25_f64);
    assert_eq!(t64.current_prefix(), Some(1.25_f64));
    t64.push(2.75_f64);
    assert_eq!(t64.current_prefix(), Some(4.0_f64));
}

#[test]
fn fold_plan_lower_f64_guarded_symmetric_exit_and_static_interval_guards() -> TestRes {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let f64_f = EdgeFact::typed(ZirType::F64);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let arr_f64 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)));

    let mut b = ModuleBuilder::new();
    let (fid, rid, params) = b.begin_function(
        interner.intern("f64_guarded_ge1"),
        &[ParamSpec::new(arr_f64)],
        true,
        sp,
    )?;
    let arr = params[0];
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], int_f.clone(), sp)?;
    let (_, z0) = b.emit_const(rid, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, one) = b.emit_const(rid, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, fneg0) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f64_f.clone(), sp)?;
    let (_, pred) = b.emit_prim(rid, PrimOp::Ge, &[len, one], bool_f.clone(), sp)?;
    let (b_empty, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(b_empty, &[fneg0])?;
    let (b_loop, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[arr, tp[1]], f64_f.clone(), sp)?;
    let (_, nacc) = b.emit_prim(tb, PrimOp::Add, &[tp[0], elem], f64_f.clone(), sp)?;
    let (_, nidx) = b.emit_prim(tb, PrimOp::Add, &[tp[1], one], int_f.clone(), sp)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Gt, &[len, nidx], bool_f.clone(), sp)?;
    b.set_region_results(tb, &[cont, nacc, nidx])?;
    let (_, tout) = b.emit_theta(
        b_loop,
        tb,
        &[fneg0, z0],
        &[f64_f.clone(), int_f.clone()],
        sp,
    )?;
    b.set_region_results(b_loop, &[tout[0]])?;
    let (_, gout) = b.emit_gamma(rid, pred, &[], &[b_empty, b_loop], &[f64_f], sp)?;
    b.set_region_results(rid, &[gout[0]])?;
    b.set_entry(fid);
    let mut m = b.finish();
    let rep = apply_fold_plans(&mut m, Determinism::Nondeterministic)?;
    assert_eq!(rep.rewritten_thetas, 1);

    let mut b2 = ModuleBuilder::new();
    let arr_int = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let (fid2, rid2, p2) = b2.begin_function(
        interner.intern("int_static_pos_ne"),
        &[ParamSpec::new(arr_int)],
        true,
        sp,
    )?;
    let mut pos_len_f = int_f.clone();
    pos_len_f.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: Some(Int::one()),
            hi: None,
        }),
        ..DomainSummary::default()
    });
    let (_, len2) = b2.emit_prim(rid2, PrimOp::ArrayLen, &[p2[0]], pos_len_f, sp)?;
    let (_, z0_2) = b2.emit_const(rid2, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, one_2) = b2.emit_const(rid2, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (tb2, tp2) = b2.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
    )?;
    let (_, e2) = b2.emit_prim(tb2, PrimOp::ArrayGet, &[p2[0], tp2[1]], int_f.clone(), sp)?;
    let (_, na2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[0], e2], int_f.clone(), sp)?;
    let (_, ni2) = b2.emit_prim(tb2, PrimOp::Add, &[tp2[1], one_2], int_f.clone(), sp)?;
    let (_, c2) = b2.emit_prim(tb2, PrimOp::Ne, &[ni2, len2], bool_f, sp)?;
    b2.set_region_results(tb2, &[c2, na2, ni2])?;
    let (_, to2) = b2.emit_theta(
        rid2,
        tb2,
        &[z0_2, z0_2],
        &[int_f.clone(), int_f.clone()],
        sp,
    )?;
    b2.set_region_results(rid2, &[to2[0]])?;
    b2.set_entry(fid2);
    let mut m2 = b2.finish();
    let rep2 = apply_fold_plans(&mut m2, Determinism::BitIdentical)?;
    assert_eq!(rep2.rewritten_thetas, 1);

    let mut b3 = ModuleBuilder::new();
    let arr_f32 = EdgeFact::typed(ZirType::Array(Box::new(ZirType::F32)));
    let (fid3, rid3, p3) = b3.begin_function(
        interner.intern("par_fold_f32_reject_exact"),
        &[ParamSpec::new(arr_f32)],
        true,
        sp,
    )?;
    let bad_f = ParFoldFlags {
        op: pf::op::ADD,
        policy: pf::policy::EXACT_F64,
        carrier: pf::carrier::AUTO,
        empty_returns_atom: false,
    };
    let (_, fc3) = b3.emit_const(rid3, ConstVal::Int(Int::from(bad_f.encode())), int_f, sp)?;
    let (_, po3) = b3.emit_prim(
        rid3,
        PrimOp::ParFold,
        &[p3[0], fc3],
        EdgeFact::typed(ZirType::F32),
        sp,
    )?;
    b3.set_region_results(rid3, &[po3])?;
    b3.set_entry(fid3);
    let mut m3 = b3.finish();
    assert!(apply_fold_plans(&mut m3, Determinism::BitIdentical).is_err());
    Ok(())
}
