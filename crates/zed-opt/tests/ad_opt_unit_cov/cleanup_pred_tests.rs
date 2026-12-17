//! Exhaustive unit tests for [`super::cleanup_pred`]:
//! - `is_dce_safe_node` (out-of-bounds `NodeId`, impure outputs, `Const`/`LoadParam`/
//!   `Lambda`, DCE-safe `PrimOp`s vs unsafe `PrimOp::Div` vs non-pure `Apply`/`Return`),
//! - `same_edge_type` (equal types, unequal types, out-of-bounds `ValueId`),
//! - `is_const_zero` and `is_const_one` (`F64`, `F32`, `Rat`, `Int`, non-numeric, missing),
//! - `any_atom_union` and `has_atom_union` (`Atom`, `Unknown`, `Union`, `Tuple`,
//!   `Record`, `Array`, `Set`, `Range`, `Map`, and plain scalar `ZirType`s).

#![forbid(unsafe_code)]

use std::error::Error;

use crate::{AdOptConfig, optimize_ad_module};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int, Rat};
use zed_span::Span;

fn sp() -> Span {
    Span::synthetic()
}
fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, NodeId, ParamSpec, PrimOp, Purity, RegionKind,
    ValueId, ZirType,
};

use super::cleanup_pred::{
    any_atom_union, has_atom_union, is_const_one, is_const_zero, is_dce_safe_node, same_edge_type,
};

type TestRes = Result<(), Box<dyn Error>>;

#[test]
fn cleanup_pred_dce_safety_and_edge_type_predicates() -> TestRes {
    let mut interner = Interner::new();
    let syn = Span::synthetic();
    let f64_f = EdgeFact::typed(ZirType::F64);
    let int_f = EdgeFact::typed(ZirType::Int);
    let impure_f = EdgeFact::typed(ZirType::F64).with_purity(Purity::Impure);
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::F64],
        results: vec![ZirType::F64],
    });
    let atom_sym = interner.intern("tag");

    let mut b = ModuleBuilder::new();
    let (fid, r0, ps) = b.begin_function(
        interner.intern("dce_probe"),
        &[ParamSpec::new(f64_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        syn,
    )?;
    b.set_entry(fid);

    let (c_nid, c_val) = b.emit_const(r0, ConstVal::F64(CanonF64::new(1.0)), f64_f.clone(), syn)?;
    let (lp_nid, _) = b.emit_load_param(r0, 0, f64_f.clone(), syn)?;
    let (lr, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f64_f.clone())])?;
    b.set_region_results(lr, &lp)?;
    let (lam_nid, _) = b.emit_lambda(r0, lr, 1, 1, &[], fn_f, syn)?;

    let (add_nid, add_v) = b.emit_prim(r0, PrimOp::Add, &[ps[0], c_val], f64_f.clone(), syn)?;
    let (div_nid, _) = b.emit_prim(r0, PrimOp::Div, &[ps[0], c_val], f64_f.clone(), syn)?;
    let (imp_nid, _) = b.emit_prim(r0, PrimOp::Mul, &[ps[0], c_val], impure_f, syn)?;
    let (aw_nid, aw_v) = b.emit_prim(
        r0,
        PrimOp::AtomWrap(atom_sym),
        &[ps[0]],
        EdgeFact::typed(ZirType::Atom(Some(atom_sym))),
        syn,
    )?;
    let (app_nid, app_outs) = b.emit_apply(
        r0,
        ApplyTarget::Direct(fid),
        &[add_v, ps[1]],
        std::slice::from_ref(&f64_f),
        syn,
    )?;
    let ret_nid = b.emit_return(r0, &app_outs, syn)?;
    b.set_region_results(r0, &app_outs)?;
    let m = b.finish();

    assert!(!is_dce_safe_node(&m, NodeId(9999)));
    assert!(is_dce_safe_node(&m, c_nid));
    assert!(is_dce_safe_node(&m, lp_nid));
    assert!(is_dce_safe_node(&m, lam_nid));
    assert!(is_dce_safe_node(&m, add_nid));
    assert!(is_dce_safe_node(&m, aw_nid));
    assert!(!is_dce_safe_node(&m, div_nid));
    assert!(!is_dce_safe_node(&m, imp_nid));
    assert!(!is_dce_safe_node(&m, app_nid));
    assert!(!is_dce_safe_node(&m, ret_nid));

    assert!(same_edge_type(&m, ps[0], c_val));
    assert!(!same_edge_type(&m, ps[0], ps[1]));
    assert!(!same_edge_type(&m, ps[0], ValueId(9999)));
    assert!(!same_edge_type(&m, ValueId(9999), ps[0]));

    assert!(!any_atom_union(&m, &[]));
    assert!(!any_atom_union(&m, &[ps[0], ps[1], ValueId(9999)]));
    assert!(any_atom_union(&m, &[ps[0], aw_v]));
    Ok(())
}

#[test]
fn cleanup_pred_zero_one_constants_and_atom_union_types() {
    let mut consts = FastHashMap::default();
    let v_f64_0 = ValueId(0);
    let v_f64_1 = ValueId(1);
    let v_f32_0 = ValueId(2);
    let v_f32_1 = ValueId(3);
    let v_rat_0 = ValueId(4);
    let v_rat_1 = ValueId(5);
    let v_int_0 = ValueId(6);
    let v_int_1 = ValueId(7);
    let v_bool = ValueId(8);
    let v_miss = ValueId(99);

    consts.insert(v_f64_0, ConstVal::F64(CanonF64::new(0.0)));
    consts.insert(v_f64_1, ConstVal::F64(CanonF64::new(1.0)));
    consts.insert(v_f32_0, ConstVal::F32(CanonF32::new(0.0)));
    consts.insert(v_f32_1, ConstVal::F32(CanonF32::new(1.0)));
    consts.insert(v_rat_0, ConstVal::Rat(Rat::zero()));
    consts.insert(v_rat_1, ConstVal::Rat(Rat::one()));
    consts.insert(v_int_0, ConstVal::Int(Int::zero()));
    consts.insert(v_int_1, ConstVal::Int(Int::one()));
    consts.insert(v_bool, ConstVal::Bool(false));

    for z in [v_f64_0, v_f32_0, v_rat_0, v_int_0] {
        assert!(is_const_zero(&consts, z));
        assert!(!is_const_one(&consts, z));
    }
    for o in [v_f64_1, v_f32_1, v_rat_1, v_int_1] {
        assert!(is_const_one(&consts, o));
        assert!(!is_const_zero(&consts, o));
    }
    for other in [v_bool, v_miss] {
        assert!(!is_const_zero(&consts, other));
        assert!(!is_const_one(&consts, other));
    }

    assert!(has_atom_union(&ZirType::Atom(None)));
    assert!(has_atom_union(&ZirType::Atom(Some(SymId(1)))));
    assert!(has_atom_union(&ZirType::Unknown));
    assert!(has_atom_union(&ZirType::Union(vec![
        ZirType::F64,
        ZirType::Atom(None),
    ])));
    assert!(!has_atom_union(&ZirType::Union(vec![
        ZirType::F64,
        ZirType::Int,
    ])));
    assert!(has_atom_union(&ZirType::Tuple(vec![
        ZirType::Int,
        ZirType::Unknown,
    ])));
    assert!(!has_atom_union(&ZirType::Tuple(vec![
        ZirType::Int,
        ZirType::F64,
    ])));
    assert!(has_atom_union(&ZirType::Record(vec![
        (SymId(1), ZirType::Int),
        (SymId(2), ZirType::Atom(None)),
    ])));
    assert!(!has_atom_union(&ZirType::Record(vec![(
        SymId(1),
        ZirType::F64,
    )])));
    assert!(has_atom_union(&ZirType::Array(Box::new(ZirType::Atom(
        None
    )))));
    assert!(!has_atom_union(&ZirType::Set(Box::new(ZirType::Int))));
    assert!(has_atom_union(&ZirType::Range(Box::new(ZirType::Unknown))));
    assert!(has_atom_union(&ZirType::Map(
        Box::new(ZirType::Str),
        Box::new(ZirType::Atom(None)),
    )));
    assert!(!has_atom_union(&ZirType::Map(
        Box::new(ZirType::Str),
        Box::new(ZirType::Int),
    )));
    assert!(!has_atom_union(&ZirType::F64));
    assert!(!has_atom_union(&ZirType::Unit));
}

#[path = "ad_opt_cov_extra.rs"]
mod ad_opt_cov_extra;
#[path = "ad_opt_cov_par_scalar.rs"]
mod ad_opt_cov_par_scalar;

#[path = "ad_opt_cov_closure.rs"]
mod ad_opt_cov_closure;

#[test]
fn cov_tuple_eta_and_unknown_record_negatives() {
    // Exercise match_tuple_eta negative returns and RecordGet/RecordWith on unknown param record.
    let mut b = ModuleBuilder::new();
    let f64_t = ef(ZirType::F64);
    let tup2 = ZirType::Tuple(vec![ZirType::F64, ZirType::F64]);
    let tup1 = ZirType::Tuple(vec![ZirType::F64]);
    let rec_ty = ZirType::Record(vec![(SymId(10), ZirType::F64)]);
    let (_, body, ps) = b
        .begin_function(
            SymId(7),
            &[
                ParamSpec::new(ef(tup2.clone())),
                ParamSpec::new(ef(rec_ty.clone())),
                ParamSpec::new(f64_t.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    let g0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[ps[0]], f64_t.clone(), sp())
        .expect("g0")
        .1;
    let g1 = b
        .emit_prim(body, PrimOp::TupleGet(1), &[ps[0]], f64_t.clone(), sp())
        .expect("g1")
        .1;
    let swapped = b
        .emit_prim(body, PrimOp::TupleMake, &[g1, g0], ef(tup2), sp())
        .expect("sw")
        .1;
    let short_t = b
        .emit_prim(body, PrimOp::TupleMake, &[g0], ef(tup1), sp())
        .expect("sh")
        .1;
    let rw_new = b
        .emit_prim(
            body,
            PrimOp::RecordWith(SymId(10)),
            &[ps[1], ps[2]],
            ef(rec_ty),
            sp(),
        )
        .expect("rwn")
        .1;
    let rg_unk = b
        .emit_prim(body, PrimOp::RecordGet(SymId(11)), &[ps[1]], f64_t, sp())
        .expect("rgu")
        .1;
    b.set_region_results(body, &[swapped, short_t, rw_new, rg_unk])
        .expect("res");
    let m = b.finish();
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt");
    assert_eq!(res.stats.tuple_projections_folded, 0);
}
