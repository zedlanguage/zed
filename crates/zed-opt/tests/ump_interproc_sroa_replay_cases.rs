//! Edge-case coverage tests for UMP-3A (`interproc_sroa` & `interproc_sroa_check`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_opt::{InterprocSroaConfig, sroa_interproc_aggregates};
use zed_span::Span;
use zed_verify::{
    InterprocSroaCertError, InterprocSroaEntry, InterprocSroaEntryKind, SroaAggShape,
    build_interproc_sroa_cert, extract_shape_from_make, verify_interproc_sroa_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, ModuleBuilder, NodeKind, ParamSpec, PrimOp,
    RegionKind, ZirType,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_atom(sym: SymId) -> EdgeFact {
    EdgeFact::typed(ZirType::Atom(Some(sym)))
}
fn f_tup(elems: &[ZirType]) -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(elems.to_vec()))
}

#[test]
fn replay_forged_loadparam_zero_calls_escape_and_subregions() -> TestRes {
    let mut interner = Interner::new();
    let f_unused = interner.intern("unused");
    let f_lp = interner.intern("uses_lp");
    let f_esc = interner.intern("escapes");
    let f_main = interner.intern("main");
    let tup1 = f_tup(&[ZirType::Int]);

    let mut b = ModuleBuilder::new();
    // unused(x: (int,)) -> int (0 call sites, 1-slot shape so arity delta == 0!)
    let (ur, up) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup1.clone())])?;
    let (_, uv) = b.emit_prim(ur, PrimOp::TupleGet(0), &[up[0]], f_int(), sp())?;
    b.set_region_results(ur, &[uv])?;
    let unused_id = b.add_function(f_unused, ur, false, sp())?;

    // uses_lp(x: (int,)) -> uses LoadParam(0)
    let (lr, lp) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup1.clone())])?;
    let (_, lp0) = b.emit_node(
        lr,
        NodeKind::LoadParam { index: 0 },
        &[],
        std::slice::from_ref(&tup1),
        sp(),
    )?;
    let (_, lv) = b.emit_prim(lr, PrimOp::TupleGet(0), &[lp[0]], f_int(), sp())?;
    let (_, _) = b.emit_prim(lr, PrimOp::TupleGet(0), &[lp0[0]], f_int(), sp())?;
    b.set_region_results(lr, &[lv])?;
    let lp_id = b.add_function(f_lp, lr, false, sp())?;

    // escapes(x: (int,)) -> returns x directly (escapes via region result!)
    let (er, ep) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup1.clone())])?;
    b.set_region_results(er, &[ep[0]])?;
    let esc_id = b.add_function(f_esc, er, false, sp())?;

    // main with a Lambda subregion + calls to lp_id and esc_id
    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let (lam_r, lam_p) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lam_r, &[lam_p[0]])?;
    let fn_ty = EdgeFact::typed(ZirType::Function {
        params: vec![ZirType::Int],
        results: vec![ZirType::Int],
    });
    let (_, _lam) = b.emit_lambda(mr, lam_r, 1, 1, &[], fn_ty, sp())?;
    let (_, c1) = b.emit_const(mr, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, t1) = b.emit_prim(mr, PrimOp::TupleMake, &[c1], tup1.clone(), sp())?;
    let (_, o1) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(lp_id),
        },
        &[t1],
        &[f_int()],
        sp(),
    )?;
    let (_, o2) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(esc_id),
        },
        &[t1],
        &[tup1],
        sp(),
    )?;
    let (_, e0) = b.emit_prim(mr, PrimOp::TupleGet(0), &[o2[0]], f_int(), sp())?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[o1[0], e0], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let m = b.finish();

    // Forged cert 1: zero call sites on Param
    let c1 = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: unused_id,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c1),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // Forged cert 2: zero call sites on Return
    let c2 = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: unused_id,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c2),
        Err(InterprocSroaCertError::CallSiteMismatch { .. })
    ));

    // Forged cert 3: LoadParam on scalarized param
    let c3 = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: lp_id,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c3),
        Err(InterprocSroaCertError::LeakedAggregateHandle { .. })
    ));

    // Forged cert 4: Aggregate escapes via region result
    let c4 = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: esc_id,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c4),
        Err(InterprocSroaCertError::LeakedAggregateHandle { .. })
    ));
    Ok(())
}

#[test]
fn merge_field_fact_clears_differing_domains() -> TestRes {
    let mut interner = Interner::new();
    let f_cal = interner.intern("cal_dom");
    let f_main = interner.intern("main");
    let tup1 = f_tup(&[ZirType::Int]);

    let mut b = ModuleBuilder::new();
    let (cr, cp) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup1.clone())])?;
    let (_, v0) = b.emit_prim(cr, PrimOp::TupleGet(0), &[cp[0]], f_int(), sp())?;
    b.set_region_results(cr, &[v0])?;
    let cal_id = b.add_function(f_cal, cr, false, sp())?;

    let (mr, _) = b.create_region(RegionKind::Function, &[])?;
    let mut f1 = f_int();
    f1.domain = Some(DomainSummary {
        finite_set: Some(vec![Int::from(5_i64)]),
        ..DomainSummary::default()
    });
    let mut f2 = f_int();
    f2.domain = Some(DomainSummary {
        finite_set: Some(vec![Int::from(25_i64)]),
        ..DomainSummary::default()
    });
    let (_, a) = b.emit_const(mr, ConstVal::Int(Int::from(5_i64)), f1, sp())?;
    let (_, c) = b.emit_const(mr, ConstVal::Int(Int::from(25_i64)), f2, sp())?;
    let (_, t1) = b.emit_prim(mr, PrimOp::TupleMake, &[a], tup1.clone(), sp())?;
    let (_, t2) = b.emit_prim(mr, PrimOp::TupleMake, &[c], tup1, sp())?;
    let (_, o1) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cal_id),
        },
        &[t1],
        &[f_int()],
        sp(),
    )?;
    let (_, o2) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(cal_id),
        },
        &[t2],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[o1[0], o2[0]], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);

    let mut m = b.finish();
    let res = sroa_interproc_aggregates(&mut m, &interner, &InterprocSroaConfig::release())?;
    assert_eq!(res.stats.params_scalarized, 1);
    Ok(())
}

#[test]
fn coverage_topoff_disabled_dup_keys_nonproj_and_replay_mismatches() -> TestRes {
    let mut interner = Interner::new();
    let sx = interner.intern("x");
    let f_ret0 = interner.intern("ret_zero_calls");
    let f_badp = interner.intern("bad_param_arg");
    let f_nonp = interner.intern("nonproj_use");
    let f_main = interner.intern("main");
    let tup1 = f_tup(&[ZirType::Int]);

    let mut b = ModuleBuilder::new();
    // ret_zero_calls() -> (1,) with 0 call sites
    let (r0, _) = b.create_region(RegionKind::Function, &[])?;
    let (_, c1) = b.emit_const(r0, ConstVal::Int(Int::from(1_i64)), f_int(), sp())?;
    let (_, rt1) = b.emit_prim(r0, PrimOp::TupleMake, &[c1], tup1.clone(), sp())?;
    b.set_region_results(r0, &[rt1])?;
    let ret0_id = b.add_function(f_ret0, r0, false, sp())?;

    // bad_param_arg(p) -> p.0 (called with a RegionParam / ConstInt, NOT TupleMake)
    let (bp_r, bp_p) =
        b.create_region(RegionKind::Function, &[ParamSpec::new(EdgeFact::unknown())])?;
    let (_, bp_v) = b.emit_prim(bp_r, PrimOp::TupleGet(0), &[bp_p[0]], f_int(), sp())?;
    b.set_region_results(bp_r, &[bp_v])?;
    let badp_id = b.add_function(f_badp, bp_r, false, sp())?;

    // nonproj_use(p) -> p + p (non-projection use of aggregate)
    let (np_r, np_p) = b.create_region(RegionKind::Function, &[ParamSpec::new(tup1.clone())])?;
    let (_, np_v) = b.emit_prim(np_r, PrimOp::Add, &[np_p[0], np_p[0]], f_int(), sp())?;
    b.set_region_results(np_r, &[np_v])?;
    let nonp_id = b.add_function(f_nonp, np_r, false, sp())?;

    // main(arg: int) with duplicate-key RecordMake/MapMake + calls
    let (mr, mp) = b.create_region(RegionKind::Function, &[ParamSpec::new(f_int())])?;
    let (_, kx) = b.emit_const(mr, ConstVal::Atom(sx), f_atom(sx), sp())?;
    let (dup_rec_n, _) = b.emit_prim(
        mr,
        PrimOp::RecordMake,
        &[kx, mp[0], kx, mp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (dup_map_n, _) = b.emit_prim(
        mr,
        PrimOp::MapMake,
        &[kx, mp[0], kx, mp[0]],
        EdgeFact::unknown(),
        sp(),
    )?;
    let (_, t1) = b.emit_prim(mr, PrimOp::TupleMake, &[mp[0]], tup1, sp())?;
    let (_, o1) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(badp_id),
        },
        &[mp[0]],
        &[f_int()],
        sp(),
    )?;
    let (_, o2) = b.emit_node(
        mr,
        NodeKind::Apply {
            target: ApplyTarget::Direct(nonp_id),
        },
        &[t1],
        &[f_int()],
        sp(),
    )?;
    let (_, sum) = b.emit_prim(mr, PrimOp::Add, &[o1[0], o2[0]], f_int(), sp())?;
    b.set_region_results(mr, &[sum])?;
    let main_id = b.add_function(f_main, mr, true, sp())?;
    b.set_entry(main_id);
    let mut m = b.finish();

    // Hit duplicate-key RecordMake / MapMake in extract_shape_from_make
    assert!(extract_shape_from_make(&m, dup_rec_n).is_none());
    assert!(extract_shape_from_make(&m, dup_map_n).is_none());

    // Hit disabled() in mod.rs
    let dis = sroa_interproc_aggregates(&mut m, &interner, &InterprocSroaConfig::disabled())?;
    assert!(!dis.stats.changed());

    // Hit nonproj_use & RegionParam arg in analyze.rs + scan.rs
    let noop = sroa_interproc_aggregates(&mut m, &interner, &InterprocSroaConfig::release())?;
    assert!(!noop.stats.changed());

    // Forged cert: Return with zero call sites -> InvalidEntry
    let c_ret0 = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: ret0_id,
            kind: InterprocSroaEntryKind::Return {
                result_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c_ret0),
        Err(InterprocSroaCertError::InvalidEntry { .. })
    ));

    // Forged cert: Param called with RegionParam (non-aggregate) -> CallSiteMismatch
    let c_badp = build_interproc_sroa_cert(
        &m,
        &m,
        &interner,
        vec![InterprocSroaEntry {
            func: badp_id,
            kind: InterprocSroaEntryKind::Param {
                param_index: 0,
                shape: SroaAggShape::Tuple(1),
            },
        }],
    )?;
    assert!(matches!(
        verify_interproc_sroa_cert(&m, &m, &interner, &c_badp),
        Err(InterprocSroaCertError::CallSiteMismatch { .. })
    ));
    Ok(())
}
