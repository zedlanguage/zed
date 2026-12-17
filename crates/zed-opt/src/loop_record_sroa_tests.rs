//! Unit tests for `loop_record_sroa`.

use std::error::Error;

use zed_intern::Interner;
use zed_span::Span;
use zed_zir::{ModuleBuilder, ParamSpec, RegionKind, ZirError};

use super::*;

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn iv(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn p(fact: EdgeFact) -> ParamSpec {
    ParamSpec { name: None, fact }
}

fn rec_fact(fields: Vec<(SymId, ZirType)>) -> EdgeFact {
    EdgeFact::typed(ZirType::Record(fields))
}

#[test]
fn direct_record_make_folds_and_eliminates() -> Res {
    let mut interner = Interner::new();
    let (kx, ky) = (interner.intern("x"), interner.intern("y"));
    let mut b = ModuleBuilder::new();
    let params = [p(iv(1, 10)), p(iv(2, 20))];
    let (fid, root, pv) = b.begin_function(interner.intern("f"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, kx_v) = b.emit_const(
        root,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, ky_v) = b.emit_const(
        root,
        ConstVal::Atom(ky),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let rf = rec_fact(vec![(kx, ZirType::Int), (ky, ZirType::Int)]);
    let (_, rec) = b.emit_prim(
        root,
        PrimOp::RecordMake,
        &[kx_v, pv[0], ky_v, pv[1]],
        rf,
        sp(),
    )?;
    let (_, gx) = b.emit_prim(
        root,
        PrimOp::RecordGet(kx),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, gy) = b.emit_prim(
        root,
        PrimOp::RecordGet(ky),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, sum) = b.emit_prim(
        root,
        PrimOp::Add,
        &[gx, gy],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[sum])?;
    let mut m = b.finish();

    let rep = sroa_loop_records(&mut m)?;
    assert!(rep.changed());
    assert_eq!(rep.record_gets_folded, 2);
    assert_eq!(rep.record_makes_eliminated, 1);
    assert_eq!(rep.gammas_split, 0);
    // Idempotent on second run.
    let rep2 = sroa_loop_records(&mut m)?;
    assert!(!rep2.changed());
    Ok(())
}

#[test]
fn direct_escaping_record_folds_get_but_keeps_make() -> Res {
    let mut interner = Interner::new();
    let kx = interner.intern("x");
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(interner.intern("esc"), &[p(iv(0, 5))], true, sp())?;
    b.set_entry(fid);
    let (_, kx_v) = b.emit_const(
        root,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let rf = rec_fact(vec![(kx, ZirType::Int)]);
    let (_, rec) = b.emit_prim(root, PrimOp::RecordMake, &[kx_v, pv[0]], rf.clone(), sp())?;
    let (_, gx) = b.emit_prim(
        root,
        PrimOp::RecordGet(kx),
        &[rec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, _dead) = b.emit_prim(root, PrimOp::RecordMake, &[kx_v, gx], rf, sp())?;
    b.set_region_results(root, &[rec])?;
    let mut m = b.finish();

    let rep = sroa_loop_records(&mut m)?;
    assert_eq!(rep.record_gets_folded, 1);
    assert_eq!(rep.record_makes_eliminated, 1); // only _dead eliminated; `rec` kept
    Ok(())
}

#[test]
fn direct_malformed_and_crypto_and_repr_conflict_bailouts() -> Res {
    let mut interner = Interner::new();
    let kx = interner.intern("x");
    let mut b = ModuleBuilder::new();
    // 1. Cryptosafe function skipped.
    let (cfid, croot, cpv) =
        b.begin_function(interner.intern("crypto"), &[p(iv(0, 5))], true, sp())?;
    b.record_cryptosafe(cfid);
    let (_, ckx) = b.emit_const(
        croot,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let rf = rec_fact(vec![(kx, ZirType::Int)]);
    let (_, crec) = b.emit_prim(croot, PrimOp::RecordMake, &[ckx, cpv[0]], rf.clone(), sp())?;
    let (_, cgx) = b.emit_prim(
        croot,
        PrimOp::RecordGet(kx),
        &[crec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(croot, &[cgx])?;

    // 2. Duplicate keys, odd arity, non-atom key, repr conflict.
    let (fid, root, pv) = b.begin_function(
        interner.intern("bad"),
        &[p(iv(0, 5)), p(EdgeFact::typed(ZirType::Str))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, kx_v) = b.emit_const(
        root,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, r_dup) = b.emit_prim(
        root,
        PrimOp::RecordMake,
        &[kx_v, pv[0], kx_v, pv[0]],
        rf.clone(),
        sp(),
    )?;
    // Construct a valid 2-arg RecordMake, then truncate to odd arity after the valid-ZIR check
    // so both `validate_module` (fail-closed ArityMismatch) and `sroa_loop_records_validated` are tested.
    let (r_odd_node, r_odd) =
        b.emit_prim(root, PrimOp::RecordMake, &[kx_v, pv[0]], rf.clone(), sp())?;
    let (_, r_nonatom) =
        b.emit_prim(root, PrimOp::RecordMake, &[pv[0], pv[0]], rf.clone(), sp())?;
    // Repr conflict: field is Str (HeapRc), RecordGet output is Int with i64 domain (UnboxedScalar).
    let (_, r_rc) = b.emit_prim(root, PrimOp::RecordMake, &[kx_v, pv[1]], rf, sp())?;
    let (_, g_rc) = b.emit_prim(root, PrimOp::RecordGet(kx), &[r_rc], iv(0, 5), sp())?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::TupleMake,
        &[r_dup, r_odd, r_nonatom, g_rc],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let mut m = b.finish();

    let rep = sroa_loop_records(&mut m)?;
    assert!(!rep.changed());

    if let Some(node) = m.nodes.get_mut(r_odd_node) {
        node.inputs.len = 1;
    }
    assert_eq!(m.node_inputs(r_odd_node).map(<[ValueId]>::len), Some(1));
    assert!(matches!(
        sroa_loop_records(&mut m),
        Err(ZirError::ArityMismatch { .. })
    ));
    assert!(!sroa_loop_records_validated(&mut m).changed());
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum GVar {
    HappyMulti,
    HappyPrimBounds,
    MixedTypeSlot,
    UnboundedInt,
    EscapingResult,
    NonGetConsumer,
    BinaryConsumer,
    NoConsumer,
    ImpureGamma,
    TwoOutGamma,
    ParamBranchRes,
    SharedBranchMake,
    MissingField,
    TooManyFields,
    ProjReprConflict,
}

fn build_gamma(v: GVar) -> Result<ZirModule, Box<dyn Error>> {
    let mut interner = Interner::new();
    let (kx, ky) = (interner.intern("x"), interner.intern("y"));
    let mut b = ModuleBuilder::new();
    let int_f = if v == GVar::UnboundedInt {
        EdgeFact::typed(ZirType::Int)
    } else {
        iv(1, 10)
    };
    let params = [
        p(EdgeFact::typed(ZirType::Bool)),
        p(int_f.clone()),
        p(EdgeFact::typed(ZirType::Str)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("g"), &params, true, sp())?;
    b.set_entry(fid);
    let rf = rec_fact(vec![(kx, ZirType::Int), (ky, ZirType::Str)]);
    let br_ps = [p(int_f.clone()), p(EdgeFact::typed(ZirType::Str))];

    let mut brs = Vec::new();
    let extra_syms: Vec<SymId> = (0..=MAX_RECORD_SROA_FIELDS)
        .map(|i| interner.intern(&format!("f{i}")))
        .collect();

    for br_idx in 0..2 {
        let (br, bp) = b.create_region(RegionKind::GammaBranch, &br_ps)?;
        let (_, kx_v) = b.emit_const(
            br,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let (_, ky_v) = b.emit_const(
            br,
            ConstVal::Atom(ky),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let xval = if v == GVar::HappyPrimBounds && br_idx == 1 {
            let (_, one) = b.emit_const(br, ConstVal::Int(Int::from(1)), iv(1, 1), sp())?;
            // Pure prim output without explicit domain triggers `prim_int_bounds` fallback.
            b.emit_prim(
                br,
                PrimOp::Add,
                &[bp[0], one],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?
            .1
        } else if v == GVar::MixedTypeSlot && br_idx == 1 {
            bp[1] // Str in branch 1 vs Int in branch 0 -> common_ty Unknown
        } else {
            bp[0]
        };
        if v == GVar::ParamBranchRes && br_idx == 1 {
            b.set_region_results(br, &[bp[1]])?;
        } else if v == GVar::TooManyFields {
            let mut mins = Vec::new();
            for &sym in &extra_syms {
                let (_, kv) = b.emit_const(
                    br,
                    ConstVal::Atom(sym),
                    EdgeFact::typed(ZirType::Atom(None)),
                    sp(),
                )?;
                mins.push(kv);
                mins.push(bp[0]);
            }
            let (_, r) = b.emit_prim(br, PrimOp::RecordMake, &mins, rf.clone(), sp())?;
            b.set_region_results(br, &[r])?;
        } else if v == GVar::MissingField && br_idx == 1 {
            let (_, r) = b.emit_prim(br, PrimOp::RecordMake, &[kx_v, xval], rf.clone(), sp())?;
            b.set_region_results(br, &[r])?;
        } else {
            let (_, r) = b.emit_prim(
                br,
                PrimOp::RecordMake,
                &[kx_v, xval, ky_v, bp[1]],
                rf.clone(),
                sp(),
            )?;
            if v == GVar::SharedBranchMake && br_idx == 0 {
                let (_, _u) = b.emit_prim(
                    br,
                    PrimOp::ArrayLen,
                    &[r],
                    EdgeFact::typed(ZirType::Int),
                    sp(),
                )?;
            }
            if v == GVar::TwoOutGamma {
                b.set_region_results(br, &[r, bp[0]])?;
            } else {
                b.set_region_results(br, &[r])?;
            }
        }
        brs.push(br);
    }

    let g_fact = if v == GVar::ImpureGamma {
        EdgeFact::typed(rf.ty.clone()).with_purity(Purity::Impure)
    } else {
        rf.clone()
    };
    let out_facts = if v == GVar::TwoOutGamma {
        vec![g_fact, EdgeFact::typed(ZirType::Int)]
    } else {
        vec![g_fact]
    };
    let (_, g_outs) = b.emit_gamma(root, pv[0], &[pv[1], pv[2]], &brs, &out_facts, sp())?;
    let g_rec = g_outs[0];

    let ret = match v {
        GVar::EscapingResult => g_rec,
        GVar::NoConsumer => pv[1],
        GVar::NonGetConsumer => {
            b.emit_prim(
                root,
                PrimOp::ArrayLen,
                &[g_rec],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?
            .1
        }
        GVar::BinaryConsumer => {
            b.emit_prim(
                root,
                PrimOp::TupleMake,
                &[g_rec, g_rec],
                EdgeFact::typed(ZirType::Unknown),
                sp(),
            )?
            .1
        }
        GVar::TooManyFields => {
            let mut last = pv[1];
            for &sym in &extra_syms {
                last = b
                    .emit_prim(
                        root,
                        PrimOp::RecordGet(sym),
                        &[g_rec],
                        EdgeFact::typed(ZirType::Int),
                        sp(),
                    )?
                    .1;
            }
            last
        }
        GVar::ProjReprConflict => {
            // `ky` is Str (HeapRc), projection claims UnboxedScalar Int -> conflict.
            b.emit_prim(root, PrimOp::RecordGet(ky), &[g_rec], iv(0, 5), sp())?
                .1
        }
        _ => {
            let (_, gx) = b.emit_prim(
                root,
                PrimOp::RecordGet(kx),
                &[g_rec],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?;
            let (_, gx2) = b.emit_prim(
                root,
                PrimOp::RecordGet(kx),
                &[g_rec],
                EdgeFact::typed(ZirType::Int),
                sp(),
            )?;
            let (_, gy) = b.emit_prim(
                root,
                PrimOp::RecordGet(ky),
                &[g_rec],
                EdgeFact::typed(ZirType::Str),
                sp(),
            )?;
            b.emit_prim(
                root,
                PrimOp::TupleMake,
                &[gx, gx2, gy],
                EdgeFact::typed(ZirType::Unknown),
                sp(),
            )?
            .1
        }
    };
    b.set_region_results(root, &[ret])?;
    Ok(b.finish())
}

#[test]
fn gamma_record_sroa_happy_variants() -> Res {
    for v in [
        GVar::HappyMulti,
        GVar::HappyPrimBounds,
        GVar::MixedTypeSlot,
        GVar::UnboundedInt,
    ] {
        let mut m = build_gamma(v)?;
        let rep = sroa_loop_records(&mut m)?;
        assert_eq!(rep.gammas_split, 1);
        assert_eq!(rep.record_makes_eliminated, 2);
        assert_eq!(rep.record_gets_folded, 3);
    }
    Ok(())
}

#[test]
fn gamma_record_sroa_bailout_variants() -> Res {
    for v in [
        GVar::EscapingResult,
        GVar::NonGetConsumer,
        GVar::BinaryConsumer,
        GVar::NoConsumer,
        GVar::ImpureGamma,
        GVar::TwoOutGamma,
        GVar::ParamBranchRes,
        GVar::SharedBranchMake,
        GVar::MissingField,
        GVar::TooManyFields,
        GVar::ProjReprConflict,
    ] {
        let mut m = build_gamma(v)?;
        let rep = sroa_loop_records(&mut m)?;
        assert_eq!(rep.gammas_split, 0);
    }
    Ok(())
}

#[test]
fn invalid_module_returns_error() {
    let mut m = ZirModule {
        entry: Some(zed_zir::FuncId(99)),
        ..ZirModule::default()
    };
    assert!(sroa_loop_records(&mut m).is_err());
}

#[test]
fn rec_fuse_analyze_rec_pre_gamma_self_call_rejected() -> Result<(), Box<dyn std::error::Error>> {
    use crate::rec_fuse::analyze::AnalyzeIdx;
    use crate::rec_fuse::analyze_rec::detect_trmc_list;
    use zed_intern::SymId;
    use zed_zir::{ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, RegionKind, ZirType};
    let (fi, fb, s) = (
        EdgeFact::typed(ZirType::Int),
        EdgeFact::typed(ZirType::Bool),
        zed_span::Span::synthetic(),
    );
    let mut b = ModuleBuilder::new();
    let (r2, pv2) = b.create_region(RegionKind::Function, &[ParamSpec::new(fb)])?;
    let f2 = b.add_function(SymId(12), r2, true, s)?;
    let fs = std::slice::from_ref(&fi);
    b.emit_apply(r2, ApplyTarget::Direct(f2), &[pv2[0]], fs, s)?;
    let (d0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, v0) = b.emit_const(d0, ConstVal::Int(zed_num::Int::from(0)), fi.clone(), s)?;
    b.set_region_results(d0, &[v0])?;
    let (d1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, rc2) = b.emit_apply(d1, ApplyTarget::Direct(f2), &[pv2[0]], fs, s)?;
    b.set_region_results(d1, &[rc2[0]])?;
    let (_, g2) = b.emit_gamma(r2, pv2[0], &[], &[d0, d1], &[fi], s)?;
    b.set_region_results(r2, &[g2[0]])?;
    let m = b.finish();
    assert!(detect_trmc_list(&m, &AnalyzeIdx::build(&m)?, f2).is_none());
    Ok(())
}
