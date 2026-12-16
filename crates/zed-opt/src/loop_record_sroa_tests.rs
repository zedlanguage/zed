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
fn nested_region_consumers_and_non_prim_int_bounds_covered() -> Res {
    let mut interner = Interner::new();
    let kx = interner.intern("x");
    let mut b = ModuleBuilder::new();
    let params = [
        p(EdgeFact::typed(ZirType::Bool)),
        p(EdgeFact::typed(ZirType::Int)),
    ];
    let (fid, root, pv) = b.begin_function(interner.intern("nest"), &params, true, sp())?;
    b.set_entry(fid);
    let (_, kx_v) = b.emit_const(
        root,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let rf = rec_fact(vec![(kx, ZirType::Int)]);

    // 1. Direct RecordMake consumed inside a nested Gamma branch (covers push_child_regions).
    let (_, drec) = b.emit_prim(root, PrimOp::RecordMake, &[kx_v, pv[1]], rf.clone(), sp())?;
    let (nb0, nbp0) = b.create_region(RegionKind::GammaBranch, &[p(rf.clone())])?;
    let (_, ng0) = b.emit_prim(
        nb0,
        PrimOp::RecordGet(kx),
        &[nbp0[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(nb0, &[ng0])?;
    let (nb1, _nbp1) = b.create_region(RegionKind::GammaBranch, &[p(rf.clone())])?;
    let (_, ng1) = b.emit_prim(
        nb1,
        PrimOp::RecordGet(kx),
        &[drec],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(nb1, &[ng1])?;
    let (_, nout) = b.emit_gamma(
        root,
        pv[0],
        &[drec],
        &[nb0, nb1],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;

    // 2. Gamma returning RecordMake whose `x` field is a non-Prim NodeOutput (`nout[0]`) with no domain,
    //    consumed inside a nested child Gamma (covers elem_int_bounds `_ => None` + nested consumer scan).
    let (gb0, _gbp0) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gkx0) = b.emit_const(
        gb0,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, gr0) = b.emit_prim(gb0, PrimOp::RecordMake, &[gkx0, nout[0]], rf.clone(), sp())?;
    b.set_region_results(gb0, &[gr0])?;
    let (gb1, _gbp1) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gkx1) = b.emit_const(
        gb1,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, gr1) = b.emit_prim(gb1, PrimOp::RecordMake, &[gkx1, nout[0]], rf.clone(), sp())?;
    b.set_region_results(gb1, &[gr1])?;
    let (_, grec) = b.emit_gamma(root, pv[0], &[], &[gb0, gb1], &[rf], sp())?;

    let (cb0, _cbp0) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cg0) = b.emit_prim(
        cb0,
        PrimOp::RecordGet(kx),
        &[grec[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(cb0, &[cg0])?;
    let (cb1, _cbp1) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, cg1) = b.emit_prim(
        cb1,
        PrimOp::RecordGet(kx),
        &[grec[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(cb1, &[cg1])?;
    let (_, final_out) = b.emit_gamma(
        root,
        pv[0],
        &[],
        &[cb0, cb1],
        &[EdgeFact::typed(ZirType::Int)],
        sp(),
    )?;
    b.set_region_results(root, &[final_out[0]])?;

    let mut m = b.finish();
    let rep = sroa_loop_records(&mut m)?;
    assert_eq!(rep.gammas_split, 1);
    assert!(rep.record_gets_folded >= 2);
    Ok(())
}

#[test]
fn defensive_malformed_and_slot_repr_conflict_paths() -> Res {
    let mut interner = Interner::new();
    let kx = interner.intern("x");
    let mut b = ModuleBuilder::new();
    let (fid, root, pv) = b.begin_function(
        interner.intern("sroa_def"),
        &[p(EdgeFact::typed(ZirType::Bool)), p(iv(1, 5))],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let rf = rec_fact(vec![(kx, ZirType::Int)]);
    // 1. Branch produces Add(pv[1], pv[1]) with NO domain on its output EdgeFact (HeapRc repr),
    //    while elem_int_bounds derives closed i64 bounds (UnboxedScalar) -> hits slot repr_conflict!
    let mut brs = Vec::new();
    for _ in 0..2 {
        let (br, bp) = b.create_region(RegionKind::GammaBranch, &[p(iv(1, 5))])?;
        let (_, kx_v) = b.emit_const(
            br,
            ConstVal::Atom(kx),
            EdgeFact::typed(ZirType::Atom(None)),
            sp(),
        )?;
        let (_, sum) = b.emit_prim(
            br,
            PrimOp::Add,
            &[bp[0], bp[0]],
            EdgeFact::typed(ZirType::Int),
            sp(),
        )?;
        let (_, r) = b.emit_prim(br, PrimOp::RecordMake, &[kx_v, sum], rf.clone(), sp())?;
        b.set_region_results(br, &[r])?;
        brs.push(br);
    }
    let (_, g1) = b.emit_gamma(root, pv[0], &[pv[1]], &brs, std::slice::from_ref(&rf), sp())?;
    let (_, gx1) = b.emit_prim(
        root,
        PrimOp::RecordGet(kx),
        &[g1[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    // 2. Gamma branch with 2 results (hits collect_branch_records &[br_res] bailout).
    let (b2a, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, kx2) = b.emit_const(
        b2a,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let (_, r2) = b.emit_prim(b2a, PrimOp::RecordMake, &[kx2, pv[1]], rf.clone(), sp())?;
    b.set_region_results(b2a, &[r2, r2])?;
    let (_, g2) = b.emit_gamma(root, pv[0], &[], &[b2a], &[rf], sp())?;
    let (_, gx2) = b.emit_prim(
        root,
        PrimOp::RecordGet(kx),
        &[g2[0]],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    let (_, out) = b.emit_prim(
        root,
        PrimOp::Add,
        &[gx1, gx2],
        EdgeFact::typed(ZirType::Int),
        sp(),
    )?;
    b.set_region_results(root, &[out])?;
    let mut m = b.finish();
    let rep = sroa_loop_records_validated(&mut m);
    assert_eq!(rep.gammas_split, 1);
    // Also exercise defensive `continue` on dangling NodeId/RegionId in direct RecordMake scan.
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, pv2) = b2.begin_function(interner.intern("d2"), &[p(iv(1, 5))], true, sp())?;
    b2.set_entry(f2);
    let (_, kx_v) = b2.emit_const(
        r2,
        ConstVal::Atom(kx),
        EdgeFact::typed(ZirType::Atom(None)),
        sp(),
    )?;
    let rf2 = rec_fact(vec![(kx, ZirType::Int)]);
    let (_, rec) = b2.emit_prim(r2, PrimOp::RecordMake, &[kx_v, pv2[0]], rf2, sp())?;
    let (g_bad, _) = b2.emit_gamma(r2, pv2[0], &[], &[], &[], sp())?;
    b2.set_region_results(r2, &[rec])?;
    let mut m2 = b2.finish();
    m2.regions.get_mut(r2).expect("r2").nodes.push(NodeId(999));
    let span_idx = u32::try_from(m2.region_pool.len()).unwrap_or(0);
    m2.region_pool.push(RegionId(999));
    m2.nodes.get_mut(g_bad).expect("g_bad").kind = NodeKind::Gamma {
        branches: IdSpan::new(span_idx, 1),
    };
    let rep2 = sroa_loop_records_validated(&mut m2);
    assert!(!rep2.changed());
    assert_eq!(count_uses_in_subtree(&m2, RegionId(999), ValueId(0)), 0);
    assert_eq!(count_uses_in_subtree(&m2, r2, ValueId(0)), 2);
    Ok(())
}
