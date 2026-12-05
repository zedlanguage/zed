#![forbid(unsafe_code)]
//! Dedicated `#1077` regressions for `R3-R3-T1b` (`R3R3-B2` + `N-3`):
//! - Shared strict allowlist `zed_zir::reuse_loop::prim_is_non_retaining_read`
//!   used by both Layer-1 `zed-zir` and `zed-verify`.
//! - Retaining-borrow primitives (`SeqMake`, `SeqSort`, `ArraySlice`, `SetUnion`,
//!   etc.) and `ElseHandle` borrowed inputs demote `StaticUnconditionalInPlace`
//!   to `DynamicCheckRcOne` in `zed-zir::plan_reuse_loop` AND reject forged
//!   `StaticUnconditionalInPlace` in `verify_reuse_loop_plan`.
//! - Non-retaining reads (`TupleGet`, `ArrayLen`, `ArraySet` index slot 1) still
//!   certify `StaticUnconditionalInPlace` and `Grade::Proved`.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, CombinedReplayError, FuseCheckError, Grade,
    LawReplayContext, LawReplayError, RewriteStep, StepJustification, VerifyCert,
    find_multi_use_unique_values, replay_law_cert, replay_law_step, verify_combined_cert,
};
use zed_zir::reuse_loop::prim_is_non_retaining_read;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, EdgeFact, ElseArm, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ReuseDispatchKind, ReuseLoopError, ZirType, alpha_hash_module, plan_reuse_loop,
    verify_reuse_loop_plan,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_unk() -> EdgeFact {
    EdgeFact::typed(ZirType::Unknown)
}
fn f_tup2() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int, ZirType::Int]))
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_u() -> EdgeFact {
    EdgeFact {
        alias: AliasClass::Unique,
        ..f_arr_int()
    }
}

#[test]
fn canonical_prim_is_non_retaining_read_allowlist_and_exclusions() {
    let allowed = [
        (PrimOp::Sub, 0),
        (PrimOp::Eq, 1),
        (PrimOp::ArrayLen, 0),
        (PrimOp::MapLen, 0),
        (PrimOp::SetLen, 0),
        (PrimOp::BytesLen, 0),
        (PrimOp::RangeLen, 0),
        (PrimOp::MapContains, 0),
        (PrimOp::SetContains, 0),
        (PrimOp::RangeContains, 0),
        (PrimOp::TupleGet(0), 0),
        (PrimOp::ArrayGet, 0),
        (PrimOp::RecordGet(zed_intern::SymId(0)), 0),
        (PrimOp::MapGet, 0),
        (PrimOp::AtomPayload, 0),
        (PrimOp::AtomTag, 0),
        (PrimOp::AtomIs(zed_intern::SymId(0)), 0),
        (PrimOp::IsAnyAtom, 0),
        (PrimOp::ArraySet, 1),
        (PrimOp::MapRemove, 1),
        (PrimOp::SetRemove, 1),
    ];
    for (op, slot) in allowed {
        assert!(
            prim_is_non_retaining_read(op, slot),
            "expected ({op:?}, slot={slot}) in strict non-retaining allowlist"
        );
    }

    let excluded = [
        (PrimOp::SeqMake, 0),
        (PrimOp::SeqSort, 0),
        (PrimOp::SeqConcat, 0),
        (PrimOp::SeqSlice, 0),
        (PrimOp::SeqSliceByKey, 0),
        (PrimOp::SeqChunkBy, 0),
        (PrimOp::SeqRangeSummary, 0),
        (PrimOp::SeqOrderedValues, 0),
        (PrimOp::ArraySlice, 0),
        (PrimOp::SetUnion, 0),
        (PrimOp::SetInter, 0),
        (PrimOp::SetDiff, 0),
        (PrimOp::BytesSlice, 0),
        (PrimOp::BytesConcat, 0),
        (PrimOp::Reindex, 0),
        (PrimOp::Group, 0),
        (PrimOp::Discard, 0),
        (PrimOp::MapInverse, 0),
        (PrimOp::MapImage, 0),
        (PrimOp::Classes, 0),
        (PrimOp::Join3, 0),
        (PrimOp::JoinDiff, 0),
        (PrimOp::JoinNWay, 0),
        (PrimOp::PrefixScan, 0),
        (PrimOp::ArraySet, 0),
        (PrimOp::ArraySet, 2),
        (PrimOp::MapRemove, 0),
        (PrimOp::SetRemove, 0),
        (PrimOp::MapGet, 1),
        (PrimOp::Add, 0),
        (PrimOp::Add, 1),
    ];
    for (op, slot) in excluded {
        assert!(
            !prim_is_non_retaining_read(op, slot),
            "retaining or consuming ({op:?}, slot={slot}) MUST NOT be in non-retaining allowlist"
        );
    }
}

#[test]
fn r3r3_b2_retaining_borrows_and_else_handle_demote_static_unique_reuse_and_reject_tcb_forge()
-> TestRes {
    let mut interner = Interner::new();
    let err_a = interner.intern("err_a");

    // 1. Probe 2D (`SeqMake` retaining borrow on `v = TupleMake(1, 2)` before reuse `t = TupleMake(3, 4)`):
    // `plan_reuse_loop` MUST emit `DynamicCheckRcOne`, and forging `StaticUnconditionalInPlace` MUST fail!
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("seq_make_demotes_static_reuse"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, s) = b.emit_prim(r, PrimOp::SeqMake, &[v], f_unk(), sp())?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[c3, c4], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[s, t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_seq = b.finish();
    let (mut plan, rc_plan) = plan_reuse_loop(&m_seq, &interner)?;
    assert_eq!(plan.reuse_sites.len(), 1);
    assert_eq!(
        plan.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    plan.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m_seq, &rc_plan, &plan, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // 2. Probe 2D-b (`SeqSort` retaining borrow AND non-unique output):
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("seq_sort_demotes_static_reuse"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[0], ps[1]], f_arr_int(), sp())?;
    let (_, flags) = b.emit_const(r, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, s) = b.emit_prim(r, PrimOp::SeqSort, &[v, flags], f_arr_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[1], ps[0]], f_arr_int(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[s, t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_sort = b.finish();
    let (plan_sort, _) = plan_reuse_loop(&m_sort, &interner)?;
    assert!(
        plan_sort
            .reuse_sites
            .iter()
            .all(|site| site.dispatch == ReuseDispatchKind::DynamicCheckRcOne)
    );

    // 3. `ElseHandle` borrowed input escaping through body before reuse -> `DynamicCheckRcOne`!
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("else_borrow_demotes_static_reuse"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_tup2())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(f_tup2()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (_, eh) = b.emit_else_handle(
        r,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[v],
        &[f_tup2()],
        sp(),
    )?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[ps[1], ps[0]], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[eh[0], t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_eh = b.finish();
    let (mut plan_eh, rc_eh) = plan_reuse_loop(&m_eh, &interner)?;
    assert_eq!(plan_eh.reuse_sites.len(), 1);
    assert_eq!(
        plan_eh.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    plan_eh.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m_eh, &rc_eh, &plan_eh, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // 4. Positive control: non-retaining `TupleGet(0)(v)` before reuse STILL gets `StaticUnconditionalInPlace`!
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("non_retaining_read_stays_static"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, a) = b.emit_prim(r, PrimOp::TupleGet(0), &[v], f_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[a, ps[1]], f_tup2(), sp())?;
    b.set_region_results(r, &[t])?;
    let m_ok = b.finish();
    let (plan_ok, _) = plan_reuse_loop(&m_ok, &interner)?;
    assert_eq!(plan_ok.reuse_sites.len(), 1);
    assert_eq!(
        plan_ok.reuse_sites[0].dispatch,
        ReuseDispatchKind::StaticUnconditionalInPlace
    );

    // 5. TCB verifier parity (`zed-verify` importing canonical `prim_is_non_retaining_read`):
    // `SeqMake(v)` + `ArrayPush(v, 3)` rejected; `ArrayLen(v)` + `ArrayPush(v, 3)` certified `Proved`.
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("tcb_seq_make_alias"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[0]], f_arr_u(), sp())?;
    let (_, s) = b.emit_prim(r, PrimOp::SeqMake, &[v], f_unk(), sp())?;
    let (_, w) = b.emit_prim(r, PrimOp::ArrayPush, &[v, ps[0]], f_arr_int(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[s, w], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_bad = b.finish();
    assert_eq!(find_multi_use_unique_values(&m_bad), vec![v]);
    let h_bad = alpha_hash_module(&m_bad, &interner)?;
    let cert_bad = VerifyCert {
        initial: h_bad,
        final_addr: h_bad,
        steps: Vec::new(),
    };
    assert!(matches!(
        verify_combined_cert(
            &m_bad,
            &m_bad,
            &cert_bad,
            &interner,
            &CombinedReplayContext::strict()
        ),
        Err(CombinedReplayError::RcOrSignature(
            FuseCheckError::ForgedUniqueAlias { value }
        )) if value == v
    ));

    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("tcb_array_len_ok"),
        &[ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[0]], f_arr_u(), sp())?;
    let (_, len) = b.emit_prim(r, PrimOp::ArrayLen, &[v], f_int(), sp())?;
    let (_, w) = b.emit_prim(r, PrimOp::ArrayPush, &[v, len], f_arr_int(), sp())?;
    b.set_region_results(r, &[w])?;
    let m_good = b.finish();
    assert!(find_multi_use_unique_values(&m_good).is_empty());
    let h_good = alpha_hash_module(&m_good, &interner)?;
    let cert_good = VerifyCert {
        initial: h_good,
        final_addr: h_good,
        steps: Vec::new(),
    };
    let report = verify_combined_cert(
        &m_good,
        &m_good,
        &cert_good,
        &interner,
        &CombinedReplayContext::strict(),
    )?;
    assert_eq!(report.grade, Grade::Proved);
    Ok(())
}

#[test]
fn r3r3_b2_borrowed_direct_callee_and_gamma_retaining_borrows_demote_static_unique_reuse() -> TestRes
{
    let mut interner = Interner::new();
    let err_a = interner.intern("err_a");
    let bool_f = EdgeFact::typed(ZirType::Bool);

    // (3a) Borrowed Direct callee `wrap_seq(p: Tuple(Int, Int)) -> SeqMake(p)` retains `v`:
    // MUST emit DynamicCheckRcOne and reject forged StaticUnconditionalInPlace!
    let mut b = ModuleBuilder::new();
    let (wf, wr, wp) = b.begin_function(
        interner.intern("wrap_seq"),
        &[ParamSpec::new(f_tup2())],
        false,
        sp(),
    )?;
    let (_, wseq) = b.emit_prim(wr, PrimOp::SeqMake, &[wp[0]], f_unk(), sp())?;
    b.set_region_results(wr, &[wseq])?;
    let (mf, r, ps) = b.begin_function(
        interner.intern("main_wrap_seq"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, s) = b.emit_apply(
        r,
        ApplyTarget::Direct(wf),
        &[v],
        std::slice::from_ref(&f_unk()),
        sp(),
    )?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[c3, c4], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[s[0], t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_wseq = b.finish();
    let (mut p_wseq, rc_wseq) = plan_reuse_loop(&m_wseq, &interner)?;
    assert_eq!(p_wseq.reuse_sites.len(), 1);
    assert_eq!(
        p_wseq.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    p_wseq.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m_wseq, &rc_wseq, &p_wseq, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // (3b) Borrowed Direct callee `wrap_else(p: Tuple(Int, Int))` escaping `p` via ElseHandle:
    let mut b = ModuleBuilder::new();
    let (ef, er, ep) = b.begin_function(
        interner.intern("wrap_else"),
        &[ParamSpec::new(f_tup2())],
        false,
        sp(),
    )?;
    let (eb, ebp) = b.create_region(RegionKind::ElseBody, &[ParamSpec::new(f_tup2())])?;
    b.set_region_results(eb, &[ebp[0]])?;
    let (ea, eap) = b.create_region(
        RegionKind::ElseHandler,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Atom(Some(err_a)))),
            ParamSpec::new(f_tup2()),
        ],
    )?;
    b.set_region_results(ea, &[eap[1]])?;
    let (_, eh_o) = b.emit_else_handle(
        er,
        eb,
        &[ElseArm {
            atom: err_a,
            handler: ea,
        }],
        None,
        &[ep[0]],
        std::slice::from_ref(&f_tup2()),
        sp(),
    )?;
    b.set_region_results(er, &[eh_o[0]])?;
    let (mf, r, ps) = b.begin_function(
        interner.intern("main_wrap_else"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, eh) = b.emit_apply(
        r,
        ApplyTarget::Direct(ef),
        &[v],
        std::slice::from_ref(&f_tup2()),
        sp(),
    )?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[c3, c4], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[eh[0], t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_welse = b.finish();
    let (mut p_welse, rc_welse) = plan_reuse_loop(&m_welse, &interner)?;
    assert_eq!(p_welse.reuse_sites.len(), 1);
    assert_eq!(
        p_welse.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    p_welse.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m_welse, &rc_welse, &p_welse, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // (3c) Borrowed Gamma branch retaining borrow `SeqMake(bp0)` before `TupleMake(3, 4)`:
    let mut b = ModuleBuilder::new();
    let (mf, r, ps) = b.begin_function(
        interner.intern("main_gamma_seq"),
        &[
            ParamSpec::new(bool_f),
            ParamSpec::new(f_int()),
            ParamSpec::new(f_int()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(mf);
    let (_, v) = b.emit_prim(r, PrimOp::TupleMake, &[ps[1], ps[2]], f_tup2(), sp())?;
    let (b0, bp0) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let (_, s0) = b.emit_prim(b0, PrimOp::SeqMake, &[bp0[0]], f_unk(), sp())?;
    b.set_region_results(b0, &[s0])?;
    let (b1, bp1) = b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(f_tup2())])?;
    let (_, s1) = b.emit_prim(b1, PrimOp::SeqMake, &[bp1[0]], f_unk(), sp())?;
    b.set_region_results(b1, &[s1])?;
    let (_, gs) = b.emit_gamma(
        r,
        ps[0],
        &[v],
        &[b0, b1],
        std::slice::from_ref(&f_unk()),
        sp(),
    )?;
    let (_, c3) = b.emit_const(r, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (_, c4) = b.emit_const(r, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, t) = b.emit_prim(r, PrimOp::TupleMake, &[c3, c4], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[gs[0], t], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m_gseq = b.finish();
    let (mut p_gseq, rc_gseq) = plan_reuse_loop(&m_gseq, &interner)?;
    assert_eq!(p_gseq.reuse_sites.len(), 1);
    assert_eq!(
        p_gseq.reuse_sites[0].dispatch,
        ReuseDispatchKind::DynamicCheckRcOne
    );
    p_gseq.reuse_sites[0].dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
    assert!(matches!(
        verify_reuse_loop_plan(&m_gseq, &rc_gseq, &p_gseq, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));
    Ok(())
}

#[test]
fn r3r3_b2_elide_noop_seq_sort_result_is_never_classified_unique() -> TestRes {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("seq_sort_result_not_unique"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, v) = b.emit_prim(r, PrimOp::ArrayMake, &[ps[0], ps[1]], f_arr_int(), sp())?;
    let (_, flags) = b.emit_const(r, ConstVal::Int(Int::from(8)), f_int(), sp())?;
    let (_, s) = b.emit_prim(r, PrimOp::SeqSort, &[v, flags], f_arr_int(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[v, s], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m = b.finish();
    let (_, rc_plan) = plan_reuse_loop(&m, &interner)?;
    assert_ne!(rc_plan.alias(s), AliasClass::Unique);
    Ok(())
}

#[test]
fn r4_01_map_get_slot1_probe_retains_on_pset_and_is_never_unique_or_static_reuse() -> TestRes {
    assert!(prim_is_non_retaining_read(PrimOp::MapGet, 0));
    assert!(!prim_is_non_retaining_read(PrimOp::MapGet, 1));

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (fid, r, ps) = b.begin_function(
        interner.intern("map_get_pset_probe"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, elem) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, pset) = b.emit_prim(
        r,
        PrimOp::SetMake,
        &[elem],
        EdgeFact::typed(ZirType::Set(Box::new(f_tup2().ty))),
        sp(),
    )?;
    let (_, probe) = b.emit_prim(r, PrimOp::TupleMake, &[ps[0], ps[1]], f_tup2(), sp())?;
    let (_, hit) = b.emit_prim(r, PrimOp::MapGet, &[pset, probe], f_unk(), sp())?;
    let (_, c9) = b.emit_const(r, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (_, c10) = b.emit_const(r, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, reuse_dst) = b.emit_prim(r, PrimOp::TupleMake, &[c9, c10], f_tup2(), sp())?;
    let (_, out) = b.emit_prim(r, PrimOp::TupleMake, &[hit, reuse_dst], f_unk(), sp())?;
    b.set_region_results(r, &[out])?;
    let m = b.finish();
    let (mut plan, rc_plan) = plan_reuse_loop(&m, &interner)?;
    let mut probe_sites = 0usize;
    for site in &mut plan.reuse_sites {
        if site.from == probe {
            probe_sites += 1;
            assert_eq!(site.dispatch, ReuseDispatchKind::DynamicCheckRcOne);
            site.dispatch = ReuseDispatchKind::StaticUnconditionalInPlace;
        }
    }
    assert!(probe_sites > 0, "expected a reuse site sourced from probe");
    assert!(matches!(
        verify_reuse_loop_plan(&m, &rc_plan, &plan, &interner),
        Err(ReuseLoopError::ForgedUniqueReuse { .. })
    ));

    // TCB unique_alias verifier also rejects `AliasClass::Unique` on `probe` after MapGet(pset, probe).
    let mut b2 = ModuleBuilder::new();
    let (f2, r2, ps2) = b2.begin_function(
        interner.intern("tcb_map_get_probe_unique"),
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b2.set_entry(f2);
    let (_, elem2) = b2.emit_prim(r2, PrimOp::TupleMake, &[ps2[0], ps2[1]], f_tup2(), sp())?;
    let (_, pset2) = b2.emit_prim(
        r2,
        PrimOp::SetMake,
        &[elem2],
        EdgeFact::typed(ZirType::Set(Box::new(f_tup2().ty))),
        sp(),
    )?;
    let f_tup_u = EdgeFact {
        alias: AliasClass::Unique,
        ..f_tup2()
    };
    let (_, probe2) = b2.emit_prim(r2, PrimOp::TupleMake, &[ps2[0], ps2[1]], f_tup_u, sp())?;
    let (_, hit2) = b2.emit_prim(r2, PrimOp::MapGet, &[pset2, probe2], f_unk(), sp())?;
    let (_, out2) = b2.emit_prim(r2, PrimOp::TupleMake, &[hit2, probe2], f_unk(), sp())?;
    b2.set_region_results(r2, &[out2])?;
    let m2 = b2.finish();
    assert_eq!(find_multi_use_unique_values(&m2), vec![probe2]);
    Ok(())
}

#[test]
fn r4_02_strict_replay_rejects_forged_scalar_int_prefix_scan_laws_7_8_9_14() -> TestRes {
    let mut interner = Interner::new();
    let lctx = LawReplayContext::strict();
    let f = interner.intern("forged_scalar_scan");

    // Forged EmptyFold certificate: empty PrefixScan annotated ZirType::Int -> int:0 MUST fail replay!
    let mut bb = ModuleBuilder::new();
    let (fid, rid, _) = bb.begin_function(f, &[], true, sp())?;
    bb.set_entry(fid);
    let (_, emp) = bb.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, fl) = bb.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let (lr, lp) = bb.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, s) = bb.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
    bb.set_region_results(lr, &[s])?;
    let (_, step) = bb.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, z) = bb.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (pn, pv) = bb.emit_prim(rid, PrimOp::PrefixScan, &[emp, fl, step, z], f_int(), sp())?;
    bb.set_region_results(rid, &[pv])?;
    let before = bb.finish();

    let mut ab = ModuleBuilder::new();
    let (af, ar, _) = ab.begin_function(f, &[], true, sp())?;
    ab.set_entry(af);
    let (_, az) = ab.emit_const(ar, ConstVal::Int(Int::zero()), f_int(), sp())?;
    ab.set_region_results(ar, &[az])?;
    let after = ab.finish();

    let cert = VerifyCert {
        initial: alpha_hash_module(&before, &interner)?,
        final_addr: alpha_hash_module(&after, &interner)?,
        steps: vec![RewriteStep {
            before: alpha_hash_module(&before, &interner)?,
            after: alpha_hash_module(&after, &interner)?,
            matched: vec![pn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::EmptyFold,
                side: None,
            },
        }],
    };
    assert!(matches!(
        replay_law_cert(&before, &after, &cert, &interner, &lctx),
        Err(LawReplayError::SideConditionFailed {
            law: AlgebraLawId::EmptyFold,
            ..
        })
    ));

    // Forged SingletonFold, FoldDisjointUnion, and GenUnfoldingPeel on scalar ZirType::Int PrefixScan.
    for (law, elems) in [
        (AlgebraLawId::SingletonFold, 1usize),
        (AlgebraLawId::FoldDisjointUnion, 2usize),
        (AlgebraLawId::GenUnfoldingPeel, 2usize),
    ] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (coll_n, coll_v) = if law == AlgebraLawId::FoldDisjointUnion {
            b.emit_prim(rid, PrimOp::ArrayConcat, &[ps[0], ps[1]], f_arr_int(), sp())?
        } else {
            let mut cs = Vec::new();
            for k in 0..elems {
                cs.push(
                    b.emit_const(rid, ConstVal::Int(Int::from(k as i64 + 1)), f_int(), sp())?
                        .1,
                );
            }
            b.emit_prim(rid, PrimOp::ArrayMake, &cs, f_arr_int(), sp())?
        };
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16 | (1 << 5))), f_int(), sp())?;
        let (lr, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, s) = b.emit_prim(lr, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b.set_region_results(lr, &[s])?;
        let (_, step) = b.emit_lambda(
            rid,
            lr,
            2,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (pn, pv) = b.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[coll_v, fl, step, z],
            f_int(),
            sp(),
        )?;
        b.set_region_results(rid, &[pv])?;
        let m = b.finish();
        let hm = alpha_hash_module(&m, &interner)?;
        let mut matched = if law == AlgebraLawId::SingletonFold {
            vec![pn.0]
        } else {
            vec![coll_n.0, pn.0]
        };
        matched.sort_unstable();
        let step_rec = RewriteStep {
            before: hm,
            after: hm,
            matched,
            justification: StepJustification::Law { law, side: None },
        };
        assert!(matches!(
            replay_law_step(&m, &m, &step_rec, &interner, &lctx),
            Err(LawReplayError::SideConditionFailed { law: got, .. }) if got == law
        ));
    }
    Ok(())
}
