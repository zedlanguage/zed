#![forbid(unsafe_code)]

//! Dedicated `#1077` regressions for `R3-R2-T1` Round-2 execution-order
//! `AliasClass::Unique` conflict checking and module-wide incremental replay
//! sibling-downgrade parity.

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, CombinedReplayError, FuseCheckContext, FuseCheckError,
    Grade, LawReplayContext, LawReplayError, RewriteStep, StepJustification, VerifyCert,
    find_multi_use_unique_values, replay_law_cert, replay_law_step, replay_law_trace,
    verify_combined_cert, verify_combined_trace, verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, EdgeFact, KeyPath, LineageTransform, ModuleBuilder, OriginDescriptor,
    ParamSpec, PrimOp, RegionKind, ValueId, ValueKeyPath, ZirModule, ZirType, alpha_hash_module,
};

type TestResult = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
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
fn f_pair_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Tuple(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Int,
    ]))
}

fn assert_all_tcb_verifiers_reject_forged_unique(
    m: &ZirModule,
    interner: &Interner,
    expected_vid: ValueId,
) -> TestResult {
    let h = alpha_hash_module(m, interner)?;
    let empty_cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: Vec::new(),
    };
    let lctx = LawReplayContext::strict();
    let fctx = FuseCheckContext::strict();
    let cctx = CombinedReplayContext::strict();

    assert!(matches!(
        replay_law_cert(m, m, &empty_cert, interner, &lctx),
        Err(LawReplayError::ForgedUniqueAlias {
            step: 0,
            value,
        }) if value == expected_vid
    ));
    assert!(matches!(
        replay_law_trace(m, &[], &empty_cert, interner, &lctx),
        Err(LawReplayError::ForgedUniqueAlias {
            step: 0,
            value,
        }) if value == expected_vid
    ));
    assert!(matches!(
        verify_fusion_trace(m, &[], &empty_cert, interner, &fctx),
        Err(FuseCheckError::ForgedUniqueAlias { value }) if value == expected_vid
    ));
    assert!(matches!(
        verify_combined_cert(m, m, &empty_cert, interner, &cctx),
        Err(CombinedReplayError::RcOrSignature(FuseCheckError::ForgedUniqueAlias { value }))
            if value == expected_vid
    ));
    assert!(matches!(
        verify_combined_trace(m, &[], &empty_cert, interner, &cctx),
        Err(CombinedReplayError::RcOrSignature(FuseCheckError::ForgedUniqueAlias { value }))
            if value == expected_vid
    ));
    Ok(())
}

#[test]
fn finding_3a_3b_3c_use_after_consume_unique_rejected_by_all_tcb_verifiers() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("uac_test");

    // 3a: Same-region use-after-consume (`ArrayPush(src, z)` at pos 1, `ArrayLen(src)` at pos 2).
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, src) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[0]], f_arr_u(), sp())?;
    let (_, pushed) = b.emit_prim(r0, PrimOp::ArrayPush, &[src, p[0]], f_arr_int(), sp())?;
    let (_, len) = b.emit_prim(r0, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, tup) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[pushed, len],
        f_pair_arr_int(),
        sp(),
    )?;
    b.set_region_results(r0, &[tup])?;
    let m_3a = b.finish();
    assert_eq!(find_multi_use_unique_values(&m_3a), vec![src]);
    assert_all_tcb_verifiers_reject_forged_unique(&m_3a, &interner, src)?;

    // 3a positive control: same-region borrowed-BEFORE-consume (`ArrayLen` before `ArrayPush`).
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, src_ok) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[0]], f_arr_u(), sp())?;
    let (_, len_ok) = b.emit_prim(r0, PrimOp::ArrayLen, &[src_ok], f_int(), sp())?;
    let (_, pushed_ok) = b.emit_prim(r0, PrimOp::ArrayPush, &[src_ok, p[0]], f_arr_int(), sp())?;
    let (_, tup_ok) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[pushed_ok, len_ok],
        f_pair_arr_int(),
        sp(),
    )?;
    b.set_region_results(r0, &[tup_ok])?;
    let m_3a_ok = b.finish();
    assert!(find_multi_use_unique_values(&m_3a_ok).is_empty());
    let h_ok = alpha_hash_module(&m_3a_ok, &interner)?;
    let c_ok = VerifyCert {
        initial: h_ok,
        final_addr: h_ok,
        steps: Vec::new(),
    };
    assert_eq!(
        replay_law_cert(
            &m_3a_ok,
            &m_3a_ok,
            &c_ok,
            &interner,
            &LawReplayContext::strict()
        )?,
        Grade::Proved
    );

    // 3b: Post-Gamma use-after-consume (Gamma consumes `src`, then `ArrayLen(src)` in outer region).
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, src_g) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p_b0) = b.emit_prim(gb0, PrimOp::ArrayPush, &[src_g, p[1]], f_arr_int(), sp())?;
    b.set_region_results(gb0, &[p_b0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p_b1) = b.emit_prim(gb1, PrimOp::ArrayMake, &[p[1]], f_arr_int(), sp())?;
    b.set_region_results(gb1, &[p_b1])?;
    let (_, g_out) = b.emit_gamma(r0, p[0], &[], &[gb0, gb1], &[f_arr_int()], sp())?;
    let (_, len_post) = b.emit_prim(r0, PrimOp::ArrayLen, &[src_g], f_int(), sp())?;
    let (_, tup_g) = b.emit_prim(
        r0,
        PrimOp::TupleMake,
        &[g_out[0], len_post],
        f_pair_arr_int(),
        sp(),
    )?;
    b.set_region_results(r0, &[tup_g])?;
    let m_3b = b.finish();
    assert_eq!(find_multi_use_unique_values(&m_3b), vec![src_g]);
    assert_all_tcb_verifiers_reject_forged_unique(&m_3b, &interner, src_g)?;

    // 3c: Same-node borrow + consume (`MapRemove(src, src)` — slot 0 consumes, slot 1 borrows).
    let mut b = ModuleBuilder::new();
    let (fid, r0, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let f_map_u = EdgeFact {
        alias: AliasClass::Unique,
        ..EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
    };
    let (_, m_src) = b.emit_prim(r0, PrimOp::MapMake, &[], f_map_u, sp())?;
    let (_, m_rm) = b.emit_prim(
        r0,
        PrimOp::MapRemove,
        &[m_src, m_src],
        EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int))),
        sp(),
    )?;
    b.set_region_results(r0, &[m_rm])?;
    let m_3c = b.finish();
    assert_eq!(find_multi_use_unique_values(&m_3c), vec![m_src]);
    assert_all_tcb_verifiers_reject_forged_unique(&m_3c, &interner, m_src)?;
    Ok(())
}

#[test]
fn unique_alias_gamma_ordering_cross_scope_and_keypath_matrix() -> TestResult {
    let mut interner = Interner::new();
    let f = interner.intern("u_mat");

    // 1. Pre-Gamma read + 3-way Gamma consuming in all 3 branches + branch-0 read BEFORE consume -> SAFE.
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, src) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, pre_len) = b.emit_prim(r0, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    // Earlier Gamma reading `src` before later 3-way consuming Gamma -> SAFE.
    let (r_gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, r_l0) = b.emit_prim(r_gb0, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    b.set_region_results(r_gb0, &[r_l0])?;
    let (r_gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(r_gb1, &[pre_len])?;
    let (_, rg_out) = b.emit_gamma(r0, p[0], &[], &[r_gb0, r_gb1], &[f_int()], sp())?;
    // 3-way consuming Gamma (branch 0 reads BEFORE push; branches 1 & 2 push).
    let (c_gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _) = b.emit_prim(c_gb0, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, c_p0) = b.emit_prim(
        c_gb0,
        PrimOp::ArrayPush,
        &[src, rg_out[0]],
        f_arr_int(),
        sp(),
    )?;
    b.set_region_results(c_gb0, &[c_p0])?;
    let (c_gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_p1) = b.emit_prim(c_gb1, PrimOp::ArrayPush, &[src, p[1]], f_arr_int(), sp())?;
    b.set_region_results(c_gb1, &[c_p1])?;
    let (c_gb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, c_p2) = b.emit_prim(c_gb2, PrimOp::ArrayPush, &[src, pre_len], f_arr_int(), sp())?;
    b.set_region_results(c_gb2, &[c_p2])?;
    let (_, cg_out) = b.emit_gamma(r0, p[0], &[], &[c_gb0, c_gb1, c_gb2], &[f_arr_int()], sp())?;
    b.set_region_results(r0, &[cg_out[0]])?;
    let m_ok = b.finish();
    assert!(find_multi_use_unique_values(&m_ok).is_empty());

    // 2. Single-branch Gamma read before outer consume, and disjoint Gamma branches -> SAFE.
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, s1) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, s2) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (gb0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, l_s1) = b.emit_prim(gb0, PrimOp::ArrayLen, &[s1], f_int(), sp())?;
    let (_, l_s2) = b.emit_prim(gb0, PrimOp::ArrayLen, &[s2], f_int(), sp())?;
    let (_, sum0) = b.emit_prim(gb0, PrimOp::Add, &[l_s1, l_s2], f_int(), sp())?;
    b.set_region_results(gb0, &[sum0])?;
    let (gb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, p_s2) = b.emit_prim(gb1, PrimOp::ArrayPush, &[s2, p[1]], f_arr_int(), sp())?;
    let (_, l_p2) = b.emit_prim(gb1, PrimOp::ArrayLen, &[p_s2], f_int(), sp())?;
    b.set_region_results(gb1, &[l_p2])?;
    let (_, go) = b.emit_gamma(r0, p[0], &[], &[gb0, gb1], &[f_int()], sp())?;
    let (_, out_s1) = b.emit_prim(r0, PrimOp::ArrayPush, &[s1, go[0]], f_arr_int(), sp())?;
    b.set_region_results(r0, &[out_s1])?;
    let m_ok2 = b.finish();
    assert!(find_multi_use_unique_values(&m_ok2).is_empty());

    // 3. Cross-scope borrowed-only read in Lambda, KeyPath + runtime consume,
    //    2-Gamma/3-Gamma consume conflict, and ElseBody consume + outer read -> ALL CONFLICT,
    //    while single compile-time KeyPath + same-scope borrowed read (as on Group/MapGet) is SAFE!
    let mut b = ModuleBuilder::new();
    let (fid, r0, p) = b.begin_function(
        f,
        &[ParamSpec::new(f_bool()), ParamSpec::new(f_int())],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, u_lam) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, u_kp_ok) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, u_kp_bad) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, u_eb) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (_, u_g3) = b.emit_prim(r0, PrimOp::ArrayMake, &[p[1]], f_arr_u(), sp())?;
    let (lr, _) = b.create_region(RegionKind::Lambda, &[])?;
    let (_, lam_l) = b.emit_prim(lr, PrimOp::ArrayLen, &[u_lam], f_int(), sp())?;
    b.set_region_results(lr, &[lam_l])?;
    let (_, _) = b.emit_lambda(
        r0,
        lr,
        0,
        1,
        &[u_lam],
        EdgeFact::typed(ZirType::Function {
            params: vec![],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (_, kp_len) = b.emit_prim(r0, PrimOp::ArrayLen, &[u_kp_ok], f_int(), sp())?;
    let (_, kp_push) = b.emit_prim(r0, PrimOp::ArrayPush, &[u_kp_bad, p[1]], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::ElseBody, &[])?;
    let (_, eb_p) = b.emit_prim(eb, PrimOp::ArrayPush, &[u_eb, p[1]], f_arr_int(), sp())?;
    b.set_region_results(eb, &[eb_p])?;
    let (_, _) = b.emit_else_handle(r0, eb, &[], None, &[], &[f_arr_int()], sp())?;
    let (_, _) = b.emit_prim(r0, PrimOp::ArrayLen, &[u_eb], f_int(), sp())?;
    // 3-way Gamma where branch 0 consumes u_g3 TWICE after branches 1 & 2 -> hits `multi` conflict.
    let (g3_0, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, _) = b.emit_prim(g3_0, PrimOp::ArrayPush, &[u_g3, p[1]], f_arr_int(), sp())?;
    let (_, g3_p0) = b.emit_prim(g3_0, PrimOp::ArrayPush, &[u_g3, p[1]], f_arr_int(), sp())?;
    b.set_region_results(g3_0, &[g3_p0])?;
    let (g3_1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g3_p1) = b.emit_prim(g3_1, PrimOp::ArrayPush, &[u_g3, p[1]], f_arr_int(), sp())?;
    b.set_region_results(g3_1, &[g3_p1])?;
    let (g3_2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g3_p2) = b.emit_prim(g3_2, PrimOp::ArrayPush, &[u_g3, p[1]], f_arr_int(), sp())?;
    b.set_region_results(g3_2, &[g3_p2])?;
    let (_, _) = b.emit_gamma(r0, p[0], &[], &[g3_0, g3_1, g3_2], &[f_arr_int()], sp())?;
    b.set_region_results(r0, &[kp_len])?;
    let mut m_bad = b.finish();
    m_bad.keypaths.push(ValueKeyPath {
        value: kp_len,
        source: Some(u_kp_ok),
        transform: LineageTransform::Root,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    });
    m_bad.keypaths.push(ValueKeyPath {
        value: kp_push,
        source: Some(u_kp_bad),
        transform: LineageTransform::Root,
        keypath: KeyPath::root(),
        origin: OriginDescriptor::new(None, sp()),
    });
    let conflicts = find_multi_use_unique_values(&m_bad);
    assert!(conflicts.contains(&u_lam));
    assert!(!conflicts.contains(&u_kp_ok));
    assert!(conflicts.contains(&u_kp_bad));
    assert!(conflicts.contains(&u_eb));
    assert!(conflicts.contains(&u_g3));
    Ok(())
}

#[test]
fn finding_2a_forged_intermediate_omitting_sibling_downgrade_rejected() -> TestResult {
    let mut interner = Interner::new();
    let f0 = interner.intern("f2a_clean");
    let f1 = interner.intern("f2a_sibling");

    let build = |with_dead: bool, sibling_unique: bool| -> Result<ZirModule, Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid0, r0, p0) = b.begin_function(f0, &[ParamSpec::new(f_int())], true, sp())?;
        b.set_entry(fid0);
        if with_dead {
            let (_, _) = b.emit_const(r0, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        }
        b.set_region_results(r0, &[p0[0]])?;
        let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], false, sp())?;
        let f_src = if sibling_unique {
            f_arr_u()
        } else {
            EdgeFact {
                alias: AliasClass::Shared,
                ..f_arr_int()
            }
        };
        let (_, src) = b.emit_prim(r1, PrimOp::ArrayMake, &[p1[0]], f_src, sp())?;
        let (_, pushed) = b.emit_prim(r1, PrimOp::ArrayPush, &[src, p1[0]], f_arr_int(), sp())?;
        let (_, len) = b.emit_prim(r1, PrimOp::ArrayLen, &[src], f_int(), sp())?;
        let (_, tup) = b.emit_prim(
            r1,
            PrimOp::TupleMake,
            &[pushed, len],
            f_pair_arr_int(),
            sp(),
        )?;
        b.set_region_results(r1, &[tup])?;
        Ok(b.finish())
    };

    let before = build(true, true)?;
    let forged_after = build(false, true)?;
    let honest_after = build(false, false)?;
    let h_before = alpha_hash_module(&before, &interner)?;
    let h_forged = alpha_hash_module(&forged_after, &interner)?;
    let h_honest = alpha_hash_module(&honest_after, &interner)?;

    let mk_cert = |after_h| VerifyCert {
        initial: h_before,
        final_addr: after_h,
        steps: vec![RewriteStep {
            before: h_before,
            after: after_h,
            matched: vec![0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        }],
    };
    let lctx = LawReplayContext::strict();
    let cctx = CombinedReplayContext::strict();

    let forged_cert = mk_cert(h_forged);
    assert!(
        replay_law_step(
            &before,
            &forged_after,
            &forged_cert.steps[0],
            &interner,
            &lctx
        )
        .is_err()
    );
    assert!(replay_law_cert(&before, &forged_after, &forged_cert, &interner, &lctx).is_err());
    assert!(verify_combined_cert(&before, &forged_after, &forged_cert, &interner, &cctx).is_err());

    let honest_cert = mk_cert(h_honest);
    assert_eq!(
        replay_law_step(
            &before,
            &honest_after,
            &honest_cert.steps[0],
            &interner,
            &lctx
        )?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_cert(&before, &honest_after, &honest_cert, &interner, &lctx)?,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(&before, &honest_after, &honest_cert, &interner, &cctx)?.grade,
        Grade::Proved
    );
    Ok(())
}
