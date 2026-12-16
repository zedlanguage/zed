#![forbid(unsafe_code)]

use super::*;

/// Bug VB4 (c_export path): uncertified C-exported wrapper (with `entry = None`) relying on
/// its own unverified parameter `EdgeFact` must also flag the certified callee.
#[test]
fn termination_bounds_flags_c_exported_uncertified_wrapper_relying_on_own_param() -> TestRes {
    use zed_zir::ZirCExport;

    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let helper_sym = interner.intern("helper");
    let c_wrap_sym = interner.intern("c_wrap");

    let mut b = ModuleBuilder::new();
    let (fh, bh, hp) = b.begin_function(helper_sym, &[ParamSpec::new(nat_fact())], false, sp)?;
    let (_, z0) = b.emit_const(bh, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    let (_, done) = b.emit_prim(bh, PrimOp::Eq, &[hp[0], z0], bool_f.clone(), sp)?;
    let (br_then, _) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, tz) = b.emit_const(br_then, ConstVal::Int(Int::zero()), int_f.clone(), sp)?;
    b.set_region_results(br_then, &[tz])?;
    let (br_else, ep) =
        b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
    let (_, one) = b.emit_const(br_else, ConstVal::Int(Int::one()), int_f.clone(), sp)?;
    let (_, dec) = b.emit_prim(br_else, PrimOp::Sub, &[ep[0], one], int_f.clone(), sp)?;
    let (_, rec) = b.emit_apply(
        br_else,
        ApplyTarget::Direct(fh),
        &[dec],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(br_else, &rec)?;
    let (_, go) = b.emit_gamma(
        bh,
        done,
        &[hp[0]],
        &[br_else, br_then],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bh, &go)?;

    let (fw, bw, wp) = b.begin_function(c_wrap_sym, &[ParamSpec::new(nat_fact())], true, sp)?;
    let (_, cw) = b.emit_apply(
        bw,
        ApplyTarget::Direct(fh),
        &[wp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    b.set_region_results(bw, &cw)?;
    let mut m = b.finish();
    m.c_exports.push(ZirCExport {
        func: fw,
        c_symbol: "c_wrap".to_string(),
        zed_name: "c_wrap".to_string(),
        arena_mode: false,
    });

    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 2,
        members: vec![TerminationMemberSpec {
            name: "helper".to_string(),
            param_count: 1,
            own_frame_bytes: 32,
            has_heap_alloc: false,
            has_combinator_alloc: false,
            has_negative_mu_call: false,
            has_indirect_call: false,
            external_callees: vec![],
        }],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![TermSizeEdge {
                src_param: 0,
                dst_param: 0,
                rel: TermSizeRel::Strict,
                origin: TermEdgeOrigin::NumericDiff,
            }],
            is_tail_call: true,
            numeric_witnesses: vec![SlotNumericWitness {
                src_param: 0,
                dst_param: 0,
                witness: NumericEdgeWitness::LinearDecrease {
                    lower_bound: Int::zero(),
                    floor: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int],
                            premises: vec![LinearIneq::from_pairs(&[(0, -1)], -1)],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1)], 0)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                    decrease: LinearObligationWitness {
                        problem: LinearProblem {
                            domains: vec![VarDomain::Int, VarDomain::Int],
                            premises: vec![
                                LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1),
                                LinearIneq::from_pairs(&[(0, 1), (1, -1)], 1),
                            ],
                            goal: Some(LinearIneq::from_pairs(&[(0, -1), (1, 1)], -1)),
                        },
                        cert: FarkasCert {
                            steps: vec![
                                FarkasStep::Premise(0),
                                FarkasStep::NegatedGoal,
                                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
                            ],
                        },
                    },
                },
            }],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: false,
        claimed_static_bytes: None,
    });

    let ctx = ZirTerminationContext::new(&m, &interner)?;
    let mut callees = VerifiedCalleeContext::new();
    let known: FastHashSet<FuncId> = [fh, fw].into_iter().collect();
    ctx.verify_cert_for_funcs_and_record(&cert, &[fh], &mut callees, &known)?;
    let certified: FastHashSet<FuncId> = [fh].into_iter().collect();
    let violated = ctx.find_uncertified_caller_bound_violations(&certified, &callees);
    assert!(
        violated.contains(&fh),
        "C-exported uncertified wrapper relying on own param EdgeFact must flag helper"
    );
    Ok(())
}

/// Bug VB5 (member intra-SCC Apply & duplicate fused_func): `verify_contify_scc_cert` must
/// reject an SCC member retaining an intra-SCC `Apply` to a non-fused peer even when
/// `fused_func` is a valid member with a `Theta` loop, and reject duplicate `fused_func`.
#[test]
fn contify_scc_rejects_remaining_intra_scc_apply_in_member_and_dup_fused() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let f_sym = interner.intern("f");
    let g_sym = interner.intern("g");

    let mut bb = ModuleBuilder::new();
    let (bf0, bb0, bp0) = bb.begin_function(f_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (bf1, bb1, bp1) = bb.begin_function(g_sym, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_, bc0) = bb.emit_apply(
        bb0,
        ApplyTarget::Direct(bf1),
        &[bp0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb0, &bc0)?;
    let (_, bc1) = bb.emit_apply(
        bb1,
        ApplyTarget::Direct(bf0),
        &[bp1[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb1, &bc1)?;
    let before = bb.finish();

    // After: f0 has Theta loop, but f1 still calls f1 (non-fused peer)!
    let mut ab = ModuleBuilder::new();
    let (_af0, ab0, ap0) = ab.begin_function(f_sym, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (af1, ab1, ap1) = ab.begin_function(g_sym, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (tb, tp) = ab.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls) = ab.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    ab.set_region_results(tb, &[fls, tp[0]])?;
    let (_, th) = ab.emit_theta(ab0, tb, &[ap0[0]], std::slice::from_ref(&int_f), sp)?;
    ab.set_region_results(ab0, &th)?;
    // f1 calls f1 (which is in `non_fused` since fused_func = f0!)
    let (_, ac1) = ab.emit_apply(
        ab1,
        ApplyTarget::Direct(af1),
        &[ap1[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    ab.set_region_results(ab1, &ac1)?;
    let after = ab.finish();

    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;
    let groups = vec![ContifySccGroupCert {
        members: vec![FuncId(0), FuncId(1)],
        entry_func: FuncId(0),
        fused_func: FuncId(0),
        kind: ContifySccKind::DeterministicChain,
        shared_slot_count: 1,
        result_count: 1,
    }];
    let cert = ContifySccCert {
        before_digest: bd,
        after_digest: ad,
        cert_digest: compute_contify_scc_cert_digest(bd, ad, &groups),
        groups,
    };
    let err = verify_contify_scc_cert(&before, &after, &cert, &interner).unwrap_err();
    assert!(
        err.to_string()
            .contains("intra-SCC Apply remains in SCC member"),
        "expected intra-SCC Apply rejection in member, got {err}"
    );
    Ok(())
}

/// Coverage test for `contify_scc_check.rs`: rejects duplicate `fused_func` across groups
/// and rejects an intra-SCC `Apply` remaining inside `fused_func`.
#[test]
fn contify_scc_rejects_dup_fused_func_and_intra_scc_apply_in_fused() -> TestRes {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut interner = Interner::new();
    let f0_s = interner.intern("f0");
    let f1_s = interner.intern("f1");
    let f2_s = interner.intern("f2");
    let f3_s = interner.intern("f3");

    // Module with two 2-node SCCs: (f0, f1) and (f2, f3)
    let mut bb = ModuleBuilder::new();
    let (bf0, bb0, bp0) = bb.begin_function(f0_s, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (bf1, bb1, bp1) = bb.begin_function(f1_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (bf2, bb2, bp2) = bb.begin_function(f2_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (bf3, bb3, bp3) = bb.begin_function(f3_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_, c0) = bb.emit_apply(
        bb0,
        ApplyTarget::Direct(bf1),
        &[bp0[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb0, &c0)?;
    let (_, c1) = bb.emit_apply(
        bb1,
        ApplyTarget::Direct(bf0),
        &[bp1[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb1, &c1)?;
    let (_, c2) = bb.emit_apply(
        bb2,
        ApplyTarget::Direct(bf3),
        &[bp2[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb2, &c2)?;
    let (_, c3) = bb.emit_apply(
        bb3,
        ApplyTarget::Direct(bf2),
        &[bp3[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    bb.set_region_results(bb3, &c3)?;
    let before = bb.finish();

    // After: f0 has Theta AND an intra-SCC Apply(f1); f1 returns param; f2/f3 return param
    let mut ab = ModuleBuilder::new();
    let (af0, ab0, ap0) = ab.begin_function(f0_s, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_af1, ab1, ap1) = ab.begin_function(f1_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_af2, ab2, ap2) = ab.begin_function(f2_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_af3, ab3, ap3) = ab.begin_function(f3_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (tb, tp) = ab.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls) = ab.emit_const(tb, ConstVal::Bool(false), bool_f.clone(), sp)?;
    let (_, bad_apply) = ab.emit_apply(
        tb,
        ApplyTarget::Direct(af0),
        &[tp[0]],
        std::slice::from_ref(&int_f),
        sp,
    )?;
    ab.set_region_results(tb, &[fls, bad_apply[0]])?;
    let (_, th) = ab.emit_theta(ab0, tb, &[ap0[0]], std::slice::from_ref(&int_f), sp)?;
    ab.set_region_results(ab0, &th)?;
    ab.set_region_results(ab1, &[ap1[0]])?;
    ab.set_region_results(ab2, &[ap2[0]])?;
    ab.set_region_results(ab3, &[ap3[0]])?;
    let after = ab.finish();

    let bd = alpha_hash_module(&before, &interner)?;
    let ad = alpha_hash_module(&after, &interner)?;

    // Case 1: intra-SCC Apply inside fused_func
    let g1 = vec![ContifySccGroupCert {
        members: vec![FuncId(0), FuncId(1)],
        entry_func: FuncId(0),
        fused_func: FuncId(0),
        kind: ContifySccKind::DeterministicChain,
        shared_slot_count: 1,
        result_count: 1,
    }];
    let cert1 = ContifySccCert {
        before_digest: bd,
        after_digest: ad,
        cert_digest: compute_contify_scc_cert_digest(bd, ad, &g1),
        groups: g1,
    };
    let err1 = verify_contify_scc_cert(&before, &after, &cert1, &interner).unwrap_err();
    assert!(
        err1.to_string()
            .contains("intra-SCC Apply nodes remain inside fused_func"),
        "expected intra-SCC Apply in fused_func rejection, got {err1}"
    );

    // Case 2: duplicate fused_func across two groups (with clean f0)
    let mut ab2b = ModuleBuilder::new();
    let (_bf0b, ab0b, ap0b) =
        ab2b.begin_function(f0_s, &[ParamSpec::new(int_f.clone())], true, sp)?;
    let (_bf1b, ab1b, ap1b) =
        ab2b.begin_function(f1_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_bf2b, ab2r, ap2b) =
        ab2b.begin_function(f2_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (_bf3b, ab3r, ap3b) =
        ab2b.begin_function(f3_s, &[ParamSpec::new(int_f.clone())], false, sp)?;
    let (tb2, tp2) = ab2b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, fls2) = ab2b.emit_const(tb2, ConstVal::Bool(false), bool_f.clone(), sp)?;
    ab2b.set_region_results(tb2, &[fls2, tp2[0]])?;
    let (_, th2) = ab2b.emit_theta(ab0b, tb2, &[ap0b[0]], std::slice::from_ref(&int_f), sp)?;
    ab2b.set_region_results(ab0b, &th2)?;
    ab2b.set_region_results(ab1b, &[ap1b[0]])?;
    ab2b.set_region_results(ab2r, &[ap2b[0]])?;
    ab2b.set_region_results(ab3r, &[ap3b[0]])?;
    let after2 = ab2b.finish();
    let ad2 = alpha_hash_module(&after2, &interner)?;
    let g2 = vec![
        ContifySccGroupCert {
            members: vec![FuncId(0), FuncId(1)],
            entry_func: FuncId(0),
            fused_func: FuncId(0),
            kind: ContifySccKind::DeterministicChain,
            shared_slot_count: 1,
            result_count: 1,
        },
        ContifySccGroupCert {
            members: vec![FuncId(2), FuncId(3)],
            entry_func: FuncId(2),
            fused_func: FuncId(0),
            kind: ContifySccKind::DeterministicChain,
            shared_slot_count: 1,
            result_count: 1,
        },
    ];
    let cert2 = ContifySccCert {
        before_digest: bd,
        after_digest: ad2,
        cert_digest: compute_contify_scc_cert_digest(bd, ad2, &g2),
        groups: g2,
    };
    let err2 = verify_contify_scc_cert(&before, &after2, &cert2, &interner).unwrap_err();
    assert!(
        err2.to_string()
            .contains("duplicate fused_func across contify-scc groups"),
        "expected duplicate fused_func rejection, got {err2}"
    );
    Ok(())
}
