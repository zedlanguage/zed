//! Adversarial soundness tests for `contify_scc_check`: module metadata tampering
//! (`entry`, `cryptosafe_funcs`, `memoized_funcs`), dropped non-SCC functions, and
//! non-SCC function signature/export tampering.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccCheckError, ContifySccGroupCert, ContifySccKind,
    compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, ForkMode, FuncId, JoinMode, ModuleBuilder,
    ParForkEmitSpec, ParamSpec, RegionKind, WorkQuantum, ZirModule, ZirType, alpha_hash_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn make_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    groups: Vec<ContifySccGroupCert>,
) -> Result<ContifySccCert, Box<dyn Error>> {
    let bd = alpha_hash_module(before, interner)?;
    let ad = alpha_hash_module(after, interner)?;
    let cd = compute_contify_scc_cert_digest(bd, ad, &groups);
    Ok(ContifySccCert {
        before_digest: bd,
        after_digest: ad,
        groups,
        cert_digest: cd,
    })
}

/// Builds `(before, after, f0, f1, helper)` where `(f0, f1)` is a valid mutual tail-call SCC
/// and `helper` is a separate non-SCC function.
type SccFixture = (ZirModule, ZirModule, FuncId, FuncId, FuncId);

fn build_scc_with_helper(
    interner: &mut Interner,
    include_helper_in_after: bool,
) -> Result<SccFixture, Box<dyn Error>> {
    let f0_s = interner.intern("even");
    let f1_s = interner.intern("odd");
    let h_s = interner.intern("helper");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    let (fh, rh, ph) = b.begin_function(h_s, &ps, true, sp())?;
    b.set_entry(f0);
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, _) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(f1), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(r0, cond, &[p0[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;
    let (_, call0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call0)?;
    b.set_region_results(rh, &[ph[0]])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    if include_helper_in_after {
        let (_afh, arh, aph) = a.begin_function(h_s, &ps, true, sp())?;
        a.set_region_results(arh, &[aph[0]])?;
    }
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    a.set_region_results(tb, &[stop, tb_ps[0]])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &th_out)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    let after = a.finish();
    Ok((before, after, af0, af1, fh))
}

#[test]
fn contify_scc_rejects_entry_metadata_and_non_scc_tampering() -> Res {
    let mut interner = Interner::new();
    let (mut before, mut after, f0, f1, fh) = build_scc_with_helper(&mut interner, true)?;
    before.cryptosafe_funcs.push(fh);
    after.cryptosafe_funcs.push(fh);
    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };

    // Baseline valid cert with matching metadata must pass.
    let cert_ok = make_cert(&before, &after, &interner, vec![grp.clone()])?;
    verify_contify_scc_cert(&before, &after, &cert_ok, &interner)?;

    // 1. Tampering with `after.entry` must fail closed.
    let mut bad_entry = after.clone();
    bad_entry.entry = Some(fh);
    let c_entry = make_cert(&before, &bad_entry, &interner, vec![grp.clone()])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &bad_entry, &c_entry, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 2. Stripping `cryptosafe_funcs` from a non-SCC function in `after` must fail closed.
    let mut bad_crypto = after.clone();
    bad_crypto.cryptosafe_funcs.clear();
    let c_crypto = make_cert(&before, &bad_crypto, &interner, vec![grp.clone()])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &bad_crypto, &c_crypto, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 3. Adding/removing `memoized_funcs` in `after` must fail closed.
    let mut bad_memo = after.clone();
    bad_memo.memoized_funcs.push(fh);
    let c_memo = make_cert(&before, &bad_memo, &interner, vec![grp.clone()])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &bad_memo, &c_memo, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 4. Changing exported flag of a non-SCC function in `after` must fail closed.
    let mut bad_non_scc = after.clone();
    if let Some(fdef) = bad_non_scc.funcs.get_mut(fh) {
        fdef.exported = false;
    }
    let c_non_scc = make_cert(&before, &bad_non_scc, &interner, vec![grp.clone()])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &bad_non_scc, &c_non_scc, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 5. Dropping a non-SCC function in `after` must fail closed.
    let (b_drop, a_drop, df0, df1, _) = build_scc_with_helper(&mut interner, false)?;
    let d_grp = ContifySccGroupCert {
        entry_func: df0,
        fused_func: df0,
        members: vec![df0, df1],
        ..grp
    };
    let c_drop = make_cert(&b_drop, &a_drop, &interner, vec![d_grp])?;
    assert!(matches!(
        verify_contify_scc_cert(&b_drop, &a_drop, &c_drop, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));
    Ok(())
}

#[test]
fn contify_scc_scans_nested_regions_and_rejects_oob_member() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (before, after, f0, f1, _) = build_scc_with_helper(&mut interner, true)?;

    // 1. Out-of-bounds member FuncId in cert group must fail closed.
    let oob_grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, FuncId(99)],
        shared_slot_count: 1,
        result_count: 1,
    };
    let c_oob = make_cert(&before, &after, &interner, vec![oob_grp])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &c_oob, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 2. Build an `after` whose fused_func Theta wraps Gamma + ElseHandle + ParFork (with hidden
    //    intra-SCC Apply inside ParFork) so `scan_region_tree` exercises all region containers.
    let f0_s = interner.intern("even");
    let f1_s = interner.intern("odd");
    let h_s = interner.intern("helper");
    let x_s = interner.intern("x");
    let tag_s = interner.intern("err");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    let (afh, arh, aph) = a.begin_function(h_s, &ps, true, sp())?;
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (gb0, gb0_ps) = a.create_region(RegionKind::GammaBranch, &p_anon)?;
    a.set_region_results(gb0, &[gb0_ps[0]])?;
    let (gb1, gb1_ps) = a.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (eb, eb_ps) = a.create_region(RegionKind::ElseBody, &p_anon)?;
    let (pb0, pb0_ps) = a.create_region(RegionKind::ParForkBranch, &p_anon)?;
    a.set_region_results(pb0, &[pb0_ps[0]])?;
    let (pb1, pb1_ps) = a.create_region(RegionKind::ParForkBranch, &p_anon)?;
    let (_, hid) = a.emit_apply(
        pb1,
        ApplyTarget::Direct(af1),
        &[pb1_ps[0]],
        &[f_int()],
        sp(),
    )?;
    a.set_region_results(pb1, &hid)?;
    let (_, pfo) = a.emit_par_fork(
        eb,
        ParForkEmitSpec {
            join_mode: JoinMode::All,
            fork_mode: ForkMode::Inline,
            spec_arm_mask: 0,
            guard: None,
            forwarded_inputs: &[eb_ps[0]],
            branches: &[pb0, pb1],
            branch_quanta: vec![WorkQuantum::default(), WorkQuantum::default()],
            out_facts: &[f_int(), f_int()],
            spec_mem_headroom_pct: 0,
            cryptosafe: false,
        },
        sp(),
    )?;
    a.set_region_results(eb, &[pfo[0]])?;
    let (eh_arm, eh_arm_ps) = a.create_region(
        RegionKind::ElseHandler,
        &[p_anon[0].clone(), p_anon[0].clone()],
    )?;
    a.set_region_results(eh_arm, &[eh_arm_ps[0]])?;
    let (eh_def, eh_def_ps) = a.create_region(
        RegionKind::ElseHandler,
        &[p_anon[0].clone(), p_anon[0].clone()],
    )?;
    a.set_region_results(eh_def, &[eh_def_ps[0]])?;
    let (_, eho) = a.emit_else_handle(
        gb1,
        eb,
        &[ElseArm {
            atom: tag_s,
            handler: eh_arm,
        }],
        Some(eh_def),
        &[gb1_ps[0]],
        &[f_int()],
        sp(),
    )?;
    a.set_region_results(gb1, &eho)?;
    let (_, go) = a.emit_gamma(tb, stop, &[tb_ps[0]], &[gb0, gb1], &[f_int()], sp())?;
    a.set_region_results(tb, &[stop, go[0]])?;
    let (_, tho) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &tho)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    a.set_region_results(arh, &[aph[0]])?;
    let mut after_nested = a.finish();
    after_nested.cryptosafe_funcs.push(afh);

    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };
    let c_nested = make_cert(&before, &after_nested, &interner, vec![grp])?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &after_nested, &c_nested, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));
    Ok(())
}

#[test]
fn contify_scc_rejects_invalid_zir_and_interner_and_non_tail_results() -> Result<(), Box<dyn Error>>
{
    let mut interner = Interner::new();
    let (before, after, f0, f1, _) = build_scc_with_helper(&mut interner, true)?;
    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };
    let cert = make_cert(&before, &after, &interner, vec![grp.clone()])?;

    // 1. Invalid `before` module fails closed with InvalidZir.
    let mut inv_before = before.clone();
    inv_before.entry = Some(FuncId(99));
    assert!(matches!(
        verify_contify_scc_cert(&inv_before, &after, &cert, &interner),
        Err(ContifySccCheckError::InvalidZir(_))
    ));

    // 2. Invalid `after` module fails closed with InvalidZir.
    let mut inv_after = after.clone();
    inv_after.entry = Some(FuncId(99));
    assert!(matches!(
        verify_contify_scc_cert(&before, &inv_after, &cert, &interner),
        Err(ContifySccCheckError::InvalidZir(_))
    ));

    // 4. `before` with a Gamma branch returning 2 distinct constants (outs != results) and a
    //    0-result function exercises `tail_result_node` None paths cleanly.
    let f0_s = interner.intern("g0");
    let f1_s = interner.intern("g1");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];
    let mut b2 = ModuleBuilder::new();
    let (bf0, br0, bp0) = b2.begin_function(f0_s, &ps, true, sp())?;
    let (bf1, br1, bp1) = b2.begin_function(f1_s, &ps, true, sp())?;
    b2.set_entry(bf0);
    let (_, cond) = b2.emit_const(br0, ConstVal::Bool(true), f_bool(), sp())?;
    let (gb0, _) = b2.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c1) = b2.emit_const(gb0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let (_, c2) = b2.emit_const(gb0, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    b2.set_region_results(gb0, &[c1, c2])?;
    let (gb1, gb1_ps) = b2.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b2.emit_apply(
        gb1,
        ApplyTarget::Direct(bf1),
        &[gb1_ps[0]],
        &[f_int(), f_int()],
        sp(),
    )?;
    b2.set_region_results(gb1, &call1)?;
    let (_, go) = b2.emit_gamma(br0, cond, &[bp0[0]], &[gb0, gb1], &[f_int(), f_int()], sp())?;
    b2.set_region_results(br0, &go)?;
    let (_, call0) = b2.emit_apply(
        br1,
        ApplyTarget::Direct(bf0),
        &[bp1[0]],
        &[f_int(), f_int()],
        sp(),
    )?;
    b2.set_region_results(br1, &call0)?;
    let b2_mod = b2.finish();
    let g2 = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: bf0,
        fused_func: bf0,
        members: vec![bf0, bf1],
        shared_slot_count: 1,
        result_count: 2,
    };
    let c2_cert = make_cert(&b2_mod, &b2_mod, &interner, vec![g2])?;
    assert!(matches!(
        verify_contify_scc_cert(&b2_mod, &b2_mod, &c2_cert, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 5. 0-result SCC in `before` exercises `results.first()?` returning None.
    let mut b0 = ModuleBuilder::new();
    let (z0, zr0, _) = b0.begin_function(f0_s, &ps, true, sp())?;
    let (z1, zr1, _) = b0.begin_function(f1_s, &ps, true, sp())?;
    b0.set_entry(z0);
    b0.set_region_results(zr0, &[])?;
    b0.set_region_results(zr1, &[])?;
    let b0_mod = b0.finish();
    let g0 = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: z0,
        fused_func: z0,
        members: vec![z0, z1],
        shared_slot_count: 0,
        result_count: 0,
    };
    let c0_cert = make_cert(&b0_mod, &b0_mod, &interner, vec![g0])?;
    assert!(matches!(
        verify_contify_scc_cert(&b0_mod, &b0_mod, &c0_cert, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    Ok(())
}

#[test]
fn contify_scc_handles_non_scc_helper_calls_and_param_tail_return() -> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let f0_s = interner.intern("p0");
    let f1_s = interner.intern("p1");
    let h_s = interner.intern("ext_helper");
    let x_s = interner.intern("x");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    // `before`: f0 has a 3-way Gamma: branch0 returns region param (hits `find_tail_producer`
    // non-NodeOutput), branch1 tail-calls non-SCC `fh` (hits non-member callee), branch2 calls f1.
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    let (fh, rh, ph) = b.begin_function(h_s, &ps, true, sp())?;
    b.set_entry(f0);
    let (_, tag) = b.emit_const(r0, ConstVal::Int(Int::from(0)), f_int(), sp())?;
    let (br0, br0_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    b.set_region_results(br0, &[br0_ps[0]])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call_h) = b.emit_apply(br1, ApplyTarget::Direct(fh), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call_h)?;
    let (br2, br2_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call_f1) =
        b.emit_apply(br2, ApplyTarget::Direct(f1), &[br2_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br2, &call_f1)?;
    let (_, g_out) = b.emit_gamma(r0, tag, &[p0[0]], &[br0, br1, br2], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;
    let (_, call_f0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call_f0)?;
    b.set_region_results(rh, &[ph[0]])?;
    let before = b.finish();

    // `after`: fused f0 Theta body calls non-SCC helper `fh` (allowed; exercises non-member Apply).
    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (_af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    let (afh, arh, aph) = a.begin_function(h_s, &ps, true, sp())?;
    a.set_entry(af0);
    let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
    let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
    let (_, h_out) = a.emit_apply(tb, ApplyTarget::Direct(afh), &[tb_ps[0]], &[f_int()], sp())?;
    a.set_region_results(tb, &[stop, h_out[0]])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?;
    a.set_region_results(ar0, &th_out)?;
    a.set_region_results(ar1, &[ap1[0]])?;
    a.set_region_results(arh, &[aph[0]])?;
    let after = a.finish();

    let grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };
    let cert = make_cert(&before, &after, &interner, vec![grp])?;
    let rep = verify_contify_scc_cert(&before, &after, &cert, &interner)?;
    assert_eq!(rep.groups_verified, 1);
    Ok(())
}
