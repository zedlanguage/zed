//! Pre-`v0.0.1` adversarial soundness regression tests for `zed-verify`.
//!
//! Proves `verify_contify_scc_cert` rejects silent body mutations to non-SCC
//! functions even when signatures/exports are unchanged and digests are
//! recomputed for the tampered module, while continuing to accept valid
//! contifications where a non-SCC function calls an SCC member.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    ContifySccCert, ContifySccCheckError, ContifySccGroupCert, ContifySccKind,
    compute_contify_scc_cert_digest, verify_contify_scc_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, ParamSpec, PrimOp, RegionKind,
    ZirModule, ZirType, alpha_hash_module,
};

type Res = Result<(), Box<dyn Error>>;

fn build_scc_plus_non_scc(
    interner: &mut Interner,
    helper_const_after: i64,
    helper_calls_scc: bool,
) -> Result<(ZirModule, ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let one_int = [int_f.clone()];

    // `before`: mutual tail-recursive SCC {f0, f1} + non-SCC `helper`.
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(
        interner.intern("even"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (f1, r1, p1) = b.begin_function(
        interner.intern("odd"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_fh, rh, ph) = b.begin_function(
        interner.intern("helper"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(f0);

    let (_, c0) = b.emit_apply(r0, ApplyTarget::Direct(f1), &[p0[0]], &one_int, sp)?;
    b.set_region_results(r0, &[c0[0]])?;
    let (_, c1) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &one_int, sp)?;
    b.set_region_results(r1, &[c1[0]])?;

    if helper_calls_scc {
        let (_, ch) = b.emit_apply(rh, ApplyTarget::Direct(f0), &[ph[0]], &one_int, sp)?;
        let (_, k) = b.emit_const(rh, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(rh, PrimOp::Add, &[ch[0], k], int_f.clone(), sp)?;
        b.set_region_results(rh, &[sum])?;
    } else {
        let (_, k) = b.emit_const(rh, ConstVal::Int(Int::from(7)), int_f.clone(), sp)?;
        let (_, sum) = b.emit_prim(rh, PrimOp::Add, &[ph[0], k], int_f.clone(), sp)?;
        b.set_region_results(rh, &[sum])?;
    }
    let before = b.finish();

    // `after`: f0 fused into Theta, f1 delegates to f0, `helper` has `helper_const_after`.
    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(
        interner.intern("even"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    let (_af1, ar1, ap1) = a.begin_function(
        interner.intern("odd"),
        &[ParamSpec::new(int_f.clone())],
        false,
        sp,
    )?;
    let (_afh, arh, aph) = a.begin_function(
        interner.intern("helper"),
        &[ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    a.set_entry(af0);

    let (tb, tp) = a.create_region(RegionKind::ThetaBody, &[ParamSpec::new(int_f.clone())])?;
    let (_, cont) = a.emit_const(tb, ConstVal::Bool(false), bool_f, sp)?;
    a.set_region_results(tb, &[cont, tp[0]])?;
    let (_, th_out) = a.emit_theta(ar0, tb, &[ap0[0]], &one_int, sp)?;
    a.set_region_results(ar0, &[th_out[0]])?;
    let (_, call0) = a.emit_apply(ar1, ApplyTarget::Direct(af0), &[ap1[0]], &one_int, sp)?;
    a.set_region_results(ar1, &[call0[0]])?;

    if helper_calls_scc {
        let (_, ch) = a.emit_apply(arh, ApplyTarget::Direct(af0), &[aph[0]], &one_int, sp)?;
        let (_, k) = a.emit_const(
            arh,
            ConstVal::Int(Int::from(helper_const_after)),
            int_f.clone(),
            sp,
        )?;
        let (_, sum) = a.emit_prim(arh, PrimOp::Add, &[ch[0], k], int_f, sp)?;
        a.set_region_results(arh, &[sum])?;
    } else {
        let (_, k) = a.emit_const(
            arh,
            ConstVal::Int(Int::from(helper_const_after)),
            int_f.clone(),
            sp,
        )?;
        let (_, sum) = a.emit_prim(arh, PrimOp::Add, &[aph[0], k], int_f, sp)?;
        a.set_region_results(arh, &[sum])?;
    }
    let after = a.finish();
    Ok((before, after, f0, f1))
}

fn make_cert(
    before: &ZirModule,
    after: &ZirModule,
    interner: &Interner,
    f0: FuncId,
    f1: FuncId,
) -> Result<ContifySccCert, Box<dyn Error>> {
    let groups = vec![ContifySccGroupCert {
        kind: ContifySccKind::DeterministicChain,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    }];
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

#[test]
fn contify_scc_rejects_silent_non_scc_body_mutation_and_allows_scc_caller() -> Res {
    let mut interner = Interner::new();

    // 1. Valid contification where non-SCC helper is preserved (and calls SCC member f0) passes.
    let (b_ok, a_ok, f0, f1) = build_scc_plus_non_scc(&mut interner, 7, true)?;
    let cert_ok = make_cert(&b_ok, &a_ok, &interner, f0, f1)?;
    verify_contify_scc_cert(&b_ok, &a_ok, &cert_ok, &interner)?;

    // 2. Silent constant mutation (7 -> 999) in non-SCC helper MUST fail closed!
    let (b_bad, a_bad, bf0, bf1) = build_scc_plus_non_scc(&mut interner, 999, false)?;
    let cert_bad = make_cert(&b_bad, &a_bad, &interner, bf0, bf1)?;
    assert!(matches!(
        verify_contify_scc_cert(&b_bad, &a_bad, &cert_bad, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 3. Silent constant mutation (7 -> 999) in non-SCC helper that calls SCC MUST fail closed!
    let (b_bad2, a_bad2, b2f0, b2f1) = build_scc_plus_non_scc(&mut interner, 999, true)?;
    let cert_bad2 = make_cert(&b_bad2, &a_bad2, &interner, b2f0, b2f1)?;
    assert!(matches!(
        verify_contify_scc_cert(&b_bad2, &a_bad2, &cert_bad2, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));
    Ok(())
}
