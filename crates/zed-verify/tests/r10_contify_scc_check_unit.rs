//! Comprehensive fail-closed unit tests for `contify_scc_check.rs` (`>= 95%` R/F/L).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, ParamSpec, RegionKind,
    ZirModule, ZirType, alpha_hash_module,
};

use zed_verify::contify_scc_check::{
    ContifySccCert, ContifySccCheckError, ContifySccGroupCert, ContifySccKind,
    compute_contify_scc_cert_digest, verify_contify_scc_cert,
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

/// Builds a valid 2-function mutual tail-call SCC `(f0 -> f1 -> f0)` plus optional `after` with `Theta`.
fn build_mutual_scc_pair(
    interner: &mut Interner,
    include_theta_after: bool,
    leave_intra_apply: bool,
    extra_after_nodes: bool,
) -> Result<(ZirModule, ZirModule, FuncId, FuncId), Box<dyn Error>> {
    let f0_s = interner.intern("even");
    let f1_s = interner.intern("odd");
    let x_s = interner.intern("x");
    let boom = interner.intern("boom");
    let ps = [ParamSpec {
        name: Some(x_s),
        fact: f_int(),
    }];
    let p_anon = [ParamSpec {
        name: None,
        fact: f_int(),
    }];

    // Before module: f0 calls f1 in tail position (inside Gamma), f1 calls f0 in tail position.
    let mut b = ModuleBuilder::new();
    let (f0, r0, p0) = b.begin_function(f0_s, &ps, true, sp())?;
    let (f1, r1, p1) = b.begin_function(f1_s, &ps, true, sp())?;
    b.set_entry(f0);
    let (_, cond) = b.emit_const(r0, ConstVal::Bool(true), f_bool(), sp())?;
    let (br0, br0_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, c0) = b.emit_const(br0, ConstVal::Int(Int::from(1)), f_int(), sp())?;
    let _ = br0_ps[0];
    b.set_region_results(br0, &[c0])?;
    let (br1, br1_ps) = b.create_region(RegionKind::GammaBranch, &p_anon)?;
    let (_, call1) = b.emit_apply(br1, ApplyTarget::Direct(f1), &[br1_ps[0]], &[f_int()], sp())?;
    b.set_region_results(br1, &call1)?;
    let (_, g_out) = b.emit_gamma(r0, cond, &[p0[0]], &[br0, br1], &[f_int()], sp())?;
    b.set_region_results(r0, &g_out)?;

    let (_, call0) = b.emit_apply(r1, ApplyTarget::Direct(f0), &[p1[0]], &[f_int()], sp())?;
    b.set_region_results(r1, &call0)?;
    let before = b.finish();

    // After module: f0 optionally has a Theta (and optional Lambda/ElseHandle/intra-SCC Apply).
    let mut a = ModuleBuilder::new();
    let (af0, ar0, ap0) = a.begin_function(f0_s, &ps, true, sp())?;
    let (af1, ar1, ap1) = a.begin_function(f1_s, &ps, true, sp())?;
    a.set_entry(af0);
    let ret_val = if include_theta_after {
        let (tb, tb_ps) = a.create_region(RegionKind::ThetaBody, &p_anon)?;
        let tp = tb_ps[0];
        let (_, stop) = a.emit_const(tb, ConstVal::Bool(false), f_bool(), sp())?;
        let next_v = if leave_intra_apply {
            a.emit_apply(tb, ApplyTarget::Direct(af1), &[tp], &[f_int()], sp())?
                .1[0]
        } else if extra_after_nodes {
            let (lb, lb_ps) = a.create_region(RegionKind::Lambda, &p_anon)?;
            a.set_region_results(lb, &[lb_ps[0]])?;
            let _ = a.emit_lambda(
                tb,
                lb,
                1,
                1,
                &[],
                EdgeFact::typed(ZirType::Function {
                    params: vec![ZirType::Int],
                    results: vec![ZirType::Int],
                }),
                sp(),
            )?;
            let (eb, _) = a.create_region(RegionKind::ElseBody, &[])?;
            let (_, ev) = a.emit_const(eb, ConstVal::Int(Int::from(7)), f_int(), sp())?;
            a.set_region_results(eb, &[ev])?;
            let atom_p = [ParamSpec {
                name: None,
                fact: EdgeFact::typed(ZirType::Atom(None)),
            }];
            let (ea, _) = a.create_region(RegionKind::ElseHandler, &atom_p)?;
            let (_, av) = a.emit_const(ea, ConstVal::Int(Int::from(8)), f_int(), sp())?;
            a.set_region_results(ea, &[av])?;
            let (ed, _) = a.create_region(RegionKind::ElseHandler, &atom_p)?;
            let (_, dv) = a.emit_const(ed, ConstVal::Int(Int::from(9)), f_int(), sp())?;
            a.set_region_results(ed, &[dv])?;
            a.emit_else_handle(
                tb,
                eb,
                &[ElseArm {
                    atom: boom,
                    handler: ea,
                }],
                Some(ed),
                &[],
                &[f_int()],
                sp(),
            )?
            .1[0]
        } else {
            tp
        };
        a.set_region_results(tb, &[stop, next_v])?;
        a.emit_theta(ar0, tb, &[ap0[0]], &[f_int()], sp())?.1[0]
    } else {
        ap0[0]
    };
    a.set_region_results(ar0, &[ret_val])?;
    a.set_region_results(ar1, &[ap1[0]])?;
    let after = a.finish();
    Ok((before, after, af0, af1))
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

#[test]
fn contify_scc_check_accepts_valid_and_rejects_every_tamper_mode() -> Res {
    let mut interner = Interner::new();
    let (before, after, f0, f1) = build_mutual_scc_pair(&mut interner, true, false, true)?;
    let valid_grp = ContifySccGroupCert {
        kind: ContifySccKind::StateMachine,
        entry_func: f0,
        fused_func: f0,
        members: vec![f0, f1],
        shared_slot_count: 1,
        result_count: 1,
    };

    // 1. Valid StateMachine & DeterministicChain certificates pass
    let cert_ok = make_cert(&before, &after, &interner, vec![valid_grp.clone()])?;
    let rep = verify_contify_scc_cert(&before, &after, &cert_ok, &interner)?;
    assert_eq!(rep.groups_verified, 1);
    assert_eq!(rep.state_machines_verified, 1);

    let mut chain_grp = valid_grp.clone();
    chain_grp.kind = ContifySccKind::DeterministicChain;
    let cert_chain = make_cert(&before, &after, &interner, vec![chain_grp])?;
    assert_eq!(
        verify_contify_scc_cert(&before, &after, &cert_chain, &interner)?.chain_cycles_verified,
        1
    );

    // 2. Empty cert: passes when identical, fails when digest changed
    let cert_empty_ok = make_cert(&before, &before, &interner, Vec::new())?;
    assert_eq!(
        verify_contify_scc_cert(&before, &before, &cert_empty_ok, &interner)?.groups_verified,
        0
    );
    let cert_empty_bad = make_cert(&before, &after, &interner, Vec::new())?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &cert_empty_bad, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 3. Digest mismatches (before, after, cert)
    let mut bad = cert_ok.clone();
    bad.before_digest = Digest::from_bytes([1; 32]);
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &bad, &interner),
        Err(ContifySccCheckError::CertMismatch { .. })
    ));
    let mut bad = cert_ok.clone();
    bad.after_digest = Digest::from_bytes([2; 32]);
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &bad, &interner),
        Err(ContifySccCheckError::CertMismatch { .. })
    ));
    let mut bad = cert_ok.clone();
    bad.cert_digest = Digest::from_bytes([3; 32]);
    assert!(matches!(
        verify_contify_scc_cert(&before, &after, &bad, &interner),
        Err(ContifySccCheckError::CertMismatch { .. })
    ));

    // 4. Group metadata errors: < 2 members, entry not member, duplicate member, missing FuncId, result_count mismatch
    let bad_cases = [
        ContifySccGroupCert {
            members: vec![f0],
            ..valid_grp.clone()
        },
        ContifySccGroupCert {
            entry_func: FuncId(99),
            ..valid_grp.clone()
        },
        ContifySccGroupCert {
            members: vec![f0, f0],
            ..valid_grp.clone()
        },
        ContifySccGroupCert {
            members: vec![f0, FuncId(99)],
            ..valid_grp.clone()
        },
        ContifySccGroupCert {
            result_count: 2,
            ..valid_grp.clone()
        },
        ContifySccGroupCert {
            fused_func: FuncId(99),
            ..valid_grp.clone()
        },
    ];
    for grp in bad_cases {
        let c = make_cert(&before, &after, &interner, vec![grp])?;
        assert!(verify_contify_scc_cert(&before, &after, &c, &interner).is_err());
    }

    // 5. Cryptosafe member rejected
    let mut before_crypto = before.clone();
    before_crypto.cryptosafe_funcs.push(f0);
    let c_crypto = make_cert(&before_crypto, &after, &interner, vec![valid_grp.clone()])?;
    assert!(matches!(
        verify_contify_scc_cert(&before_crypto, &after, &c_crypto, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 6. Missing Theta in after rejected; remaining intra-SCC Apply in after rejected
    let (b_no_th, a_no_th, nf0, nf1) = build_mutual_scc_pair(&mut interner, false, false, false)?;
    let g_no_th = ContifySccGroupCert {
        entry_func: nf0,
        fused_func: nf0,
        members: vec![nf0, nf1],
        ..valid_grp.clone()
    };
    let c_no_th = make_cert(&b_no_th, &a_no_th, &interner, vec![g_no_th])?;
    assert!(matches!(
        verify_contify_scc_cert(&b_no_th, &a_no_th, &c_no_th, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    let (b_rem, a_rem, rf0, rf1) = build_mutual_scc_pair(&mut interner, true, true, false)?;
    let g_rem = ContifySccGroupCert {
        entry_func: rf0,
        fused_func: rf0,
        members: vec![rf0, rf1],
        ..valid_grp.clone()
    };
    let c_rem = make_cert(&b_rem, &a_rem, &interner, vec![g_rem])?;
    assert!(matches!(
        verify_contify_scc_cert(&b_rem, &a_rem, &c_rem, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    // 7. Non-SCC before rejected; changed signature arity rejected
    let c_nonscc = make_cert(&after, &after, &interner, vec![valid_grp])?;
    assert!(matches!(
        verify_contify_scc_cert(&after, &after, &c_nonscc, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));

    let mut arity_b = ModuleBuilder::new();
    let x_s = interner.intern("x");
    let y_s = interner.intern("y");
    let (af0, ar0, ap0) = arity_b.begin_function(
        interner.intern("even"),
        &[
            ParamSpec {
                name: Some(x_s),
                fact: f_int(),
            },
            ParamSpec {
                name: Some(y_s),
                fact: f_int(),
            },
        ],
        true,
        sp(),
    )?;
    let (af1, ar1, ap1) = arity_b.begin_function(
        interner.intern("odd"),
        &[ParamSpec {
            name: Some(x_s),
            fact: f_int(),
        }],
        true,
        sp(),
    )?;
    arity_b.set_entry(af0);
    arity_b.set_region_results(ar0, &[ap0[0]])?;
    arity_b.set_region_results(ar1, &[ap1[0]])?;
    let after_arity = arity_b.finish();
    let c_arity = make_cert(
        &before,
        &after_arity,
        &interner,
        vec![ContifySccGroupCert {
            kind: ContifySccKind::StateMachine,
            entry_func: af0,
            fused_func: af0,
            members: vec![af0, af1],
            shared_slot_count: 1,
            result_count: 1,
        }],
    )?;
    assert!(matches!(
        verify_contify_scc_cert(&before, &after_arity, &c_arity, &interner),
        Err(ContifySccCheckError::TransitionMismatch { .. })
    ));
    Ok(())
}
