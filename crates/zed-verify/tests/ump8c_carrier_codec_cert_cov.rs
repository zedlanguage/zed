//! Exhaustive adversarial forgery & edge-case coverage suite for
//! [`zed_verify::carrier_codec_cert`] (`>= 95.00%` unrounded R/F/L coverage).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CarrierCodecCertError, CarrierCodecFuseCert, CarrierCodecFuseClaims, CarrierCodecStageClaim,
    CarrierKind, StageRateKind, build_carrier_codec_cert, compute_carrier_codec_cert_digest,
    verify_carrier_codec_cert,
};
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, FuncId, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp,
    RegionKind, ValueId, ZirModule, ZirType,
};

type Res = Result<(), Box<dyn Error>>;

fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn b_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn a_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn st(
    id: u32,
    func: FuncId,
    carrier: CarrierKind,
    rate: StageRateKind,
    node: NodeId,
    io: (Option<ValueId>, Option<ValueId>, Option<u32>),
    wn: NodeId,
) -> CarrierCodecStageClaim {
    CarrierCodecStageClaim {
        stage_id: id,
        func,
        carrier,
        rate,
        stage_nodes: vec![node],
        input_carrier: io.0,
        output_carrier: io.1,
        downstream_stage: io.2,
        error_order_tags: vec![],
        post_witness_nodes: vec![wn],
    }
}

fn mk_claims(stages: Vec<CarrierCodecStageClaim>, elided: Vec<ValueId>) -> CarrierCodecFuseClaims {
    CarrierCodecFuseClaims {
        stages,
        elided_intermediates: elided,
        error_order_proof_tags: vec![],
        cryptosafe_excluded: true,
        fuel_invariant: true,
    }
}

fn rehash(c: &mut CarrierCodecFuseCert) {
    c.cert_digest = compute_carrier_codec_cert_digest(
        c.pre_zir_hash,
        c.post_zir_hash,
        &c.stages,
        &c.elided_intermediates,
        &c.error_order_proof_tags,
        c.cryptosafe_excluded,
        c.fuel_invariant,
    );
}

fn simple_pair() -> Result<(ZirModule, ZirModule, Interner, CarrierCodecFuseCert), Box<dyn Error>> {
    let mut it = Interner::new();
    let (f, sp) = (it.intern("f"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (_, c1) = pre.emit_const(r0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    let (n1, v1) = pre.emit_prim(r0, PrimOp::ArrayMake, &[c1], a_f(), sp)?;
    let (n2, v2) = pre.emit_prim(r0, PrimOp::ArrayLen, &[v1], i_f(), sp)?;
    pre.set_region_results(r0, &[v2])?;
    let pre_m = pre.finish();

    let mut post = ModuleBuilder::new();
    let (pfid, pr0, _) = post.begin_function(f, &[], true, sp)?;
    post.set_entry(pfid);
    let (wn, wv) = post.emit_const(pr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    post.set_region_results(pr0, &[wv])?;
    let post_m = post.finish();

    let s0 = st(
        0,
        fid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        n1,
        (None, Some(v1), Some(1)),
        wn,
    );
    let s1 = st(
        1,
        fid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        n2,
        (Some(v1), None, None),
        wn,
    );
    let cert = build_carrier_codec_cert(&pre_m, &post_m, &it, mk_claims(vec![s0, s1], vec![v1]))?;
    Ok((pre_m, post_m, it, cert))
}

#[test]
fn cov_stage_dag_node_and_witness_errors() -> Res {
    let (pre_m, post_m, it, base) = simple_pair()?;
    let run = |c: &CarrierCodecFuseCert| verify_carrier_codec_cert(&pre_m, &post_m, &it, c);

    let mut c = base.clone();
    c.stages.clear();
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::EmptyStageChain)
    ));

    let mut c = base.clone();
    c.cryptosafe_excluded = false;
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::CryptosafeViolation { .. })
    ));

    let mut c = base.clone();
    c.fuel_invariant = false;
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::FuelInvarianceViolation { .. })
    ));

    for mutate in [
        (|x: &mut CarrierCodecFuseCert| x.stages[1].stage_id = 0) as fn(&mut CarrierCodecFuseCert),
        |x| x.stages[0].downstream_stage = Some(42),
        |x| x.stages[1].downstream_stage = Some(0),
    ] {
        let mut c = base.clone();
        mutate(&mut c);
        rehash(&mut c);
        assert!(matches!(
            run(&c),
            Err(CarrierCodecCertError::CyclicStageDependency { .. })
        ));
    }

    let mut c = base.clone();
    c.stages[0].func = FuncId(7);
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::InvalidFunc { .. })
    ));

    for mutate in [
        (|x: &mut CarrierCodecFuseCert| x.stages[0].stage_nodes.clear())
            as fn(&mut CarrierCodecFuseCert),
        |x| x.stages[0].stage_nodes = vec![NodeId(99)],
        |x| {
            let n0 = x.stages[0].stage_nodes[0];
            x.stages[1].stage_nodes.push(n0);
        },
    ] {
        let mut c = base.clone();
        mutate(&mut c);
        rehash(&mut c);
        assert!(matches!(
            run(&c),
            Err(CarrierCodecCertError::InvalidNode { .. })
        ));
    }

    for mutate in [
        (|x: &mut CarrierCodecFuseCert| {
            let v0 = x.elided_intermediates[0];
            x.elided_intermediates.push(v0);
        }) as fn(&mut CarrierCodecFuseCert),
        |x| x.elided_intermediates = vec![ValueId(99)],
        |x| x.stages[0].output_carrier = None,
        |x| x.stages[0].carrier = CarrierKind::Bytes,
        |x| x.stages[1].input_carrier = Some(ValueId(99)),
    ] {
        let mut c = base.clone();
        mutate(&mut c);
        rehash(&mut c);
        assert!(matches!(
            run(&c),
            Err(CarrierCodecCertError::InvalidIntermediate { .. })
        ));
    }

    let mut c = base.clone();
    c.error_order_proof_tags = vec!["#badEncoding".into()];
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::ErrorOrderViolation { .. })
    ));

    let mut c = base.clone();
    c.stages[0].error_order_tags = vec!["#badEncoding".into()];
    c.error_order_proof_tags = vec!["#badEncoding".into()];
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::ErrorOrderViolation { .. })
    ));

    let mut c = base.clone();
    c.stages[0].post_witness_nodes.clear();
    c.stages[1].post_witness_nodes.clear();
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::InvalidPostWitness { .. })
    ));

    let mut c = base.clone();
    c.stages[0].post_witness_nodes = vec![NodeId(99)];
    rehash(&mut c);
    assert!(matches!(
        run(&c),
        Err(CarrierCodecCertError::InvalidPostWitness { .. })
    ));

    let mut same = build_carrier_codec_cert(
        &pre_m,
        &pre_m,
        &it,
        mk_claims(base.stages, base.elided_intermediates),
    )?;
    same.stages[0].post_witness_nodes = vec![NodeId(0)];
    same.stages[1].post_witness_nodes = vec![NodeId(0)];
    rehash(&mut same);
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &pre_m, &it, &same),
        Err(CarrierCodecCertError::ElidedAllocationStillPresent { .. })
    ));
    Ok(())
}

#[test]
fn cov_escapes_indirect_direct_cryptosafe_and_fuel_const() -> Res {
    let mut it = Interner::new();
    let (f, helper, sp) = (it.intern("main"), it.intern("helper"), Span::synthetic());
    let fuel_sym = it.intern("fuelExhausted");

    // 1. Direct call to @cryptosafe + Gamma + ElseHandle default_arm + fuel const mismatch
    let mut pre = ModuleBuilder::new();
    let (hfid, hr0, _) = pre.begin_function(helper, &[], false, sp)?;
    let (_, hc) = pre.emit_const(hr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    pre.set_region_results(hr0, &[hc])?;
    pre.record_cryptosafe(hfid);
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (call_n, _) = pre.emit_apply(r0, ApplyTarget::Direct(hfid), &[], &[i_f()], sp)?;
    let (fa_n, _) = pre.emit_const(
        r0,
        ConstVal::Atom(fuel_sym),
        EdgeFact::typed(ZirType::Atom(Some(fuel_sym))),
        sp,
    )?;
    let (gb1, _) = pre.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g1v) = pre.emit_const(gb1, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    pre.set_region_results(gb1, &[g1v])?;
    let (gb2, _) = pre.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g2v) = pre.emit_const(gb2, ConstVal::Int(Int::from(2)), i_f(), sp)?;
    pre.set_region_results(gb2, &[g2v])?;
    let (_, cond) = pre.emit_const(r0, ConstVal::Bool(true), b_f(), sp)?;
    let (_, gouts) = pre.emit_gamma(r0, cond, &[], &[gb1, gb2], &[i_f()], sp)?;
    let (eb, ep) = pre.create_region(RegionKind::ElseBody, &[ParamSpec::new(i_f())])?;
    pre.set_region_results(eb, &[ep[0]])?;
    let any_at = EdgeFact::typed(ZirType::Atom(None));
    let (def_r, dp) = pre.create_region(
        RegionKind::ElseHandler,
        &[ParamSpec::new(any_at), ParamSpec::new(i_f())],
    )?;
    pre.set_region_results(def_r, &[dp[1]])?;
    let (_, eouts) = pre.emit_else_handle(r0, eb, &[], Some(def_r), &[gouts[0]], &[i_f()], sp)?;
    pre.set_region_results(r0, &[eouts[0]])?;
    let pre_m = pre.finish();

    let mut post = ModuleBuilder::new();
    let (phfid, phr0, _) = post.begin_function(helper, &[], false, sp)?;
    let (_, phc) = post.emit_const(phr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    post.set_region_results(phr0, &[phc])?;
    post.record_cryptosafe(phfid);
    let (pfid, pr0, _) = post.begin_function(f, &[], true, sp)?;
    post.set_entry(pfid);
    let (wn, wv) = post.emit_const(pr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    post.set_region_results(pr0, &[wv])?;
    let post_m = post.finish();

    let s_cs = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        call_n,
        (None, None, None),
        wn,
    );
    let cs_c = build_carrier_codec_cert(&pre_m, &post_m, &it, mk_claims(vec![s_cs], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &post_m, &it, &cs_c),
        Err(CarrierCodecCertError::CryptosafeViolation { .. })
    ));

    let s_fl = st(
        0,
        fid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        fa_n,
        (None, None, None),
        wn,
    );
    let fl_c = build_carrier_codec_cert(&pre_m, &post_m, &it, mk_claims(vec![s_fl], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&pre_m, &post_m, &it, &fl_c),
        Err(CarrierCodecCertError::FuelInvarianceViolation { .. })
    ));

    // 2. Indirect Apply + Impure post witness + Escaping container + Region param elision
    let fn_f = EdgeFact::typed(ZirType::Function {
        params: vec![],
        results: vec![ZirType::Int],
    });
    let mut ib = ModuleBuilder::new();
    let (ifid, ir0, ip) = ib.begin_function(f, &[ParamSpec::new(fn_f)], true, sp)?;
    ib.set_entry(ifid);
    let (an, ao) = ib.emit_apply(ir0, ApplyTarget::Indirect, &[ip[0]], &[i_f()], sp)?;
    ib.set_region_results(ir0, &[ao[0]])?;
    let im = ib.finish();
    let si = st(
        0,
        ifid,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        an,
        (None, None, None),
        an,
    );
    let ic = build_carrier_codec_cert(&im, &im, &it, mk_claims(vec![si], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&im, &im, &it, &ic),
        Err(CarrierCodecCertError::ImpureStageNode { .. })
    ));

    let port = it.intern("io");
    let sf = EdgeFact::typed(ZirType::State(port));
    let mut pb = ModuleBuilder::new();
    let (pf2, pr2, pp2) = pb.begin_function(f, &[ParamSpec::new(sf.clone())], true, sp)?;
    pb.set_entry(pf2);
    let (cn, cv) = pb.emit_const(pr2, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    pb.set_region_results(pr2, &[cv, pp2[0]])?;
    let clean_pre = pb.finish();
    let mut qb = ModuleBuilder::new();
    let (qf2, qr2, qp2) = qb.begin_function(f, &[ParamSpec::new(sf.clone())], true, sp)?;
    qb.set_entry(qf2);
    let (pn, po) = qb.emit_port_call(qr2, port, PortOp::Read, &[qp2[0]], &[i_f(), sf], sp)?;
    qb.set_region_results(qr2, &[po[0], po[1]])?;
    let imp_post = qb.finish();
    let spw = st(
        0,
        pf2,
        CarrierKind::Stream,
        StageRateKind::TerminalSink,
        cn,
        (None, None, None),
        pn,
    );
    let pwc = build_carrier_codec_cert(&clean_pre, &imp_post, &it, mk_claims(vec![spw], vec![]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&clean_pre, &imp_post, &it, &pwc),
        Err(CarrierCodecCertError::InvalidPostWitness { .. })
    ));

    let mut eb2 = ModuleBuilder::new();
    let (efid, er0, _) = eb2.begin_function(f, &[], true, sp)?;
    eb2.set_entry(efid);
    let (_, c1) = eb2.emit_const(er0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    let (n1, v1) = eb2.emit_prim(er0, PrimOp::ArrayMake, &[c1], a_f(), sp)?;
    let tf = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Array(Box::new(ZirType::Int))]));
    let (n2, v2) = eb2.emit_prim(er0, PrimOp::TupleMake, &[v1], tf, sp)?;
    eb2.set_region_results(er0, &[v2])?;
    let em = eb2.finish();
    let e0 = st(
        0,
        efid,
        CarrierKind::Array,
        StageRateKind::OneToOne,
        n1,
        (None, Some(v1), Some(1)),
        n1,
    );
    let e1 = st(
        1,
        efid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        n2,
        (Some(v1), None, None),
        n2,
    );
    let ec = build_carrier_codec_cert(&em, &em, &it, mk_claims(vec![e0, e1], vec![v1]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&em, &em, &it, &ec),
        Err(CarrierCodecCertError::EscapingIntermediate { .. })
    ));

    let mut rp = ModuleBuilder::new();
    let (rfid, rr0, rpar) = rp.begin_function(f, &[ParamSpec::new(a_f())], true, sp)?;
    rp.set_entry(rfid);
    let (rn, rv) = rp.emit_prim(rr0, PrimOp::ArrayLen, &[rpar[0]], i_f(), sp)?;
    rp.set_region_results(rr0, &[rv])?;
    let rm = rp.finish();
    let rs = st(
        0,
        rfid,
        CarrierKind::Array,
        StageRateKind::TerminalSink,
        rn,
        (None, None, None),
        rn,
    );
    let rc = build_carrier_codec_cert(&rm, &rm, &it, mk_claims(vec![rs], vec![rpar[0]]))?;
    assert!(matches!(
        verify_carrier_codec_cert(&rm, &rm, &it, &rc),
        Err(CarrierCodecCertError::InvalidIntermediate { .. })
    ));
    Ok(())
}
