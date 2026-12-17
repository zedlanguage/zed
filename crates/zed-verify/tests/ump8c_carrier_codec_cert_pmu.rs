//! UMP-8C positive multi-carrier / multi-stage codec certification, core
//! adversarial forgery rejection, and Core-0 hardware-PMU `1x -> 8x` scaling
//! suite for [`zed_verify::carrier_codec_cert`].

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    CARRIER_CODEC_CERT_TAG, CarrierCodecCertError as ErrK, CarrierCodecFuseCert,
    CarrierCodecFuseClaims, CarrierCodecStageClaim, CarrierKind as CK, Grade, StageRateKind as SR,
    build_carrier_codec_cert as build, compute_carrier_codec_cert_digest as digest,
    verify_carrier_codec_cert as verify,
};
use zed_zir::{
    ConstVal, EdgeFact, ElseArm, FuncId, ModuleBuilder, NodeId, ParamSpec, PortOp, PrimOp,
    RegionId, RegionKind, ValueId, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res = Result<(), Box<dyn Error>>;
type Bundle = (ZirModule, ZirModule, Interner, CarrierCodecFuseCert);
type Io = (Option<ValueId>, Option<ValueId>, Option<u32>);
const RUNS: usize = 5;

fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}
fn i_f() -> EdgeFact {
    ef(ZirType::Int)
}
fn a_f() -> EdgeFact {
    ef(ZirType::Array(Box::new(ZirType::Int)))
}

fn st(
    id: u32,
    f: FuncId,
    k: (CK, SR),
    n: NodeId,
    io: Io,
    wn: Option<NodeId>,
) -> CarrierCodecStageClaim {
    CarrierCodecStageClaim {
        stage_id: id,
        func: f,
        carrier: k.0,
        rate: k.1,
        stage_nodes: vec![n],
        input_carrier: io.0,
        output_carrier: io.1,
        downstream_stage: io.2,
        error_order_tags: vec![],
        post_witness_nodes: wn.into_iter().collect(),
    }
}

fn cl(
    stages: Vec<CarrierCodecStageClaim>,
    elided: Vec<ValueId>,
    tags: Vec<String>,
) -> CarrierCodecFuseClaims {
    CarrierCodecFuseClaims {
        stages,
        elided_intermediates: elided,
        error_order_proof_tags: tags,
        cryptosafe_excluded: true,
        fuel_invariant: true,
    }
}

fn emit_else(
    mb: &mut ModuleBuilder,
    it: &mut Interner,
    r0: RegionId,
    seed: ValueId,
    atoms: &[&str],
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let (eb, ep) = mb.create_region(RegionKind::ElseBody, &[ParamSpec::new(i_f())])?;
    mb.set_region_results(eb, &[ep[0]])?;
    let mut arms = Vec::new();
    for &name in atoms {
        let sym = it.intern(name);
        let at_f = ef(ZirType::Atom(Some(sym)));
        let (hr, hp) = mb.create_region(
            RegionKind::ElseHandler,
            &[ParamSpec::new(at_f), ParamSpec::new(i_f())],
        )?;
        mb.set_region_results(hr, &[hp[1]])?;
        arms.push(ElseArm {
            atom: sym,
            handler: hr,
        });
    }
    let (en, outs) = mb.emit_else_handle(r0, eb, &arms, None, &[seed], &[i_f()], sp)?;
    Ok((en, outs[0]))
}

fn post_theta(
    it: &mut Interner,
    name: &str,
    adds: usize,
    atoms: &[&str],
) -> Result<(ZirModule, NodeId), Box<dyn Error>> {
    let (f, sp) = (it.intern(name), Span::synthetic());
    let mut post = ModuleBuilder::new();
    let (pfid, pr0, _) = post.begin_function(f, &[], true, sp)?;
    post.set_entry(pfid);
    let (_, seed) = post.emit_const(pr0, ConstVal::Int(Int::from(1)), i_f(), sp)?;
    let (body, bp) = post.create_region(RegionKind::ThetaBody, &[ParamSpec::new(i_f())])?;
    let (_, cond) = post.emit_const(body, ConstVal::Bool(false), ef(ZirType::Bool), sp)?;
    post.set_region_results(body, &[cond, bp[0]])?;
    let (wn, outs) = post.emit_theta(pr0, body, &[seed], &[i_f()], sp)?;
    let mut acc = outs[0];
    for _ in 0..adds {
        acc = post.emit_prim(pr0, PrimOp::Add, &[acc, seed], i_f(), sp)?.1;
    }
    if !atoms.is_empty() {
        acc = emit_else(&mut post, it, pr0, acc, atoms)?.1;
    }
    post.set_region_results(pr0, &[acc])?;
    Ok((post.finish(), wn))
}

fn build_carrier_pair(c: CK) -> Result<Bundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let (f, sp) = (it.intern("fuse_carrier"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (_, c1) = pre.emit_const(r0, ConstVal::Int(Int::from(65)), i_f(), sp)?;
    let mt = ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int));
    let st_t = ZirType::Set(Box::new(ZirType::Int));
    use PrimOp as P;
    let (p_op, p_in, p_f, s_op) = match c {
        CK::Array => (P::ArrayMake, vec![c1], a_f(), P::ArrayLen),
        CK::Seq => (P::SeqMake, vec![c1], a_f(), P::ArrayLen),
        CK::Bytes => (P::BytesMake, vec![c1], ef(ZirType::Bytes), P::BytesLen),
        CK::Utf8Str => (P::StrFromCodepoint, vec![c1], ef(ZirType::Str), P::StrLen),
        CK::Stream => (P::DbspApply, vec![c1, c1, c1, c1], i_f(), P::Neg),
        CK::Map => (P::MapMake, vec![], ef(mt), P::MapLen),
        CK::Set => (P::SetMake, vec![c1], ef(st_t), P::SetLen),
    };
    let (n1, v1) = pre.emit_prim(r0, p_op, &p_in, p_f, sp)?;
    let (n2, v2) = pre.emit_prim(r0, s_op, &[v1], i_f(), sp)?;
    pre.set_region_results(r0, &[v2])?;
    let pre_m = pre.finish();
    let (post_m, wn) = post_theta(&mut it, "fuse_carrier", 0, &[])?;
    let s0 = st(
        0,
        fid,
        (c, SR::OneToOne),
        n1,
        (None, Some(v1), Some(1)),
        Some(wn),
    );
    let s1 = st(
        1,
        fid,
        (c, SR::TerminalSink),
        n2,
        (Some(v1), None, None),
        Some(wn),
    );
    let cert = build(&pre_m, &post_m, &it, cl(vec![s0, s1], vec![v1], vec![]))?;
    Ok((pre_m, post_m, it, cert))
}

fn build_codec_chain(k: usize, pre_a: &[&str], post_a: &[&str]) -> Result<Bundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let (f, sp) = (it.intern("codec_chain"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (_, c1) = pre.emit_const(r0, ConstVal::Int(Int::from(65)), i_f(), sp)?;
    let (n0, v0) = pre.emit_prim(r0, PrimOp::BytesMake, &[c1], ef(ZirType::Bytes), sp)?;
    let (n1, v1) = pre.emit_prim(r0, PrimOp::StrFromBytes, &[v0], ef(ZirType::Str), sp)?;
    let tags: Vec<String> = pre_a.iter().map(|s| format!("#{s}")).collect();
    let mut s1 = st(
        1,
        fid,
        (CK::Utf8Str, SR::ManyToOne),
        n1,
        (Some(v0), Some(v1), Some(2)),
        None,
    );
    s1.error_order_tags.clone_from(&tags);
    let s0 = st(
        0,
        fid,
        (CK::Bytes, SR::OneToMany),
        n0,
        (None, Some(v0), Some(1)),
        None,
    );
    let (mut stages, mut elided) = (vec![s0, s1], vec![v0, v1]);
    let (sn, sv) = if k == 4 {
        let (n2, v2) = pre.emit_prim(r0, PrimOp::StrBytes, &[v1], ef(ZirType::Bytes), sp)?;
        let (n3, v3) = pre.emit_prim(r0, PrimOp::BytesLen, &[v2], i_f(), sp)?;
        stages.push(st(
            2,
            fid,
            (CK::Bytes, SR::FilterMap),
            n2,
            (Some(v1), Some(v2), Some(3)),
            None,
        ));
        elided.push(v2);
        (n3, v3)
    } else {
        pre.emit_prim(r0, PrimOp::StrLen, &[v1], i_f(), sp)?
    };
    let (_, gp) = emit_else(&mut pre, &mut it, r0, sv, pre_a)?;
    pre.set_region_results(r0, &[gp])?;
    let pre_m = pre.finish();
    let (post_m, wn) = post_theta(&mut it, "codec_chain", 0, post_a)?;
    let sid = stages.len() as u32;
    let last = elided.last().copied();
    stages.push(st(
        sid,
        fid,
        (CK::Bytes, SR::TerminalSink),
        sn,
        (last, None, None),
        Some(wn),
    ));
    let cert = build(&pre_m, &post_m, &it, cl(stages, elided, tags))?;
    Ok((pre_m, post_m, it, cert))
}

#[test]
fn positive_all_carriers_and_multistage_codec_chains() -> Res {
    assert_eq!(CARRIER_CODEC_CERT_TAG, "zed.verify.carrier_codec_fuse.v1");
    let kinds = [
        CK::Array,
        CK::Seq,
        CK::Bytes,
        CK::Utf8Str,
        CK::Stream,
        CK::Map,
        CK::Set,
    ];
    for kind in kinds {
        let (p, q, it, cert) = build_carrier_pair(kind)?;
        let a = verify(&p, &q, &it, &cert)?;
        assert_eq!(
            (a.grade, a.verified_stages, a.elided_intermediates_verified),
            (Grade::Proved, 2, 1)
        );
    }
    let atoms = &["badEncoding", "truncated", "outOfBounds", "fuelExhausted"];
    for k in [3, 4] {
        let (p, q, it, cert) = build_codec_chain(k, atoms, atoms)?;
        let a = verify(&p, &q, &it, &cert)?;
        assert_eq!(
            (a.grade, a.verified_stages, a.elided_intermediates_verified),
            (Grade::Proved, k, k - 1)
        );
    }
    Ok(())
}

#[test]
fn adversarial_core_forgeries_fail_closed() -> Res {
    let (p, q, it, base) = build_carrier_pair(CK::Array)?;
    let v = |x: &CarrierCodecFuseCert| verify(&p, &q, &it, x);
    let mut c = base.clone();
    c.pre_zir_hash = Digest::from_bytes([0xAA; 32]);
    assert_eq!(v(&c), Err(ErrK::PreZirHashMismatch));
    let mut c = base.clone();
    c.post_zir_hash = Digest::from_bytes([0xBB; 32]);
    assert_eq!(v(&c), Err(ErrK::PostZirHashMismatch));
    let mut c = base.clone();
    let mut b = *c.cert_digest.as_bytes();
    b[0] ^= 1;
    c.cert_digest = Digest::from_bytes(b);
    assert_eq!(v(&c), Err(ErrK::DigestMismatch));

    let mut c = base;
    c.stages[1].rate = SR::OneToOne;
    c.stages[1].downstream_stage = Some(0);
    c.cert_digest = digest(
        c.pre_zir_hash,
        c.post_zir_hash,
        &c.stages,
        &c.elided_intermediates,
        &c.error_order_proof_tags,
        c.cryptosafe_excluded,
        c.fuel_invariant,
    );
    assert!(matches!(v(&c), Err(ErrK::CyclicStageDependency { .. })));

    let err_cases = [
        (
            &["badEncoding", "truncated"][..],
            &["truncated", "badEncoding"][..],
        ),
        (&["badEncoding"][..], &[][..]),
    ];
    for (a, b) in err_cases {
        let (px, qx, itx, cx) = build_codec_chain(3, a, b)?;
        assert!(matches!(
            verify(&px, &qx, &itx, &cx),
            Err(ErrK::ErrorOrderViolation { .. })
        ));
    }

    let (mut ep, pb, itb, bb) = build_carrier_pair(CK::Bytes)?;
    let body = ep.funcs.get(bb.stages[0].func).ok_or("no func")?.body;
    ep.regions
        .get_mut(body)
        .ok_or("no reg")?
        .results
        .push(bb.elided_intermediates[0]);
    let ec = build(
        &ep,
        &pb,
        &itb,
        cl(bb.stages, bb.elided_intermediates, vec![]),
    )?;
    assert!(matches!(
        verify(&ep, &pb, &itb, &ec),
        Err(ErrK::EscapingIntermediate { .. })
    ));

    let (mut cp, pc, itc, bc) = build_carrier_pair(CK::Array)?;
    cp.cryptosafe_funcs.push(bc.stages[0].func);
    let cc = build(
        &cp,
        &pc,
        &itc,
        cl(bc.stages, bc.elided_intermediates, vec![]),
    )?;
    assert!(matches!(
        verify(&cp, &pc, &itc, &cc),
        Err(ErrK::CryptosafeViolation { .. })
    ));

    let mut it2 = Interner::new();
    let (f, port, sp) = (it2.intern("imp"), it2.intern("io"), Span::synthetic());
    let sf = ef(ZirType::State(port));
    let mut pb = ModuleBuilder::new();
    let (pf, pr, pp) = pb.begin_function(f, &[ParamSpec::new(sf.clone())], true, sp)?;
    pb.set_entry(pf);
    let (pn, po) = pb.emit_port_call(pr, port, PortOp::Read, &[pp[0]], &[i_f(), sf], sp)?;
    pb.set_region_results(pr, &[po[0], po[1]])?;
    let im = pb.finish();
    let s0 = st(
        0,
        pf,
        (CK::Stream, SR::TerminalSink),
        pn,
        (None, None, None),
        Some(pn),
    );
    let ic = build(&im, &im, &it2, cl(vec![s0], vec![], vec![]))?;
    assert!(matches!(
        verify(&im, &im, &it2, &ic),
        Err(ErrK::ImpureStageNode { .. })
    ));
    Ok(())
}

fn build_pmu_chain(n: usize) -> Result<Bundle, Box<dyn Error>> {
    let mut it = Interner::new();
    let (f, sp) = (it.intern("pmu_codec"), Span::synthetic());
    let mut pre = ModuleBuilder::new();
    let (fid, r0, _) = pre.begin_function(f, &[], true, sp)?;
    pre.set_entry(fid);
    let (_, c1) = pre.emit_const(r0, ConstVal::Int(Int::from(7)), i_f(), sp)?;
    let (mut stages, mut elided) = (Vec::with_capacity(n + 1), Vec::with_capacity(n));
    let (n0, mut prev) = pre.emit_prim(r0, PrimOp::ArrayMake, &[c1], a_f(), sp)?;
    stages.push(st(
        0,
        fid,
        (CK::Array, SR::OneToOne),
        n0,
        (None, Some(prev), Some(1)),
        None,
    ));
    elided.push(prev);
    for i in 1..n {
        let (ni, vi) = pre.emit_prim(r0, PrimOp::ArrayPush, &[prev, c1], a_f(), sp)?;
        let io = (Some(prev), Some(vi), Some((i + 1) as u32));
        stages.push(st(i as u32, fid, (CK::Array, SR::OneToOne), ni, io, None));
        elided.push(vi);
        prev = vi;
    }
    let (sn, sv) = pre.emit_prim(r0, PrimOp::ArrayLen, &[prev], i_f(), sp)?;
    pre.set_region_results(r0, &[sv])?;
    let pre_m = pre.finish();
    let (post_m, wn) = post_theta(&mut it, "pmu_codec", n, &[])?;
    let sink = st(
        n as u32,
        fid,
        (CK::Array, SR::TerminalSink),
        sn,
        (Some(prev), None, None),
        Some(wn),
    );
    stages.push(sink);
    let cert = build(&pre_m, &post_m, &it, cl(stages, elided, vec![]))?;
    Ok((pre_m, post_m, it, cert))
}

#[test]
fn pmu_verify_and_digest_and_negative_controls() -> Res {
    let rep = check_scaling(
        "ump8c_verify_cert_64_to_512",
        64,
        RUNS,
        |n| build_pmu_chain(n).ok(),
        |s| {
            s.as_ref().map_or(0, |(p, q, it, c)| {
                verify(p, q, it, c).map_or(0, |a| a.verified_stages)
            })
        },
    )?;
    eprintln!(
        "[ump8c_pmu] linear: {:?} work={:.2}x bytes={:?}",
        rep.metric, rep.work_ratio, rep.bytes_ratio
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    let bad = !rep.work_ratio.is_finite()
        || rep.work_ratio >= HARD_LIMIT_RATIO
        || rep
            .bytes_ratio
            .is_some_and(|b| !b.is_finite() || b >= HARD_LIMIT_RATIO);
    if bad {
        return Err(format!("scaling out of bounds (pref {PREFERRED_RATIO:.1}x)").into());
    }

    let o1 = check_scaling(
        "ump8c_cert_digest_o1",
        1024,
        RUNS,
        |n| {
            (
                n,
                Digest::from_bytes([0x11; 32]),
                Digest::from_bytes([0x22; 32]),
            )
        },
        |&(_, a, b)| {
            let mut acc = a;
            for _ in 0..128 {
                acc = digest(black_box(acc), black_box(b), &[], &[], &[], true, true);
            }
            black_box(acc)
        },
    )?;
    eprintln!(
        "[ump8c_pmu] o1_digest: {:?} work={:.2}x bytes={:?}",
        o1.metric, o1.work_ratio, o1.bytes_ratio
    );
    o1.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    o1.assert_bytes(BytesExpectation::ExpectZero)?;

    let quad = check_scaling(
        "ump8c_neg_quadratic",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i * 5 + j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));
    let alloc = check_scaling(
        "ump8c_neg_unexpected_alloc",
        64,
        RUNS,
        |n| n,
        |&n| black_box(vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
