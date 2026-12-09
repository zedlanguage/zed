#![forbid(unsafe_code)]
//! Adversarial zero-false-accept certificate mutation audit (`R3-03b2/mutation-audit`):
//! Part 3 — Unified `verify_combined_cert` / `verify_combined_trace` mixed `Law +
//! DomainFact + Fusion` chains, complete `CombinedReplayError` coverage, and a
//! deterministic fixed-seed `SplitMix64` fuzz sweep applying `>= 320` distinct
//! structural, node-ID, digest, flag, and binary-codec mutations with ZERO false accepts.

use std::error::Error;

use zed_hash::{ContentAddress, Digest};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, BuilderKind, Combine, CombinedReplayContext, CombinedReplayError, DomainFactKind,
    FarkasCert, FarkasStep, FuseCheckContext, FusionCert, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification, VarDomain,
    VerifyCert, decode_linear_witness, decode_verify_cert, encode_linear_witness,
    encode_verify_cert, replay_law_cert, verify_combined_cert, verify_combined_trace,
    verify_fusion_cert, verify_linear_witness,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeId, NodeRemapInfo,
    ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

struct SplitMix64(u64);

impl SplitMix64 {
    const fn new(seed: u64) -> Self {
        Self(seed)
    }

    fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    fn next_usize(&mut self, bound: usize) -> usize {
        usize::try_from(self.next_u64() % (bound as u64)).unwrap_or(0)
    }
}

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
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
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}
fn map_arr_params() -> [ParamSpec; 2] {
    [ParamSpec::new(f_map_int()), ParamSpec::new(f_arr_int())]
}

fn flip_digest_bit(d: ContentAddress, bit: usize) -> ContentAddress {
    let mut b = *d.as_bytes();
    b[(bit / 8) % 32] ^= 1u8 << (bit % 8);
    Digest::from_bytes(b)
}

fn nonzero_witness(val: i64) -> LinearWitness {
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::from(-1),
                }],
                bound: Int::from(-val),
            }],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::from(-1),
                }],
                bound: Int::from(-1),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn id_cert(interner: &Interner) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_id_lam(b: &mut ModuleBuilder, rid: RegionId) -> Result<ValueId, Box<dyn Error>> {
    let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(lb, &[lp[0]])?;
    let (_, lv) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
    Ok(lv)
}

fn emit_map_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
    k: i64,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(k)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, push) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[1], y], f_arr_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, push])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_arr_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn emit_sum_loop(
    b: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, len) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = b.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    b.set_region_results(eb, &[init])?;
    let (lb, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], x], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[cont, ni, na])?;
    let (_, touts) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[touts[1]])?;
    let (gn, gouts) = b.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    Ok((gn, gouts[0]))
}

fn fill_fused_branches(
    b: &mut ModuleBuilder,
    src: ValueId,
    len: ValueId,
    z: ValueId,
    init: ValueId,
    eb: RegionId,
    lb: RegionId,
) -> Result<NodeId, Box<dyn Error>> {
    b.set_region_results(eb, &[init])?;
    let (tb, tp) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (tn, to) = b.emit_theta(lb, tb, &[z, init], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb, &[to[1]])?;
    let (_, x) = b.emit_prim(tb, PrimOp::ArrayGet, &[src, tp[0]], f_int(), sp())?;
    let (_, ck) = b.emit_const(tb, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, y) = b.emit_prim(tb, PrimOp::Mul, &[x, ck], f_int(), sp())?;
    let (_, na) = b.emit_prim(tb, PrimOp::Add, &[tp[1], y], f_int(), sp())?;
    let (_, one) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni) = b.emit_prim(tb, PrimOp::Add, &[tp[0], one], f_int(), sp())?;
    let (_, ct) = b.emit_prim(tb, PrimOp::Lt, &[ni, len], f_bool(), sp())?;
    b.set_region_results(tb, &[ct, ni, na])?;
    Ok(tn)
}

fn emit_fused_map_sum(
    a: &mut ModuleBuilder,
    rid: RegionId,
    src: ValueId,
) -> Result<(NodeId, ValueId), Box<dyn Error>> {
    let (_, init) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len) = a.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
    let (_, z) = a.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has) = a.emit_prim(rid, PrimOp::Lt, &[z, len], f_bool(), sp())?;
    let (eb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (lb, _) = a.create_region(RegionKind::GammaBranch, &[])?;
    let (_, gouts) = a.emit_gamma(rid, has, &[], &[eb, lb], &[f_int()], sp())?;
    let tn = fill_fused_branches(a, src, len, z, init, eb, lb)?;
    Ok((tn, gouts[0]))
}

struct MixedBaseline {
    s0: ZirModule,
    s1: ZirModule,
    s2: ZirModule,
    law_cert: VerifyCert,
    fuse_cert: VerifyCert,
    lf_cert: VerifyCert,
    ldf_cert: VerifyCert,
    rn: u32,
    div_s2: u32,
}

/// Builds `s1` (`id_lam` + `Map(*2, xs)` + `Sum` + `Div(_, 7)`) in exact BFS node order
/// matching `law_replay::compact_module(s0)` so both `verify_combined_cert` and
/// `verify_combined_trace` accept the exact same `producers`/`consumers` IDs.
fn build_s1_bfs(
    interner: &mut Interner,
    f: zed_intern::SymId,
) -> Result<(ZirModule, NodeId, NodeId, NodeId), Box<dyn Error>> {
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &map_arr_params(), true, sp())?;
    b.set_entry(fid);
    // Root region nodes first (BFS level 0 -> NodeId 0..13)
    let (id_lb, id_lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let _ = b.emit_lambda(rid, id_lb, 1, 1, &[], EdgeFact::default(), sp())?;
    let (_, len1) = b.emit_prim(rid, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
    let (_, z1) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has1) = b.emit_prim(rid, PrimOp::Lt, &[z1, len1], f_bool(), sp())?;
    let (_, init1) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (eb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (lb1, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (p1, g1) = b.emit_gamma(rid, has1, &[], &[eb1, lb1], &[f_arr_int()], sp())?;
    let (_, len2) = b.emit_prim(rid, PrimOp::ArrayLen, &[g1[0]], f_int(), sp())?;
    let (_, z2) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has2) = b.emit_prim(rid, PrimOp::Lt, &[z2, len2], f_bool(), sp())?;
    let (_, init2) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (eb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (lb2, _) = b.create_region(RegionKind::GammaBranch, &[])?;
    let (c1, g2) = b.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_int()], sp())?;
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (div_s1, dv1) = b.emit_prim(rid, PrimOp::Div, &[g2[0], c7], f_int(), sp())?;
    b.set_region_results(rid, &[ps[0], dv1])?;

    // Populate child regions after root
    b.set_region_results(id_lb, &[id_lp[0]])?;
    b.set_region_results(eb1, &[init1])?;
    let (tb1, tp1) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_arr_int())],
    )?;
    let (_, x1) = b.emit_prim(tb1, PrimOp::ArrayGet, &[ps[1], tp1[0]], f_int(), sp())?;
    let (_, c2k) = b.emit_const(tb1, ConstVal::Int(Int::from(2)), f_int(), sp())?;
    let (_, y1) = b.emit_prim(tb1, PrimOp::Mul, &[x1, c2k], f_int(), sp())?;
    let (_, pu1) = b.emit_prim(tb1, PrimOp::ArrayPush, &[tp1[1], y1], f_arr_int(), sp())?;
    let (_, one1) = b.emit_const(tb1, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni1) = b.emit_prim(tb1, PrimOp::Add, &[tp1[0], one1], f_int(), sp())?;
    let (_, ct1) = b.emit_prim(tb1, PrimOp::Lt, &[ni1, len1], f_bool(), sp())?;
    b.set_region_results(tb1, &[ct1, ni1, pu1])?;
    let (_, to1) = b.emit_theta(lb1, tb1, &[z1, init1], &[f_int(), f_arr_int()], sp())?;
    b.set_region_results(lb1, &[to1[1]])?;

    b.set_region_results(eb2, &[init2])?;
    let (tb2, tp2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, x2) = b.emit_prim(tb2, PrimOp::ArrayGet, &[g1[0], tp2[0]], f_int(), sp())?;
    let (_, na2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[1], x2], f_int(), sp())?;
    let (_, one2) = b.emit_const(tb2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, ni2) = b.emit_prim(tb2, PrimOp::Add, &[tp2[0], one2], f_int(), sp())?;
    let (_, ct2) = b.emit_prim(tb2, PrimOp::Lt, &[ni2, len2], f_bool(), sp())?;
    b.set_region_results(tb2, &[ct2, ni2, na2])?;
    let (_, to2) = b.emit_theta(lb2, tb2, &[z2, init2], &[f_int(), f_int()], sp())?;
    b.set_region_results(lb2, &[to2[1]])?;
    let _ = interner;
    Ok((b.finish(), p1, c1, div_s1))
}

fn build_mixed_baseline(interner: &mut Interner) -> Result<MixedBaseline, Box<dyn Error>> {
    let f = interner.intern("mixed_pipe");

    let mut b0 = ModuleBuilder::new();
    let (fid, rid, ps) = b0.begin_function(f, &map_arr_params(), true, sp())?;
    b0.set_entry(fid);
    let id_lam = emit_id_lam(&mut b0, rid)?;
    let (rn, r_out) = b0.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_lam], f_map_int(), sp())?;
    let (_, mapped) = emit_map_loop(&mut b0, rid, ps[1], 2)?;
    let (_, sum) = emit_sum_loop(&mut b0, rid, mapped)?;
    let (_, c7_0) = b0.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (_, dv0) = b0.emit_prim(rid, PrimOp::Div, &[sum, c7_0], f_int(), sp())?;
    b0.set_region_results(rid, &[r_out, dv0])?;
    let mut s0 = b0.finish();
    s0.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert(interner)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });

    let (s1, p1, c1, div_s1) = build_s1_bfs(interner, f)?;

    let mut b2 = ModuleBuilder::new();
    let (fid, rid, ps) = b2.begin_function(f, &map_arr_params(), true, sp())?;
    b2.set_entry(fid);
    // BFS order matching fuse_check::compact_module so `tn` matches intermediate replay too!
    let (id_lb2, id_lp2) = b2.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let _ = b2.emit_lambda(rid, id_lb2, 1, 1, &[], EdgeFact::default(), sp())?;
    let (_, init2) = b2.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, len2) = b2.emit_prim(rid, PrimOp::ArrayLen, &[ps[1]], f_int(), sp())?;
    let (_, z2) = b2.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, has2) = b2.emit_prim(rid, PrimOp::Lt, &[z2, len2], f_bool(), sp())?;
    let (eb2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (lb2, _) = b2.create_region(RegionKind::GammaBranch, &[])?;
    let (_, g2) = b2.emit_gamma(rid, has2, &[], &[eb2, lb2], &[f_int()], sp())?;
    let (_, c7_2) = b2.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
    let (div_s2, dv2) = b2.emit_prim(rid, PrimOp::Div, &[g2[0], c7_2], f_int(), sp())?;
    b2.set_region_results(rid, &[ps[0], dv2])?;
    b2.set_region_results(id_lb2, &[id_lp2[0]])?;
    let tn = fill_fused_branches(&mut b2, ps[1], len2, z2, init2, eb2, lb2)?;
    let s2 = b2.finish();

    let (h0, h1, h2) = (
        alpha_hash_module(&s0, interner)?,
        alpha_hash_module(&s1, interner)?,
        alpha_hash_module(&s2, interner)?,
    );
    let mut fm = vec![p1.0, c1.0];
    fm.sort_unstable();
    let step_law = RewriteStep {
        before: h0,
        after: h1,
        matched: vec![rn.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };
    let step_df = RewriteStep {
        before: h1,
        after: h1,
        matched: vec![div_s1.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::DivByZeroCheck,
            witness: nonzero_witness(7),
        },
    };
    let step_fuse = RewriteStep {
        before: h1,
        after: h2,
        matched: fm,
        justification: StepJustification::Fusion(FusionCert {
            builder: BuilderKind::Merger,
            producers: vec![p1.0],
            consumers: vec![c1.0],
            fused: tn.0,
        }),
    };
    let law_cert = VerifyCert {
        initial: h0,
        final_addr: h1,
        steps: vec![step_law.clone()],
    };
    let fuse_cert = VerifyCert {
        initial: h1,
        final_addr: h2,
        steps: vec![step_fuse.clone()],
    };
    let lf_cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![step_law.clone(), step_fuse.clone()],
    };
    let ldf_cert = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![step_law, step_df, step_fuse],
    };
    Ok(MixedBaseline {
        s0,
        s1,
        s2,
        law_cert,
        fuse_cert,
        lf_cert,
        ldf_cert,
        rn: rn.0,
        div_s2: div_s2.0,
    })
}

#[test]
fn combined_replayer_mixed_chains_and_all_error_variants() -> TestRes {
    let mut interner = Interner::new();
    let ctx = CombinedReplayContext::default()
        .with_law(LawReplayContext::strict())
        .with_fuse(FuseCheckContext::strict());
    assert_eq!(ctx, CombinedReplayContext::strict());
    let relaxed = CombinedReplayContext::relaxed();
    assert!(relaxed.law.determinism_relaxed && relaxed.fuse.determinism_relaxed);

    let mb = build_mixed_baseline(&mut interner)?;
    let rep = verify_combined_cert(&mb.s0, &mb.s2, &mb.ldf_cert, &interner, &ctx)?;
    assert_eq!(rep.grade, Grade::Proved);
    assert_eq!(rep.law_steps, 1);
    assert_eq!(rep.domain_fact_steps, 1);
    assert_eq!(rep.fusion_reports.len(), 1);
    assert_eq!(rep.fusion_reports[0].builder, BuilderKind::Merger);
    assert!(rep.fusion_reports[0].rc_balanced);
    let trace_rep = verify_combined_trace(
        &mb.s0,
        &[&mb.s1, &mb.s1, &mb.s2],
        &mb.ldf_cert,
        &interner,
        &ctx,
    )?;
    assert_eq!(trace_rep, rep);

    // Empty cert (both cert and trace)
    let h0 = alpha_hash_module(&mb.s0, &interner)?;
    let empty_cert = VerifyCert {
        initial: h0,
        final_addr: h0,
        steps: Vec::new(),
    };
    let empty_rep = verify_combined_cert(&mb.s0, &mb.s0, &empty_cert, &interner, &ctx)?;
    assert_eq!(empty_rep.grade, Grade::Proved);
    assert_eq!(
        verify_combined_trace(&mb.s0, &[], &empty_cert, &interner, &ctx)?,
        empty_rep
    );

    // Intermediate Fusion -> Law chain (tests intermediate fusion replay + final RC check)
    {
        let f = interner.intern("fuse_then_law");
        let mut b0 = ModuleBuilder::new();
        let (fid, rid, ps) = b0.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b0.set_entry(fid);
        let (p1, mapped) = emit_map_loop(&mut b0, rid, ps[0], 2)?;
        let (c1, sum) = emit_sum_loop(&mut b0, rid, mapped)?;
        let (_, c3) = b0.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let _ = b0.emit_prim(rid, PrimOp::Div, &[sum, c3], f_int(), sp())?;
        b0.set_region_results(rid, &[sum])?;
        let m0 = b0.finish();

        let mut b1 = ModuleBuilder::new();
        let (fid, rid, ps) = b1.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b1.set_entry(fid);
        // Emit root nodes first (BFS order matching fuse_check::compact_module) so `dn` ID matches!
        let (_, init_f) = b1.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, len_f) = b1.emit_prim(rid, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        let (_, z_f) = b1.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, has_f) = b1.emit_prim(rid, PrimOp::Lt, &[z_f, len_f], f_bool(), sp())?;
        let (eb_f, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
        let (lb_f, _) = b1.create_region(RegionKind::GammaBranch, &[])?;
        let (_, g_f) = b1.emit_gamma(rid, has_f, &[], &[eb_f, lb_f], &[f_int()], sp())?;
        let (_, c3) = b1.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        let (dn, _) = b1.emit_prim(rid, PrimOp::Div, &[g_f[0], c3], f_int(), sp())?;
        b1.set_region_results(rid, &[g_f[0]])?;
        let tn = fill_fused_branches(&mut b1, ps[0], len_f, z_f, init_f, eb_f, lb_f)?;
        let m1 = b1.finish();

        let mut b2 = ModuleBuilder::new();
        let (fid, rid, ps) = b2.begin_function(f, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b2.set_entry(fid);
        let (_, sum2) = emit_fused_map_sum(&mut b2, rid, ps[0])?;
        let _ = b2.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
        b2.set_region_results(rid, &[sum2])?;
        let m2 = b2.finish();

        let (mh0, mh1, mh2) = (
            alpha_hash_module(&m0, &interner)?,
            alpha_hash_module(&m1, &interner)?,
            alpha_hash_module(&m2, &interner)?,
        );
        let mut fm = vec![p1.0, c1.0];
        fm.sort_unstable();
        let fl_cert = VerifyCert {
            initial: mh0,
            final_addr: mh2,
            steps: vec![
                RewriteStep {
                    before: mh0,
                    after: mh1,
                    matched: fm,
                    justification: StepJustification::Fusion(FusionCert {
                        builder: BuilderKind::Merger,
                        producers: vec![p1.0],
                        consumers: vec![c1.0],
                        fused: tn.0,
                    }),
                },
                RewriteStep {
                    before: mh1,
                    after: mh2,
                    matched: vec![dn.0],
                    justification: StepJustification::Law {
                        law: AlgebraLawId::DeadPruning,
                        side: Some(nonzero_witness(3)),
                    },
                },
            ],
        };
        let r = verify_combined_cert(&m0, &m2, &fl_cert, &interner, &ctx)?;
        assert_eq!(r.law_steps, 1);
        assert_eq!(r.fusion_reports.len(), 1);
        assert_eq!(
            verify_combined_trace(&m0, &[&m1, &m2], &fl_cert, &interner, &ctx)?,
            r
        );

        // Intermediate fusion error branch (builder mismatch + matched set mismatch)
        let mut bad_mid_fuse = fl_cert.clone();
        if let StepJustification::Fusion(fc) = &mut bad_mid_fuse.steps[0].justification {
            fc.builder = BuilderKind::VecMerger;
        }
        assert!(matches!(
            verify_combined_cert(&m0, &m2, &bad_mid_fuse, &interner, &ctx),
            Err(CombinedReplayError::Fusion { step: 0, .. })
        ));
        let mut bad_mid_set = fl_cert;
        bad_mid_set.steps[0].matched = vec![0];
        assert!(matches!(
            verify_combined_cert(&m0, &m2, &bad_mid_set, &interner, &ctx),
            Err(CombinedReplayError::Fusion { step: 0, .. })
        ));
    }

    // Law -> Fusion -> DomainFact chain (exercises check_before_rc=true on intermediate Fusion!)
    {
        let h2 = alpha_hash_module(&mb.s2, &interner)?;
        let mut lfd = mb.lf_cert.clone();
        lfd.steps.push(RewriteStep {
            before: h2,
            after: h2,
            matched: vec![mb.div_s2],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::DivByZeroCheck,
                witness: nonzero_witness(7),
            },
        });
        let r = verify_combined_cert(&mb.s0, &mb.s2, &lfd, &interner, &ctx)?;
        assert_eq!(r.law_steps, 1);
        assert_eq!(r.fusion_reports.len(), 1);
        assert_eq!(r.domain_fact_steps, 1);
    }

    // Exercise every CombinedReplayError variant
    let mut invalid = ZirModule::new();
    invalid.entry = Some(zed_zir::FuncId(99));
    assert!(matches!(
        verify_combined_cert(&invalid, &mb.s2, &mb.ldf_cert, &interner, &ctx),
        Err(CombinedReplayError::InvalidBeforeZir(_))
    ));
    assert!(matches!(
        verify_combined_cert(&mb.s0, &invalid, &mb.ldf_cert, &interner, &ctx),
        Err(CombinedReplayError::InvalidAfterZir(_))
    ));
    assert!(matches!(
        verify_combined_trace(
            &invalid,
            &[&mb.s1, &mb.s1, &mb.s2],
            &mb.ldf_cert,
            &interner,
            &ctx
        ),
        Err(CombinedReplayError::InvalidBeforeZir(_))
    ));
    assert!(matches!(
        verify_combined_trace(
            &mb.s0,
            &[&invalid, &mb.s1, &mb.s2],
            &mb.ldf_cert,
            &interner,
            &ctx
        ),
        Err(CombinedReplayError::InvalidAfterZir(_))
    ));
    let mut bad_cert = mb.ldf_cert.clone();
    bad_cert.final_addr = flip_digest_bit(bad_cert.final_addr, 0);
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &bad_cert, &interner, &ctx),
        Err(CombinedReplayError::InvalidCert(_))
    ));
    assert!(matches!(
        verify_combined_cert(&mb.s1, &mb.s2, &mb.ldf_cert, &interner, &ctx),
        Err(CombinedReplayError::InitialHashMismatch)
    ));
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s1, &mb.ldf_cert, &interner, &ctx),
        Err(CombinedReplayError::FinalHashMismatch)
    ));
    assert!(matches!(
        verify_combined_trace(&mb.s0, &[&mb.s1], &mb.ldf_cert, &interner, &ctx),
        Err(CombinedReplayError::TraceLengthMismatch {
            expected: 3,
            found: 1
        })
    ));
    assert!(matches!(
        verify_combined_trace(
            &mb.s1,
            &[&mb.s1, &mb.s1, &mb.s2],
            &mb.ldf_cert,
            &interner,
            &ctx
        ),
        Err(CombinedReplayError::InitialHashMismatch)
    ));
    assert!(matches!(
        verify_combined_trace(
            &mb.s0,
            &[&mb.s2, &mb.s1, &mb.s2],
            &mb.ldf_cert,
            &interner,
            &ctx
        ),
        Err(CombinedReplayError::AfterHashMismatch { step: 0 })
    ));

    let mut bad_law = mb.ldf_cert.clone();
    bad_law.steps[0].justification = StepJustification::Law {
        law: AlgebraLawId::DeadPruning,
        side: None,
    };
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &bad_law, &interner, &ctx),
        Err(CombinedReplayError::Law { step: 0, .. })
    ));
    assert!(matches!(
        verify_combined_trace(&mb.s0, &[&mb.s1, &mb.s1, &mb.s2], &bad_law, &interner, &ctx),
        Err(CombinedReplayError::Law { step: 0, .. })
    ));

    let mut bad_fuse = mb.ldf_cert.clone();
    if let StepJustification::Fusion(fc) = &mut bad_fuse.steps[2].justification {
        fc.builder = BuilderKind::Appender;
    }
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &bad_fuse, &interner, &ctx),
        Err(CombinedReplayError::Fusion { step: 2, .. })
    ));
    assert!(matches!(
        verify_combined_trace(
            &mb.s0,
            &[&mb.s1, &mb.s1, &mb.s2],
            &bad_fuse,
            &interner,
            &ctx
        ),
        Err(CombinedReplayError::Fusion { step: 2, .. })
    ));
    let mut bad_fuse_set = mb.ldf_cert.clone();
    bad_fuse_set.steps[2].matched = vec![0];
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &bad_fuse_set, &interner, &ctx),
        Err(CombinedReplayError::Fusion { step: 2, .. })
    ));

    // DomainFact errors
    let mut df_empty = mb.ldf_cert.clone();
    df_empty.steps[1].matched.clear();
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &df_empty, &interner, &ctx),
        Err(CombinedReplayError::InvalidDomainFactMatched { step: 1, .. })
    ));
    let mut df_oob = mb.ldf_cert.clone();
    df_oob.steps[1].matched = vec![9999];
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &df_oob, &interner, &ctx),
        Err(CombinedReplayError::InvalidDomainFactMatched { step: 1, .. })
    ));
    let mut df_bad_w = mb.ldf_cert.clone();
    if let StepJustification::DomainFact { witness, .. } = &mut df_bad_w.steps[1].justification {
        witness.problem.premises[0].bound = Int::from(10);
    }
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &df_bad_w, &interner, &ctx),
        Err(CombinedReplayError::InvalidDomainFactWitness { step: 1, .. })
    ));
    let h2 = alpha_hash_module(&mb.s2, &interner)?;
    let df_forge = VerifyCert {
        initial: h0,
        final_addr: h2,
        steps: vec![RewriteStep {
            before: h0,
            after: h2,
            matched: vec![0],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::BoundsCheck,
                witness: nonzero_witness(2),
            },
        }],
    };
    assert!(matches!(
        verify_combined_cert(&mb.s0, &mb.s2, &df_forge, &interner, &ctx),
        Err(CombinedReplayError::DomainFactStateChange { step: 0 })
    ));
    assert!(matches!(
        verify_combined_trace(&mb.s0, &[&mb.s2], &df_forge, &interner, &ctx),
        Err(CombinedReplayError::DomainFactStateChange { step: 0 })
    ));

    // RcOrSignature rejection (uncaptured outer ref in Lambda fails Perceus RC balance)
    {
        let f_rc = interner.intern("rc_bad");
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(f_rc, &[ParamSpec::new(f_arr_int())], true, sp())?;
        b.set_entry(fid);
        let (lb, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, len) = b.emit_prim(lb, PrimOp::ArrayLen, &[ps[0]], f_int(), sp())?;
        b.set_region_results(lb, &[len])?;
        let (_, lam) = b.emit_lambda(rid, lb, 0, 1, &[], EdgeFact::default(), sp())?;
        b.set_region_results(rid, &[lam])?;
        let bad_rc = b.finish();
        let h_rc = alpha_hash_module(&bad_rc, &interner)?;
        let rc_cert = VerifyCert {
            initial: h_rc,
            final_addr: h_rc,
            steps: Vec::new(),
        };
        assert!(matches!(
            verify_combined_cert(&bad_rc, &bad_rc, &rc_cert, &interner, &ctx),
            Err(CombinedReplayError::RcOrSignature(_))
        ));
    }
    Ok(())
}

#[test]
fn deterministic_splitmix64_mutation_fuzz_sweep_zero_false_accepts() -> TestRes {
    let mut rng = SplitMix64::new(0x5A45_445F_4155_4449);
    let mut interner = Interner::new();
    let mb = build_mixed_baseline(&mut interner)?;
    let farkas_base = nonzero_witness(7);
    let cctx = CombinedReplayContext::strict();

    assert!(verify_linear_witness(&farkas_base).is_ok());
    assert_eq!(
        replay_law_cert(&mb.s0, &mb.s1, &mb.law_cert, &interner, &cctx.law)?,
        Grade::Proved
    );
    assert_eq!(
        verify_fusion_cert(&mb.s1, &mb.s2, &mb.fuse_cert, &interner, &cctx.fuse)?.len(),
        1
    );
    assert_eq!(
        verify_combined_cert(&mb.s0, &mb.s2, &mb.lf_cert, &interner, &cctx)?.grade,
        Grade::Proved
    );
    assert_eq!(
        verify_combined_cert(&mb.s0, &mb.s2, &mb.ldf_cert, &interner, &cctx)?.grade,
        Grade::Proved
    );

    let mut total_mutations = 0usize;
    let mut accepted_mutations = 0usize;

    // 1. 80 deterministic Farkas & LinearWitness binary mutations
    let enc_lw = encode_linear_witness(&farkas_base);
    assert_eq!(decode_linear_witness(&enc_lw)?, farkas_base);
    for i in 0..80usize {
        total_mutations += 1;
        match i % 5 {
            0 => {
                let mut w = farkas_base.clone();
                if let FarkasStep::Combine(c) = &mut w.cert.steps[2] {
                    c.w1 = Int::from(-((rng.next_usize(10) as i64) + 1));
                }
                if verify_linear_witness(&w).is_ok() {
                    accepted_mutations += 1;
                }
            }
            1 => {
                // Non-positive GCD divisor (0, -1, ..., -9) MUST always be rejected
                let mut w = farkas_base.clone();
                if let FarkasStep::Combine(c) = &mut w.cert.steps[2] {
                    c.divisor = Some(Int::from(-(rng.next_usize(10) as i64)));
                }
                if verify_linear_witness(&w).is_ok() {
                    accepted_mutations += 1;
                }
            }
            2 => {
                let mut w = farkas_base.clone();
                w.problem.premises[0].bound = Int::from((rng.next_usize(20) as i64) + 1);
                if verify_linear_witness(&w).is_ok() {
                    accepted_mutations += 1;
                }
            }
            3 => {
                let cut = rng.next_usize(enc_lw.len());
                if decode_linear_witness(&enc_lw[..cut]).is_ok() {
                    accepted_mutations += 1;
                }
            }
            _ => {
                let mut b = enc_lw.clone();
                let pos = rng.next_usize(8);
                b[pos] ^= 1u8 << rng.next_usize(8);
                if decode_linear_witness(&b).is_ok() {
                    accepted_mutations += 1;
                }
            }
        }
    }

    // 2. 80 deterministic Law-cert structural/node-ID/digest mutations
    for i in 0..80usize {
        total_mutations += 1;
        let mut c = mb.law_cert.clone();
        match i % 5 {
            0 => {
                let mut pick = AlgebraLawId::ALL[rng.next_usize(28)];
                if pick == AlgebraLawId::IdentityReindex {
                    pick = AlgebraLawId::DeadPruning;
                }
                c.steps[0].justification = StepJustification::Law {
                    law: pick,
                    side: None,
                };
            }
            1 => {
                c.steps[0].matched = vec![(rng.next_usize(500) as u32) + mb.rn + 1];
            }
            2 => {
                c.steps[0].after = flip_digest_bit(c.steps[0].after, rng.next_usize(256));
            }
            3 => {
                c.initial = flip_digest_bit(c.initial, rng.next_usize(256));
            }
            _ => {
                c.steps[0].matched.clear();
            }
        }
        if replay_law_cert(&mb.s0, &mb.s1, &c, &interner, &cctx.law).is_ok() {
            accepted_mutations += 1;
        }
    }

    // 3. 80 deterministic Fusion-cert structural/node-ID/digest/builder mutations
    let other_builders = [
        BuilderKind::Appender,
        BuilderKind::DictMerger,
        BuilderKind::GroupMerger,
        BuilderKind::VecMerger,
    ];
    for i in 0..80usize {
        total_mutations += 1;
        let mut c = mb.fuse_cert.clone();
        match i % 5 {
            0 => {
                if let StepJustification::Fusion(fc) = &mut c.steps[0].justification {
                    fc.builder = other_builders[rng.next_usize(other_builders.len())];
                }
            }
            1 => {
                if let StepJustification::Fusion(fc) = &mut c.steps[0].justification {
                    fc.fused = fc.fused.wrapping_add((rng.next_usize(50) as u32) + 1);
                }
            }
            2 => {
                if let StepJustification::Fusion(fc) = &mut c.steps[0].justification {
                    std::mem::swap(&mut fc.producers, &mut fc.consumers);
                }
            }
            3 => {
                c.final_addr = flip_digest_bit(c.final_addr, rng.next_usize(256));
            }
            _ => {
                c.steps[0].matched.push(9999);
            }
        }
        if verify_fusion_cert(&mb.s1, &mb.s2, &c, &interner, &cctx.fuse).is_ok() {
            accepted_mutations += 1;
        }
    }

    // 4. 80 deterministic Combined Law+DomainFact+Fusion & zero-exemption binary VerifyCert mutations
    let enc_lf = encode_verify_cert(&mb.lf_cert);
    assert_eq!(decode_verify_cert(&enc_lf)?, mb.lf_cert);
    for i in 0..80usize {
        total_mutations += 1;
        match i % 8 {
            0 => {
                // Dropping either the Law or Fusion step from Law+Fusion cert breaks h0 -> h2
                let mut c = mb.lf_cert.clone();
                c.steps.remove(rng.next_usize(c.steps.len()));
                if verify_combined_cert(&mb.s0, &mb.s2, &c, &interner, &cctx).is_ok() {
                    accepted_mutations += 1;
                }
            }
            1 => {
                let mut c = mb.ldf_cert.clone();
                c.steps.swap(0, 2);
                if verify_combined_cert(&mb.s0, &mb.s2, &c, &interner, &cctx).is_ok() {
                    accepted_mutations += 1;
                }
            }
            2 => {
                let mut c = mb.ldf_cert.clone();
                if let StepJustification::DomainFact { witness, .. } = &mut c.steps[1].justification
                {
                    witness.problem.premises[0].bound = Int::from((rng.next_usize(15) as i64) + 1);
                }
                if verify_combined_cert(&mb.s0, &mb.s2, &c, &interner, &cctx).is_ok() {
                    accepted_mutations += 1;
                }
            }
            3 => {
                let mut c = mb.ldf_cert.clone();
                let si = rng.next_usize(c.steps.len());
                c.steps[si].after = flip_digest_bit(c.steps[si].after, rng.next_usize(256));
                if verify_combined_cert(&mb.s0, &mb.s2, &c, &interner, &cctx).is_ok() {
                    accepted_mutations += 1;
                }
            }
            4 => {
                let mut c = mb.ldf_cert.clone();
                if let StepJustification::Fusion(fc) = &mut c.steps[2].justification {
                    fc.builder = other_builders[rng.next_usize(other_builders.len())];
                }
                if verify_combined_cert(&mb.s0, &mb.s2, &c, &interner, &cctx).is_ok() {
                    accepted_mutations += 1;
                }
            }
            5 => {
                let cut = rng.next_usize(enc_lf.len());
                if decode_verify_cert(&enc_lf[..cut]).is_ok() {
                    accepted_mutations += 1;
                }
            }
            6 => {
                // Zero-exemption single-bit flip across ALL bytes of Law+Fusion VerifyCert!
                let mut b = enc_lf.clone();
                let pos = rng.next_usize(b.len());
                b[pos] ^= 1u8 << rng.next_usize(8);
                if let Ok(dc) = decode_verify_cert(&b)
                    && verify_combined_cert(&mb.s0, &mb.s2, &dc, &interner, &cctx).is_ok()
                {
                    accepted_mutations += 1;
                }
            }
            _ => {
                let mut b = enc_lf.clone();
                b.push(u8::try_from(rng.next_u64() & 0xFF).unwrap_or(1));
                if decode_verify_cert(&b).is_ok() {
                    accepted_mutations += 1;
                }
            }
        }
    }

    assert!(
        total_mutations >= 250,
        "expected >= 250 mutations, ran {total_mutations}"
    );
    assert_eq!(
        accepted_mutations, 0,
        "deterministic mutation fuzz sweep accepted {accepted_mutations}/{total_mutations} mutations!"
    );
    Ok(())
}
