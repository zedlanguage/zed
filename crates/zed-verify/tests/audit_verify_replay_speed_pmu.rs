#![forbid(unsafe_code)]
//! Independent tiny-TCB certificate replay, 6-table compaction, Farkas/Presburger
//! discharge, and BKN07/ZIR termination verification soundness + Core-0 PMU scaling suite.

use std::error::Error;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_hash::Digest;
use zed_intern::{Interner, StringInterner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_verify::termination::{
    NumericEdgeWitness, build_guarded_linear_decrease_witness, build_weak_non_increase_witness,
};
use zed_verify::{
    AlgebraLawId as Law, CertError as CE, FarkasError as FE, ProofExpr as PE,
    StepJustification as SJ, TerminationVerifyError as TE, *,
};
use zed_zir::*;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type Res<T = ()> = Result<T, Box<dyn Error>>;
type SixTuple = (
    ZirModule,
    ZirModule,
    VerifyCert,
    Interner,
    CombinedReplayContext,
);
type PresTuple = (LawContext, Vec<SymId>, Vec<PE>, PE);
struct RawBytes(Vec<u8>);

fn i_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}

fn mk_digest(tag: u64) -> Digest {
    let mut b = [0u8; 32];
    b[..8].copy_from_slice(&tag.to_le_bytes());
    Digest::from_bytes(b)
}

fn mk_fusion(producers: Vec<u32>, consumers: Vec<u32>) -> SJ {
    SJ::Fusion(FusionCert {
        builder: BuilderKind::VecMerger,
        producers,
        consumers,
        fused: 1,
    })
}

fn valid_witness(val: i64) -> LinearWitness {
    let c = FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1);
    let premises = vec![LinearIneq::from_pairs(&[(0, -1)], -val)];
    let goal = Some(LinearIneq::from_pairs(&[(0, -1)], -1));
    let steps = vec![FarkasStep::Premise(0), FarkasStep::NegatedGoal, c];
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises,
            goal,
        },
        cert: FarkasCert { steps },
    }
}

fn build_mixed_verify_cert(n: usize) -> (VerifyCert, Vec<u8>) {
    let mut steps: Vec<RewriteStep> = Vec::with_capacity(n);
    for i in 0..n {
        let before = if i == 0 {
            mk_digest(1)
        } else {
            steps[i - 1].after
        };
        let nxt = mk_digest(i as u64 + 2);
        let (after, justification) = match i % 4 {
            0 => (
                nxt,
                SJ::Law {
                    law: Law::DeadPruning,
                    side: Some(valid_witness(5)),
                },
            ),
            1 => (
                nxt,
                SJ::law_with_sides(Law::DeadPruning, vec![valid_witness(4), valid_witness(9)]),
            ),
            2 => (nxt, mk_fusion(vec![1, 3], vec![2, 4])),
            _ => (
                before,
                SJ::DomainFact {
                    kind: DomainFactKind::DivByZeroCheck,
                    witness: valid_witness(5),
                },
            ),
        };
        steps.push(RewriteStep {
            before,
            after,
            matched: vec![i as u32 + 1],
            justification,
        });
    }
    let final_addr = steps.last().map_or_else(|| mk_digest(1), |s| s.after);
    let cert = VerifyCert {
        initial: mk_digest(1),
        final_addr,
        steps,
    };
    let bytes = encode_verify_cert(&cert);
    (cert, bytes)
}

fn build_six_table_module(
    int: &mut Interner,
    units: usize,
    dead: usize,
) -> Res<(ZirModule, Vec<u32>)> {
    let (sp, pi) = (Span::synthetic(), [ParamSpec::typed(None, ZirType::Int)]);
    let mut b = ModuleBuilder::new();
    let (r0, p0) = b.create_region(RegionKind::Function, &pi)?;
    let f0 = b.add_function(int.intern("f0"), r0, true, sp)?;
    b.set_entry(f0);
    let (r1, p1) = b.create_region(RegionKind::Function, &pi)?;
    let f1 = b.add_function(int.intern("f1"), r1, false, sp)?;
    b.set_region_results(r1, &[p1[0]])?;
    let (mut cur, mut ranks) = (p0[0], vec![(p0[0], None, 0u64)]);
    for u in 0..units {
        let (_, av) = b.emit_prim(r0, PrimOp::Add, &[cur, p0[0]], i_f(), sp)?;
        ranks.push((av, Some(cur), u as u64 + 1));
        cur = av;
    }
    let mut dead_ids = Vec::with_capacity(dead);
    for k in 0..dead {
        let cv = ConstVal::Int(Int::from(k as i64));
        dead_ids.push(b.emit_const(r0, cv, i_f(), sp)?.0.0);
    }
    b.set_region_results(r0, &[cur])?;
    let mut m = b.finish();
    for (v, pred, s) in ranks {
        let rk = VersionRank::new(0, s);
        m.ddg_ranks
            .push(ValueDdgRank::new(v, pred, DdgEdgeRank::Tier1Static, rk));
    }
    m.cryptosafe_funcs.push(f1);
    m.intrinsics.push(IntrinsicTag {
        func: f0,
        id: IntrinsicId::BitPopcount,
    });
    m.cpu_tiers.push(CpuTierSpec::baseline(TargetArch::X86_64));
    m.tier_variants.push(TierVariantEntry {
        base_func: f0,
        tier_idx: 0,
        variant_func: f1,
    });
    m.stream_plans.push(StreamPlan {
        stages: Vec::new(),
        outputs: Vec::new(),
    });
    Ok((m, dead_ids))
}

fn build_six_table_fixture(n: usize) -> Res<SixTuple> {
    let mut int = Interner::new();
    let (before, mut matched) = build_six_table_module(&mut int, n, n)?;
    let (after, _) = build_six_table_module(&mut int, n, 0)?;
    matched.sort_unstable();
    let (h0, h1) = (
        alpha_hash_module(&before, &int)?,
        alpha_hash_module(&after, &int)?,
    );
    let step = RewriteStep {
        before: h0,
        after: h1,
        matched,
        justification: SJ::Law {
            law: Law::DeadPruning,
            side: None,
        },
    };
    let cert = VerifyCert {
        initial: h0,
        final_addr: h1,
        steps: vec![step],
    };
    Ok((before, after, cert, int, CombinedReplayContext::strict()))
}

fn mk_member(name: String, param_count: u32) -> TerminationMemberSpec {
    TerminationMemberSpec {
        name,
        param_count,
        own_frame_bytes: 32,
        has_heap_alloc: false,
        has_combinator_alloc: false,
        has_negative_mu_call: false,
        has_indirect_call: false,
        external_callees: Vec::new(),
    }
}

fn mk_num_slot(
    p: u32,
    rel: TermSizeRel,
    witness: NumericEdgeWitness,
) -> (TermSizeEdge, SlotNumericWitness) {
    let e = TermSizeEdge {
        src_param: p,
        dst_param: p,
        rel,
        origin: TermEdgeOrigin::NumericDiff,
    };
    let w = SlotNumericWitness {
        src_param: p,
        dst_param: p,
        witness,
    };
    (e, w)
}

fn build_bkn07_cycle_cert(n: usize) -> (TerminationCert, Vec<u8>) {
    let (z, one) = (Int::zero(), Int::one());
    let dec = build_guarded_linear_decrease_witness(&z, &one, &one);
    let weak = build_weak_non_increase_witness(&z, &one, &z);
    let members = (0..n).map(|i| mk_member(format!("m{i}"), 2)).collect();
    let mut call_edges = Vec::with_capacity(n);
    for i in 0..n {
        let ev = i % 2 == 0;
        let (r0, w0) = if ev {
            (TermSizeRel::Strict, dec.clone())
        } else {
            (TermSizeRel::Weak, weak.clone())
        };
        let (r1, w1) = if ev {
            (TermSizeRel::Weak, weak.clone())
        } else {
            (TermSizeRel::Strict, dec.clone())
        };
        let ((e0, s0), (e1, s1)) = (mk_num_slot(0, r0, w0), mk_num_slot(1, r1, w1));
        call_edges.push(TermCallEdge {
            caller: i as u32,
            callee: ((i + 1) % n) as u32,
            edges: vec![e0, e1],
            is_tail_call: true,
            numeric_witnesses: vec![s0, s1],
        });
    }
    let levels = vec![
        LexLevelSpec::ParamTuple {
            slots: vec![Some(0); n],
        },
        LexLevelSpec::ParamTuple {
            slots: vec![Some(1); n],
        },
    ];
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 7,
        members,
        call_edges,
        proof: TerminationProofWitness::LexicographicRank { levels },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    let bytes = encode_termination_cert(&cert);
    (cert, bytes)
}

fn build_deep_neq_zir_fixture(m: usize) -> Res<(TerminationCert, ZirModule, Interner)> {
    let (mut int, sp, fb) = (
        Interner::new(),
        Span::synthetic(),
        EdgeFact::typed(ZirType::Bool),
    );
    let mut nn = i_f();
    nn.domain = Some(DomainSummary::from_interval(IntInterval::closed(
        Int::zero(),
        Int::from(999_999),
    )));
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(int.intern("cd"), &[ParamSpec::new(nn)], true, sp)?;
    b.set_entry(fid);
    let (x, mut reg, outs) = (ps[0], root, [i_f()]);
    for s in 0..m {
        let cv = ConstVal::Int(Int::from((m - 1 - s) as i64));
        let (_, ct) = b.emit_const(reg, cv, i_f(), sp)?;
        let (_, ne) = b.emit_prim(reg, PrimOp::Ne, &[x, ct], fb.clone(), sp)?;
        let (beq, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (bne, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, z0) = b.emit_const(beq, ConstVal::Int(Int::zero()), i_f(), sp)?;
        b.set_region_results(beq, &[z0])?;
        let (_, go) = b.emit_gamma(reg, ne, &[], &[beq, bne], &outs, sp)?;
        b.set_region_results(reg, &[go[0]])?;
        reg = bne;
    }
    let (_, c1) = b.emit_const(reg, ConstVal::Int(Int::one()), i_f(), sp)?;
    let (_, xm1) = b.emit_prim(reg, PrimOp::Sub, &[x, c1], i_f(), sp)?;
    let (_, rec) = b.emit_apply(reg, ApplyTarget::Direct(fid), &[xm1], &outs, sp)?;
    b.set_region_results(reg, &[rec[0]])?;
    let w = build_guarded_linear_decrease_witness(&Int::zero(), &Int::one(), &Int::one());
    let (e0, s0) = mk_num_slot(0, TermSizeRel::Strict, w);
    let cert = TerminationCert::new(TerminationSccCert {
        scc_id: 11,
        members: vec![mk_member("cd".to_owned(), 1)],
        call_edges: vec![TermCallEdge {
            caller: 0,
            callee: 0,
            edges: vec![e0],
            is_tail_call: true,
            numeric_witnesses: vec![s0],
        }],
        proof: TerminationProofWitness::NumericDescent {
            member_param: 0,
            lower_bound: Int::zero(),
        },
        claim_preallocated: true,
        claimed_static_bytes: Some(32),
    });
    Ok((cert, b.finish(), int))
}

#[path = "audit_verify_replay_speed_pmu_parts/part_a.rs"]
mod part_a;
#[path = "audit_verify_replay_speed_pmu_parts/part_b.rs"]
mod part_b;
#[path = "audit_verify_replay_speed_pmu_parts/part_c.rs"]
mod part_c;
