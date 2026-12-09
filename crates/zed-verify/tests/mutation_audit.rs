#![forbid(unsafe_code)]
//! Adversarial zero-false-accept certificate mutation audit (`R3-03b2/mutation-audit`):
//! Part 1 — Farkas / Gomory-Chvatal linear witness + binary codec mutations, and
//! 28-law structural replay mutations (all 27 wrong `AlgebraLawId`s, matched sets,
//! BLAKE3 digests, `after` tampering, required `LinearWitness`, IEEE `f64`, impure
//! `PortCall`, port policies, `#keep` join pushdown, duplicate-key `MapMake`,
//! cross-kind empty collection, and atom-admitting dual fold).

use std::error::Error;

use zed_hash::{ContentAddress, Digest};
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::{BytePos, FileId, Span};
use zed_verify::{
    AlgebraLawId, BuilderKind, Combine, CombinedReplayContext, CombinedReplayError, DomainFactKind,
    FarkasCert, FarkasConclusion, FarkasStep, FusionCert, Grade, LawReplayContext, LinearIneq,
    LinearProblem, LinearTerm, LinearWitness, PortCommutePolicy, RewriteStep, StepJustification,
    VarDomain, VerifyCert, decode_linear_witness, encode_linear_witness, replay_law_cert,
    replay_law_step, replay_law_trace, verify_combined_cert, verify_farkas, verify_linear_witness,
};
use zed_zir::{
    ConstVal, EdgeFact, EmptyLevelPolicy, LineageTransform, ModuleBuilder, NodeRemapInfo,
    ParamSpec, PortOp, PrimOp, Purity, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::new(FileId(0), BytePos(0), BytePos(0))
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_set_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::F64)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn flip_digest_bit(d: ContentAddress, bit: usize) -> ContentAddress {
    let mut b = *d.as_bytes();
    b[(bit / 8) % 32] ^= 1u8 << (bit % 8);
    Digest::from_bytes(b)
}

fn gc_witness() -> LinearWitness {
    // 2x <= 1 and -2x <= -1: Unsat over Int via Gomory-Chvatal (/4 on doubled rows),
    // but satisfiable over Rat (x = 0.5).
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(2),
                    }],
                    bound: Int::one(),
                },
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(-2),
                    }],
                    bound: Int::from(-1),
                },
            ],
            goal: None,
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::Premise(1),
                FarkasStep::Combine(Combine {
                    r1: 0,
                    w1: Int::one(),
                    r2: 0,
                    w2: Int::one(),
                    divisor: Some(Int::from(4)),
                }),
                FarkasStep::Combine(Combine {
                    r1: 1,
                    w1: Int::one(),
                    r2: 1,
                    w2: Int::one(),
                    divisor: Some(Int::from(4)),
                }),
                FarkasStep::Combine(Combine {
                    r1: 2,
                    w1: Int::one(),
                    r2: 3,
                    w2: Int::one(),
                    divisor: None,
                }),
            ],
        },
    }
}

fn nonzero_witness(val: i64) -> LinearWitness {
    let (coeff, bound) = if val > 0 {
        (Int::from(-1), Int::from(-val))
    } else {
        (Int::one(), Int::from(val))
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: coeff.clone(),
                }],
                bound,
            }],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm { var: 0, coeff }],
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

fn build_id_reindex_pair(
    interner: &mut Interner,
) -> Result<(ZirModule, ZirModule, u32), Box<dyn Error>> {
    let f = interner.intern("id_reindex");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
    b.set_entry(fid);
    let id_k = emit_id_lam(&mut b, rid)?;
    let (rn, r_out) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_k], f_map_int(), sp())?;
    b.set_region_results(rid, &[r_out])?;
    let mut before = b.finish();
    before.remaps.push(NodeRemapInfo {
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

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_map_int())], true, sp())?;
    a.set_entry(fid);
    let _ = emit_id_lam(&mut a, rid)?;
    a.set_region_results(rid, &[ps[0]])?;
    Ok((before, a.finish(), rn.0))
}

fn build_dead_div_pair(
    interner: &mut Interner,
) -> Result<(ZirModule, ZirModule, u32, LinearWitness), Box<dyn Error>> {
    let f = interner.intern("dead_div");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    b.set_entry(fid);
    let (_, c3) = b.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    let (dn, _) = b.emit_prim(rid, PrimOp::Div, &[ps[0], c3], f_int(), sp())?;
    b.set_region_results(rid, &[ps[0]])?;
    let before = b.finish();

    let mut a = ModuleBuilder::new();
    let (fid, rid, ps) = a.begin_function(f, &[ParamSpec::new(f_int())], true, sp())?;
    a.set_entry(fid);
    let _ = a.emit_const(rid, ConstVal::Int(Int::from(3)), f_int(), sp())?;
    a.set_region_results(rid, &[ps[0]])?;
    Ok((before, a.finish(), dn.0, nonzero_witness(3)))
}

#[test]
fn farkas_and_linear_codec_mutation_audit_zero_false_accepts() -> TestRes {
    let base = gc_witness();
    assert_eq!(verify_linear_witness(&base)?, FarkasConclusion::Infeasible);
    let nz = nonzero_witness(5);
    assert_eq!(verify_linear_witness(&nz)?, FarkasConclusion::EntailsGoal);

    let mut accepted = 0usize;
    let mut check_reject = |w: &LinearWitness| {
        if verify_linear_witness(w).is_ok() || verify_farkas(&w.problem, &w.cert).is_ok() {
            accepted += 1;
        }
    };

    // 1. Zero & negative combine weights
    for (w1, w2) in [(0, 1), (1, 0), (-1, 1), (1, -2), (0, 0)] {
        let mut m = nz.clone();
        if let FarkasStep::Combine(c) = &mut m.cert.steps[2] {
            c.w1 = Int::from(w1);
            c.w2 = Int::from(w2);
        }
        check_reject(&m);
    }

    // 2. Non-positive and non-dividing GCD divisors
    for d in [0i64, -2, 3, 5, 8] {
        let mut m = base.clone();
        if let FarkasStep::Combine(c) = &mut m.cert.steps[2] {
            c.divisor = Some(Int::from(d));
        }
        check_reject(&m);
    }

    // 3. Flipped inequality sense
    {
        let mut m = nz.clone();
        m.problem.premises[0].terms[0].coeff = m.problem.premises[0].terms[0].coeff.neg();
        m.problem.premises[0].bound = m.problem.premises[0].bound.neg();
        check_reject(&m);
    }

    // 4. +/-1 RHS & coefficient perturbation
    {
        let mut m = base.clone();
        m.problem.premises[0].bound = m.problem.premises[0].bound.add(&Int::one());
        check_reject(&m);
        for delta in [-1i64, 1] {
            let mut m2 = nz.clone();
            m2.problem.premises[0].terms[0].coeff =
                m2.problem.premises[0].terms[0].coeff.add(&Int::from(delta));
            check_reject(&m2);
        }
        let mut m3 = nz.clone();
        if let Some(g) = &mut m3.problem.goal {
            g.bound = Int::from(-6);
        }
        check_reject(&m3);
    }

    // 5. Int -> Rat domain swap breaks Gomory-Chvatal floor cut
    {
        let mut m = base.clone();
        m.problem.domains[0] = VarDomain::Rat;
        check_reject(&m);
    }

    // 6. Dropped / reordered premise (asymmetric weights) & invalid premise index
    {
        let mut m = base.clone();
        m.problem.premises.pop();
        check_reject(&m);

        // Asymmetric witness: 1*(2x <= 4) + 2*(-x <= -3) => 0 <= -2 (valid).
        // Swapping premises gives 1*(-x <= -3) + 2*(2x <= 4) => 3x <= 5 (must reject!).
        let mut asym = LinearWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq {
                        terms: vec![LinearTerm {
                            var: 0,
                            coeff: Int::from(2),
                        }],
                        bound: Int::from(4),
                    },
                    LinearIneq {
                        terms: vec![LinearTerm {
                            var: 0,
                            coeff: Int::from(-1),
                        }],
                        bound: Int::from(-3),
                    },
                ],
                goal: None,
            },
            cert: FarkasCert {
                steps: vec![
                    FarkasStep::Premise(0),
                    FarkasStep::Premise(1),
                    FarkasStep::Combine(Combine {
                        r1: 0,
                        w1: Int::one(),
                        r2: 1,
                        w2: Int::from(2),
                        divisor: None,
                    }),
                ],
            },
        };
        assert_eq!(verify_linear_witness(&asym)?, FarkasConclusion::Infeasible);
        asym.problem.premises.swap(0, 1);
        check_reject(&asym);

        let mut m3 = nz.clone();
        m3.cert.steps[0] = FarkasStep::Premise(99);
        check_reject(&m3);
    }

    // 7. Binary encode_linear_witness mutations: truncation, trailing byte, header bit flips
    let encoded = encode_linear_witness(&base);
    assert_eq!(decode_linear_witness(&encoded)?, base);
    for len in 0..encoded.len() {
        if decode_linear_witness(&encoded[..len]).is_ok() {
            accepted += 1;
        }
    }
    let mut with_trailer = encoded.clone();
    with_trailer.push(0xAB);
    if decode_linear_witness(&with_trailer).is_ok() {
        accepted += 1;
    }
    for byte_idx in 0..8usize {
        for bit in 0..8u8 {
            let mut flipped = encoded.clone();
            flipped[byte_idx] ^= 1u8 << bit;
            if decode_linear_witness(&flipped).is_ok() {
                accepted += 1;
            }
        }
    }
    assert_eq!(accepted, 0, "Farkas/codec mutation audit had false accepts");
    Ok(())
}

#[test]
fn law_replay_mutation_audit_zero_false_accepts() -> TestRes {
    let mut interner = Interner::new();
    let (before, after, rn) = build_id_reindex_pair(&mut interner)?;
    let b_hash = alpha_hash_module(&before, &interner)?;
    let a_hash = alpha_hash_module(&after, &interner)?;
    let ctx = LawReplayContext::strict();
    let good_step = RewriteStep {
        before: b_hash,
        after: a_hash,
        matched: vec![rn],
        justification: StepJustification::Law {
            law: AlgebraLawId::IdentityReindex,
            side: None,
        },
    };
    let good_cert = VerifyCert {
        initial: b_hash,
        final_addr: a_hash,
        steps: vec![good_step.clone()],
    };
    assert_eq!(
        replay_law_step(&before, &after, &good_step, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_cert(&before, &after, &good_cert, &interner, &ctx)?,
        Grade::Proved
    );
    assert_eq!(
        replay_law_trace(&before, &[&after], &good_cert, &interner, &ctx)?,
        Grade::Proved
    );

    let mut accepted = 0usize;
    // 1. Mutate AlgebraLawId to EVERY other law (all 27 wrong laws must fail)
    for other in AlgebraLawId::ALL {
        if other == AlgebraLawId::IdentityReindex {
            continue;
        }
        let mut s = good_step.clone();
        s.justification = StepJustification::Law {
            law: other,
            side: None,
        };
        if replay_law_step(&before, &after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 2. Drop, duplicate, reorder, out-of-bounds matched nodes
    for bad_matched in [vec![], vec![rn, rn], vec![rn, 0], vec![999]] {
        let mut s = good_step.clone();
        s.matched = bad_matched;
        if replay_law_step(&before, &after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 3. 1-bit BLAKE3 flips in initial, final_addr, step.before, step.after
    for bit in [0usize, 7, 128, 255] {
        let mut c1 = good_cert.clone();
        c1.initial = flip_digest_bit(c1.initial, bit);
        let mut c2 = good_cert.clone();
        c2.final_addr = flip_digest_bit(c2.final_addr, bit);
        let mut c3 = good_cert.clone();
        c3.steps[0].before = flip_digest_bit(c3.steps[0].before, bit);
        let mut c4 = good_cert.clone();
        c4.steps[0].after = flip_digest_bit(c4.steps[0].after, bit);
        for c in [&c1, &c2, &c3, &c4] {
            if replay_law_cert(&before, &after, c, &interner, &ctx).is_ok() {
                accepted += 1;
            }
        }
    }

    // 4. Tamper unrelated edge-fact & extra const in `after`
    {
        let mut bad_after = after.clone();
        if let Some(first_fact) = bad_after.edge_facts.first_mut() {
            first_fact.purity = Purity::Impure;
        }
        let mut s = good_step.clone();
        s.after = alpha_hash_module(&bad_after, &interner)?;
        if replay_law_step(&before, &bad_after, &s, &interner, &ctx).is_ok() {
            accepted += 1;
        }
    }

    // 5. Required LinearWitness dropped, mismatched, or corrupted (Law 11 DeadPruning Div)
    {
        let (db, da, dn, lw) = build_dead_div_pair(&mut interner)?;
        let (dh0, dh1) = (
            alpha_hash_module(&db, &interner)?,
            alpha_hash_module(&da, &interner)?,
        );
        let valid = RewriteStep {
            before: dh0,
            after: dh1,
            matched: vec![dn],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: Some(lw.clone()),
            },
        };
        assert_eq!(
            replay_law_step(&db, &da, &valid, &interner, &ctx)?,
            Grade::Proved
        );
        let mut dropped = valid.clone();
        dropped.justification = StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: None,
        };
        let mut wrong_lw = valid.clone();
        wrong_lw.justification = StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(nonzero_witness(99)),
        };
        let mut bad_lw = lw;
        if let FarkasStep::Combine(c) = &mut bad_lw.cert.steps[2] {
            c.w1 = Int::zero();
        }
        let mut corrupt_lw = valid;
        corrupt_lw.justification = StepJustification::Law {
            law: AlgebraLawId::DeadPruning,
            side: Some(bad_lw),
        };
        for s in [&dropped, &wrong_lw, &corrupt_lw] {
            if replay_law_step(&db, &da, s, &interner, &ctx).is_ok() {
                accepted += 1;
            }
        }
    }

    // 6. All domain/purity/float/port/join/map/empty/dual-fold soundness guards
    accepted += check_law_soundness_guard_mutations(&mut interner)?;
    assert_eq!(accepted, 0, "Law replay mutation audit had false accepts");
    Ok(())
}

fn check_law_soundness_guard_mutations(interner: &mut Interner) -> Result<usize, Box<dyn Error>> {
    let mut accepted = 0usize;
    let f = interner.intern("guard_neg");
    let err = interner.intern("err");
    let strict = LawReplayContext::strict();

    // 6a. Strict IEEE f64 FoldDisjointUnion refused
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, c1) = b.emit_const(rid, ConstVal::F64(CanonF64::new(1.0)), f_f64(), sp())?;
        let (_, c2) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
        let (_, s1) = b.emit_prim(rid, PrimOp::SetMake, &[c1], f_set_f64(), sp())?;
        let (_, s2) = b.emit_prim(rid, PrimOp::SetMake, &[c2], f_set_f64(), sp())?;
        let (_, u) = b.emit_prim(rid, PrimOp::SetUnion, &[s1, s2], f_set_f64(), sp())?;
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (lb, lp) = b.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_f64()), ParamSpec::new(f_f64())],
        )?;
        let (_, sum) = b.emit_prim(lb, PrimOp::Add, &[lp[0], lp[1]], f_f64(), sp())?;
        b.set_region_results(lb, &[sum])?;
        let (_, step_fn) = b.emit_lambda(rid, lb, 2, 1, &[], EdgeFact::default(), sp())?;
        let (_, z) = b.emit_const(rid, ConstVal::F64(CanonF64::new(0.0)), f_f64(), sp())?;
        let (sn, out) =
            b.emit_prim(rid, PrimOp::PrefixScan, &[u, fl, step_fn, z], f_f64(), sp())?;
        b.set_region_results(rid, &[out])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, interner)?;
        let step = RewriteStep {
            before: h,
            after: h,
            matched: vec![sn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::FoldDisjointUnion,
                side: None,
            },
        };
        if replay_law_step(&m, &m, &step, interner, &strict).is_ok() {
            accepted += 1;
        }
    }

    // 6b. Impure PortCall dead-pruning refused + unapproved & weak cross-port policy refused
    {
        let (p_lo, p_hi) = (interner.intern("pa"), interner.intern("pz"));
        let st1 = EdgeFact::typed(ZirType::State(p_hi));
        let st2 = EdgeFact::typed(ZirType::State(p_lo));
        let st1_i = EdgeFact {
            purity: Purity::Impure,
            ..st1.clone()
        };
        let st2_i = EdgeFact {
            purity: Purity::Impure,
            ..st2.clone()
        };
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(f, &[ParamSpec::new(st1), ParamSpec::new(st2)], true, sp())?;
        b.set_entry(fid);
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(9)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(1)), f_int(), sp())?;
        let (n1, o1) = b.emit_port_call(rid, p_hi, PortOp::Push, &[ps[0], v1], &[st1_i], sp())?;
        let (n2, o2) = b.emit_port_call(rid, p_lo, PortOp::Push, &[ps[1], v2], &[st2_i], sp())?;
        b.set_region_results(rid, &[o1[0], o2[0]])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, interner)?;
        let dp = RewriteStep {
            before: h,
            after: h,
            matched: vec![n1.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DeadPruning,
                side: None,
            },
        };
        if replay_law_step(&m, &m, &dp, interner, &strict).is_ok() {
            accepted += 1;
        }
        let weak = strict
            .clone()
            .with_port_policy(p_hi, PortCommutePolicy::All)
            .with_port_policy(p_lo, PortCommutePolicy::DistinctKeys);
        let comm = RewriteStep {
            before: h,
            after: h,
            matched: vec![n1.0, n2.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::PortCommutationBarrier,
                side: None,
            },
        };
        if replay_law_step(&m, &m, &comm, interner, &strict).is_ok()
            || replay_law_step(&m, &m, &comm, interner, &weak).is_ok()
        {
            accepted += 1;
        }
    }

    // 6c. Outer #keep Join3 predicate pushdown (Law 22) refused
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(f_map_int()), ParamSpec::new(f_map_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, j) = b.emit_prim(rid, PrimOp::Join3, &[ps[0], ps[1], fl], f_map_int(), sp())?;
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c0) = b.emit_const(lb, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, gt) = b.emit_prim(lb, PrimOp::Gt, &[lp[0], c0], f_bool(), sp())?;
        b.set_region_results(lb, &[gt])?;
        let (_, pred) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[j, pred], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let h = alpha_hash_module(&m, interner)?;
        let step = RewriteStep {
            before: h,
            after: h,
            matched: vec![dn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::PredicatePushdown,
                side: None,
            },
        };
        if replay_law_step(&m, &m, &step, interner, &strict).is_ok() {
            accepted += 1;
        }
    }

    // 6d. Duplicate-key MapMake (Law 20), cross-kind empty collections (Law 19),
    //     and atom-admitting OrderReversalDualFold (Law 28)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, k) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
        let (_, v1) = b.emit_const(rid, ConstVal::Int(Int::from(99)), f_int(), sp())?;
        let (_, v2) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
        let (_, mm) = b.emit_prim(rid, PrimOp::MapMake, &[k, v1, k, v2], f_map_int(), sp())?;
        let (lb, lp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        let (_, c50) = b.emit_const(lb, ConstVal::Int(Int::from(50)), f_int(), sp())?;
        let (_, gt) = b.emit_prim(lb, PrimOp::Gt, &[lp[0], c50], f_bool(), sp())?;
        b.set_region_results(lb, &[gt])?;
        let (_, pred) = b.emit_lambda(rid, lb, 1, 1, &[], EdgeFact::default(), sp())?;
        let (dn, out) = b.emit_prim(rid, PrimOp::Discard, &[mm, pred], f_map_int(), sp())?;
        b.set_region_results(rid, &[out])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: dn,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let h = alpha_hash_module(&m, interner)?;
        let s20 = RewriteStep {
            before: h,
            after: h,
            matched: vec![dn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::DiscardFamFusion,
                side: None,
            },
        };
        if replay_law_step(&m, &m, &s20, interner, &strict).is_ok() {
            accepted += 1;
        }

        for (concat_op, empty_op, ef, rf) in [
            (
                PrimOp::ArrayConcat,
                PrimOp::MapMake,
                f_map_int(),
                f_arr_int(),
            ),
            (
                PrimOp::SetUnion,
                PrimOp::ArrayMake,
                f_arr_int(),
                f_set_int(),
            ),
        ] {
            let mut b2 = ModuleBuilder::new();
            let (fid, rid, ps) = b2.begin_function(f, &[ParamSpec::new(rf.clone())], true, sp())?;
            b2.set_entry(fid);
            let (_, emp) = b2.emit_prim(rid, empty_op, &[], ef, sp())?;
            let (cn, out) = b2.emit_prim(rid, concat_op, &[emp, ps[0]], rf, sp())?;
            b2.set_region_results(rid, &[out])?;
            let m2 = b2.finish();
            let h2 = alpha_hash_module(&m2, interner)?;
            let s19 = RewriteStep {
                before: h2,
                after: h2,
                matched: vec![cn.0],
                justification: StepJustification::Law {
                    law: AlgebraLawId::EmptySingletonFam,
                    side: None,
                },
            };
            if replay_law_step(&m2, &m2, &s19, interner, &strict).is_ok() {
                accepted += 1;
            }
        }

        let f_arr_u = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Union(vec![
            ZirType::Int,
            ZirType::Atom(Some(err)),
        ]))));
        let mut b3 = ModuleBuilder::new();
        let (fid, rid, ps) =
            b3.begin_function(f, &[ParamSpec::new(f_arr_u.clone())], true, sp())?;
        b3.set_entry(fid);
        let (_, rfl) = b3.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
        let (_, rev) = b3.emit_prim(rid, PrimOp::SeqSort, &[ps[0], rfl], f_arr_u, sp())?;
        let (_, fl) = b3.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
        let (lb, lp) = b3.create_region(
            RegionKind::Lambda,
            &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
        )?;
        let (_, add) = b3.emit_prim(lb, PrimOp::Add, &[lp[0], lp[1]], f_int(), sp())?;
        b3.set_region_results(lb, &[add])?;
        let (_, step_fn) = b3.emit_lambda(rid, lb, 2, 1, &[], EdgeFact::default(), sp())?;
        let (_, z) = b3.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (sn, out) = b3.emit_prim(
            rid,
            PrimOp::PrefixScan,
            &[rev, fl, step_fn, z],
            f_int(),
            sp(),
        )?;
        b3.set_region_results(rid, &[out])?;
        let m3 = b3.finish();
        let h3 = alpha_hash_module(&m3, interner)?;
        let s28 = RewriteStep {
            before: h3,
            after: h3,
            matched: vec![sn.0],
            justification: StepJustification::Law {
                law: AlgebraLawId::OrderReversalDualFold,
                side: None,
            },
        };
        if replay_law_step(&m3, &m3, &s28, interner, &strict).is_ok() {
            accepted += 1;
        }
    }

    Ok(accepted)
}

#[test]
fn combined_export_swap_after_law_and_domain_fact_and_bad_law_materialize_rejected()
-> Result<(), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (main_s, red_s, blue_s) = (
        interner.intern("main"),
        interner.intern("red"),
        interner.intern("blue"),
    );
    let build_two = |with_reindex: bool,
                     swap_exports: bool|
     -> Result<(ZirModule, Option<u32>, u32), Box<dyn Error>> {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) =
            b.begin_function(main_s, &[ParamSpec::new(f_map_int())], true, sp())?;
        b.set_entry(fid);
        let id_k = emit_id_lam(&mut b, rid)?;
        let (rn, mv) = if with_reindex {
            let (rn, r_out) =
                b.emit_prim(rid, PrimOp::Reindex, &[ps[0], id_k], f_map_int(), sp())?;
            (Some(rn.0), r_out)
        } else {
            (None, ps[0])
        };
        let (_, len) = b.emit_prim(rid, PrimOp::MapLen, &[mv], f_int(), sp())?;
        let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7)), f_int(), sp())?;
        let (dn, dv) = b.emit_prim(rid, PrimOp::Div, &[len, c7], f_int(), sp())?;
        b.set_region_results(rid, &[dv])?;

        let (v_red, v_blue) = if swap_exports { (22, 11) } else { (11, 22) };
        let (_, rr, _) = b.begin_function(red_s, &[], true, sp())?;
        let (_, cr) = b.emit_const(rr, ConstVal::Int(Int::from(v_red)), f_int(), sp())?;
        b.set_region_results(rr, &[cr])?;
        let (_, rb, _) = b.begin_function(blue_s, &[], true, sp())?;
        let (_, cb) = b.emit_const(rb, ConstVal::Int(Int::from(v_blue)), f_int(), sp())?;
        b.set_region_results(rb, &[cb])?;

        let mut m = b.finish();
        if let Some(r_id) = rn {
            m.remaps.push(NodeRemapInfo {
                node: zed_zir::NodeId(r_id),
                op: ZirRemapOp::Reindex {
                    move_kind: RemapMoveKind::Repack,
                    has_val_fn: false,
                },
                cert: Some(id_cert(&interner)),
                lineage: LineageTransform::Preserve,
                empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
                may_collide: false,
            });
        }
        Ok((m, rn, dn.0))
    };

    let (before, rn, _) = build_two(true, false)?;
    let (after_swapped, _, _) = build_two(false, true)?;
    let (h0, h1) = (
        alpha_hash_module(&before, &interner)?,
        alpha_hash_module(&after_swapped, &interner)?,
    );
    let ctx = CombinedReplayContext::strict();

    // 1. Law step + swapped exports in `after` -> rejected at finalize_combined_replay.
    let cert_law_swap = VerifyCert {
        initial: h0,
        final_addr: h1,
        steps: vec![RewriteStep {
            before: h0,
            after: h1,
            matched: vec![rn.ok_or("missing reindex")?],
            justification: StepJustification::Law {
                law: AlgebraLawId::IdentityReindex,
                side: None,
            },
        }],
    };
    assert!(matches!(
        verify_combined_cert(&before, &after_swapped, &cert_law_swap, &interner, &ctx),
        Err(CombinedReplayError::RcOrSignature(_))
    ));

    // 2. DomainFact-only step + swapped exports in `after` -> rejected at finalize_combined_replay.
    let (df_b, _, dn) = build_two(false, false)?;
    let (df_a, _, _) = build_two(false, true)?;
    let hd = alpha_hash_module(&df_b, &interner)?;
    assert_eq!(hd, alpha_hash_module(&df_a, &interner)?);
    let nz = nonzero_witness(7);
    let cert_df_swap = VerifyCert {
        initial: hd,
        final_addr: hd,
        steps: vec![RewriteStep {
            before: hd,
            after: hd,
            matched: vec![dn],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::DivByZeroCheck,
                witness: nz,
            },
        }],
    };
    assert!(matches!(
        verify_combined_cert(&df_b, &df_a, &cert_df_swap, &interner, &ctx),
        Err(CombinedReplayError::RcOrSignature(_))
    ));

    // 3. Law step whose claimed `after` digest mismatches before a Fusion step ->
    //    hits `materialize_for_fusion` error branch in `cert_replay.rs`.
    let bad_mid = flip_digest_bit(h1, 0);
    let cert_bad_mat = VerifyCert {
        initial: h0,
        final_addr: h1,
        steps: vec![
            RewriteStep {
                before: h0,
                after: bad_mid,
                matched: vec![rn.ok_or("missing reindex")?],
                justification: StepJustification::Law {
                    law: AlgebraLawId::IdentityReindex,
                    side: None,
                },
            },
            RewriteStep {
                before: bad_mid,
                after: h1,
                matched: vec![0, 1],
                justification: StepJustification::Fusion(FusionCert {
                    builder: BuilderKind::Merger,
                    producers: vec![0],
                    consumers: vec![1],
                    fused: 0,
                }),
            },
        ],
    };
    assert!(matches!(
        verify_combined_cert(&before, &after_swapped, &cert_bad_mat, &interner, &ctx),
        Err(CombinedReplayError::Law { step: 0, .. })
    ));
    Ok(())
}
