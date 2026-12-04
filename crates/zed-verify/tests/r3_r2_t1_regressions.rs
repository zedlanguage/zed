//! Comprehensive TCB verifier regression suite for Ring-R3 Round-2 Track 1
//! (`R3R2-01`..`07`):
//! - `R3R2-01`: `is_collection_type` recursion into `ZirType::Union` (Law 7/14 replay),
//! - `R3R2-02`: Law 10 strict replay refusal on non-zero `SCAN_STRATEGY_MASK` + non-identity `val_fn`,
//! - `R3R2-03`: Law 25 strict replay refusal on `Set` and `Unknown` sources,
//! - `R3R2-04`: Exact Euclidean `Div` bounds over negative dividends (exhaustive small domain + `i64::MIN` + `-(2^64-1)`),
//! - `R3R2-05`: Forged `EdgeFact` negatives (`RangeMake(5,5)`, `SeqMake()`, `MapMake()`, `SetMake()`, `is_bottom`, `lo > hi`, non-`Int`) & non-empty positives,
//! - `R3R2-06`: Full TCB entrypoint parity on `AliasClass::Unique` (`Function` entry params, `Return`, borrowed reads, cross-scope capture, Tier-2 fallback).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, CombinedReplayContext, CombinedReplayError, DomainFactKind, FarkasCert,
    FarkasStep, FuseCheckContext, FuseCheckError, Grade, LawReplayContext, LawReplayError,
    LinearIneq, LinearProblem, LinearTerm, LinearWitness, RewriteStep, StepJustification,
    VarDomain, VerifyCert, proved_nonzero_int_value, proved_positive_int_value, replay_law_cert,
    replay_law_step, replay_law_trace, sound_int_bounds, verify_combined_cert,
    verify_combined_trace, verify_fusion_cert, verify_fusion_trace,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, LineageTransform,
    ModuleBuilder, NodeRemapInfo, ParamSpec, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueId,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirModule, ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

type Res = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}
fn f_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn f_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_arr_f64() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn iv_fact(lo: Option<Int>, hi: Option<Int>) -> EdgeFact {
    let mut f = f_int();
    f.domain = Some(DomainSummary {
        interval: Some(IntInterval { lo, hi }),
        ..DomainSummary::default()
    });
    f
}

fn affine_cert(interner: &Interner, slope: i64, offset: i64) -> ZirInjectivityCert {
    let mut c = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::StrictMonotone,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::MonotoneIntAffine {
            slope: Int::from(slope),
            offset: Int::from(offset),
        },
        sub_witnesses: Vec::new(),
    };
    c.digest = alpha_hash_cert(&c, interner);
    c
}

fn emit_bin_lam(
    b: &mut ModuleBuilder,
    rid: RegionId,
    op: PrimOp,
    ty: ZirType,
) -> Result<ValueId, Box<dyn Error>> {
    let f = EdgeFact::typed(ty.clone());
    let (lr, lp) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f.clone()), ParamSpec::new(f.clone())],
    )?;
    let (_, rv) = b.emit_prim(lr, op, &[lp[0], lp[1]], f, sp())?;
    b.set_region_results(lr, &[rv])?;
    Ok(b.emit_lambda(
        rid,
        lr,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ty.clone(), ty.clone()],
            results: vec![ty],
        }),
        sp(),
    )?
    .1)
}

fn overflow_witness(lo: Int, hi: Int) -> LinearWitness {
    let p_hi = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::one(),
        }],
        bound: hi,
    };
    let p_lo = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::from(-1),
        }],
        bound: lo.neg(),
    };
    let goal = LinearIneq {
        terms: vec![LinearTerm {
            var: 0,
            coeff: Int::one(),
        }],
        bound: Int::from(i64::MAX),
    };
    LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![p_hi, p_lo],
            goal: Some(goal),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::add_scaled(Int::one(), 0, Int::one(), 1),
            ],
        },
    }
}

#[test]
fn r3r2_01_union_collection_scan_replay_rejects_scalar_fold_replacement() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let err = interner.intern("stepErr");
    let out_ty = ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(err)),
    ]);

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let (_, fl) = b.emit_const(rid, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let step = emit_bin_lam(&mut b, rid, PrimOp::Add, ZirType::Int)?;
    let (_, init) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (ps_n, ps_v) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[arr, fl, step, init],
        EdgeFact::typed(out_ty),
        sp(),
    )?;
    b.set_region_results(rid, &[ps_v])?;
    let before = b.finish();

    // Forged after replacing empty Union([int] | #stepErr) scan with scalar `0`. The other
    // nodes stay, so this module is exactly what replay builds if it treats the union as a
    // scalar; a hash mismatch can then come only from the `ZirType::Union` recursion.
    let mut ba = ModuleBuilder::new();
    let (fa, ra, _) = ba.begin_function(f, &[], true, sp())?;
    ba.set_entry(fa);
    let _ = ba.emit_prim(ra, PrimOp::ArrayMake, &[], f_arr_int(), sp())?;
    let _ = ba.emit_const(ra, ConstVal::Int(Int::from(16)), f_int(), sp())?;
    let _ = emit_bin_lam(&mut ba, ra, PrimOp::Add, ZirType::Int)?;
    let (_, init_a) = ba.emit_const(ra, ConstVal::Int(Int::zero()), f_int(), sp())?;
    ba.set_region_results(ra, &[init_a])?;
    let after_forged = ba.finish();

    let hb = alpha_hash_module(&before, &interner)?;
    let ha = alpha_hash_module(&after_forged, &interner)?;
    let step_rec = RewriteStep {
        before: hb,
        after: ha,
        matched: vec![ps_n.0],
        justification: StepJustification::Law {
            law: AlgebraLawId::EmptyFold,
            side: None,
        },
    };
    let res = replay_law_step(
        &before,
        &after_forged,
        &step_rec,
        &interner,
        &LawReplayContext::strict(),
    );
    assert!(
        matches!(res, Err(LawReplayError::ReplayHashMismatch { .. })),
        "union-typed scan must NOT replay to scalar init, got {res:?}"
    );
    Ok(())
}

#[test]
fn r3r2_02_law10_strict_replay_rejects_clearing_strategy_on_non_id_val_fn() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("main");

    let mut b = ModuleBuilder::new();
    let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
    b.set_entry(fid);
    let (_, c2) = b.emit_const(rid, ConstVal::F64(CanonF64::new(2.0)), f_f64(), sp())?;
    let (_, arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c2], f_arr_f64(), sp())?;
    let (kr, kp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    b.set_region_results(kr, &[kp[0]])?;
    let (_, id_k) = b.emit_lambda(
        rid,
        kr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    let (vr, vp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_f64())])?;
    let (_, sq) = b.emit_prim(vr, PrimOp::Mul, &[vp[0], vp[0]], f_f64(), sp())?;
    b.set_region_results(vr, &[sq])?;
    let (_, sq_lam) = b.emit_lambda(
        rid,
        vr,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::F64],
            results: vec![ZirType::F64],
        }),
        sp(),
    )?;
    let (rn, reidx) = b.emit_prim(
        rid,
        PrimOp::Reindex,
        &[arr, id_k, sq_lam],
        f_arr_f64(),
        sp(),
    )?;
    let (_, fl) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(16 | (2 << 2) | (11 << 5))),
        f_int(),
        sp(),
    )?;
    let add_lam = emit_bin_lam(&mut b, rid, PrimOp::Add, ZirType::F64)?;
    let (_, init) = b.emit_const(rid, ConstVal::F64(CanonF64::new(-0.0)), f_f64(), sp())?;
    let (ps_n, out) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[reidx, fl, add_lam, init],
        f_arr_f64(),
        sp(),
    )?;
    b.set_region_results(rid, &[out])?;
    let mut before = b.finish();
    before.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(affine_cert(&interner, 1, 0)),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let hb = alpha_hash_module(&before, &interner)?;
    let mut matched = vec![rn.0, ps_n.0];
    matched.sort_unstable();
    let step = RewriteStep {
        before: hb,
        after: hb,
        matched,
        justification: StepJustification::Law {
            law: AlgebraLawId::MapReduceFusion,
            side: None,
        },
    };
    let res = replay_law_step(
        &before,
        &before,
        &step,
        &interner,
        &LawReplayContext::strict(),
    );
    assert!(
        matches!(res, Err(LawReplayError::SideConditionFailed { .. })),
        "Law 10 replay must refuse non-zero strategy bits on non-identity val_fn, got {res:?}"
    );
    Ok(())
}

#[test]
fn r3r2_03_law25_strict_replay_rejects_set_and_unknown_inputs() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("main");
    let nf = interner.intern("notFound");
    for src_fact in [f_set_int(), EdgeFact::typed(ZirType::Unknown)] {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[ParamSpec::new(src_fact), ParamSpec::new(f_int())],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (gr, gp) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
        b.set_region_results(gr, &[gp[0]])?;
        let (_, gfn) = b.emit_lambda(
            rid,
            gr,
            1,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (gn, gv) = b.emit_prim(rid, PrimOp::Group, &[ps[0], gfn], f_map_int(), sp())?;
        let (get_n, get_v) = b.emit_prim(rid, PrimOp::MapGet, &[gv, ps[1]], f_map_int(), sp())?;
        b.set_region_results(rid, &[get_v])?;
        let mut m = b.finish();
        m.remaps.push(NodeRemapInfo {
            node: gn,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Widen,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
        let hm = alpha_hash_module(&m, &interner)?;
        let mut matched = vec![gn.0, get_n.0];
        matched.sort_unstable();
        let step = RewriteStep {
            before: hm,
            after: hm,
            matched,
            justification: StepJustification::Law {
                law: AlgebraLawId::LookupThroughGroup,
                side: None,
            },
        };
        let ctx = LawReplayContext::strict().with_not_found_atom(nf);
        let res = replay_law_step(&m, &m, &step, &interner, &ctx);
        assert!(
            matches!(res, Err(LawReplayError::SideConditionFailed { .. })),
            "Law 25 must reject Set/Unknown source, got {res:?}"
        );
    }
    Ok(())
}

#[test]
fn r3r2_04_euclidean_div_negative_dividend_exhaustive_and_i64_min() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("div_check");

    let run_overflow = |a_lo: Int,
                        a_hi: Int,
                        b_lo: Int,
                        b_hi: Int,
                        claim_lo: Int,
                        claim_hi: Int|
     -> Result<Grade, CombinedReplayError> {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b
            .begin_function(
                f,
                &[
                    ParamSpec::new(iv_fact(Some(a_lo), Some(a_hi))),
                    ParamSpec::new(iv_fact(Some(b_lo), Some(b_hi))),
                ],
                true,
                sp(),
            )
            .map_err(CombinedReplayError::InvalidBeforeZir)?;
        b.set_entry(fid);
        let (dn, dv) = b
            .emit_prim(rid, PrimOp::Div, &[ps[0], ps[1]], f_int(), sp())
            .map_err(CombinedReplayError::InvalidBeforeZir)?;
        b.set_region_results(rid, &[dv])
            .map_err(CombinedReplayError::InvalidBeforeZir)?;
        let m = b.finish();
        let hm = alpha_hash_module(&m, &interner).unwrap_or(Digest::ZERO);
        let cert = VerifyCert {
            initial: hm,
            final_addr: hm,
            steps: vec![RewriteStep {
                before: hm,
                after: hm,
                matched: vec![dn.0],
                justification: StepJustification::DomainFact {
                    kind: DomainFactKind::OverflowCheck,
                    witness: overflow_witness(claim_lo, claim_hi),
                },
            }],
        };
        verify_combined_cert(&m, &m, &cert, &interner, &CombinedReplayContext::strict())
            .map(|r| r.grade)
    };

    // 1. Exhaustive small-domain check: `a in [a_lo, a_hi]`, `b in [b_lo, b_hi]` (0 not in b).
    for a_lo in -6i64..=4 {
        for a_hi in a_lo..=6 {
            for (b_lo, b_hi) in [(-5i64, -2i64), (-2, -2), (2, 2), (2, 5)] {
                let d = b_lo.abs().min(b_hi.abs());
                let q_max = a_hi.max(d - 1 - a_lo).div_euclid(d);
                // Every concrete Euclidean quotient MUST lie within [-q_max, q_max].
                for a in a_lo..=a_hi {
                    for b in b_lo..=b_hi {
                        let q = Int::from(a).div_euclid(&Int::from(b))?;
                        assert!(
                            q >= Int::from(-q_max) && q <= Int::from(q_max),
                            "div_euclid({a}, {b}) = {q} escaped [-{q_max}, {q_max}]"
                        );
                    }
                }
                // Verifier accepts exact derived [-q_max, q_max] and rejects tighter [-q_max+1, q_max-1]!
                assert_eq!(
                    run_overflow(
                        Int::from(a_lo),
                        Int::from(a_hi),
                        Int::from(b_lo),
                        Int::from(b_hi),
                        Int::from(-q_max),
                        Int::from(q_max),
                    )?,
                    Grade::Proved
                );
                if q_max > 0 {
                    assert!(
                        matches!(
                            run_overflow(
                                Int::from(a_lo),
                                Int::from(a_hi),
                                Int::from(b_lo),
                                Int::from(b_hi),
                                Int::from(-(q_max - 1)),
                                Int::from(q_max - 1),
                            ),
                            Err(CombinedReplayError::DomainFactBindingMismatch { .. })
                        ),
                        "tighter bound than {q_max} must be rejected"
                    );
                }
            }
        }
    }

    // 2. Concrete boundary cases: `-3 div -2 == 2` (old bug claimed max 1!),
    //    `-(2^64-1) div -2 == 2^63 > i64::MAX` MUST be rejected,
    //    `i64::MIN div 2 == -2^62` accepted, `i64::MIN div -1 == 2^63 > i64::MAX` rejected!
    assert!(matches!(
        run_overflow(
            Int::from(-3),
            Int::from(-3),
            Int::from(-2),
            Int::from(-2),
            Int::from(-1),
            Int::from(1)
        ),
        Err(CombinedReplayError::DomainFactBindingMismatch { .. })
    ));
    assert_eq!(
        run_overflow(
            Int::from(-3),
            Int::from(-3),
            Int::from(-2),
            Int::from(-2),
            Int::from(-2),
            Int::from(2)
        )?,
        Grade::Proved
    );
    let neg_u64_max = Int::from(u64::MAX).neg();
    let two_63 = Int::from(i64::MAX).add(&Int::one());
    // Claiming forged `[-i64::MAX, i64::MAX]` for `-(2^64-1) div -2 == 2^63` MUST fail binding!
    assert!(matches!(
        run_overflow(
            neg_u64_max.clone(),
            neg_u64_max.clone(),
            Int::from(-2),
            Int::from(-2),
            Int::from(i64::MAX).neg(),
            Int::from(i64::MAX),
        ),
        Err(CombinedReplayError::DomainFactBindingMismatch { .. })
    ));
    // Claiming exact `[-2^63, 2^63]` against `x <= i64::MAX` MUST fail Farkas proof (`2^63 > i64::MAX`)!
    assert!(matches!(
        run_overflow(
            neg_u64_max.clone(),
            neg_u64_max,
            Int::from(-2),
            Int::from(-2),
            two_63.neg(),
            two_63.clone(),
        ),
        Err(CombinedReplayError::InvalidDomainFactWitness { .. })
    ));
    let two_62 = Int::from(1i64 << 62);
    assert_eq!(
        run_overflow(
            Int::from(i64::MIN),
            Int::from(i64::MIN),
            Int::from(2),
            Int::from(2),
            two_62.neg(),
            two_62,
        )?,
        Grade::Proved
    );
    assert!(matches!(
        run_overflow(
            Int::from(i64::MIN),
            Int::from(i64::MIN),
            Int::from(-1),
            Int::from(-1),
            Int::from(i64::MAX).neg(),
            Int::from(i64::MAX),
        ),
        Err(CombinedReplayError::DomainFactBindingMismatch { .. })
    ));
    assert!(matches!(
        run_overflow(
            Int::from(i64::MIN),
            Int::from(i64::MIN),
            Int::from(-1),
            Int::from(-1),
            two_63.neg(),
            two_63,
        ),
        Err(CombinedReplayError::InvalidDomainFactWitness { .. })
    ));
    Ok(())
}

#[test]
fn r3r2_05_sound_int_bounds_forged_edge_facts_and_literal_lengths() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("bounds_check");
    let forged_pos = iv_fact(Some(Int::one()), Some(Int::from(10)));
    let mut forged_bottom = forged_pos.clone();
    if let Some(d) = forged_bottom.domain.as_mut() {
        d.is_bottom = true;
    }
    let forged_inverted = iv_fact(Some(Int::from(10)), Some(Int::from(5)));
    let mut forged_non_int = forged_pos.clone();
    forged_non_int.ty = ZirType::Unknown;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(forged_bottom),
            ParamSpec::new(forged_inverted),
            ParamSpec::new(forged_non_int),
            ParamSpec::new(forged_pos.clone()),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), forged_pos.clone(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, rng_empty) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c5, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_nonempty) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rlen_empty) = b.emit_prim(
        rid,
        PrimOp::RangeLen,
        &[rng_empty],
        forged_pos.clone(),
        sp(),
    )?;
    let (_, rlen_pos) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_nonempty], f_int(), sp())?;

    let (_, seq_empty) = b.emit_prim(rid, PrimOp::SeqMake, &[], f_arr_int(), sp())?;
    let (_, seq_pos) = b.emit_prim(rid, PrimOp::SeqMake, &[c5], f_arr_int(), sp())?;
    let (_, slen_empty) = b.emit_prim(
        rid,
        PrimOp::ArrayLen,
        &[seq_empty],
        forged_pos.clone(),
        sp(),
    )?;
    let (_, slen_pos) = b.emit_prim(rid, PrimOp::ArrayLen, &[seq_pos], f_int(), sp())?;

    let (_, map_empty) = b.emit_prim(rid, PrimOp::MapMake, &[], f_map_int(), sp())?;
    let (_, map_pos) = b.emit_prim(rid, PrimOp::MapMake, &[c0, c5], f_map_int(), sp())?;
    let (_, mlen_empty) =
        b.emit_prim(rid, PrimOp::MapLen, &[map_empty], forged_pos.clone(), sp())?;
    let (_, mlen_pos) = b.emit_prim(rid, PrimOp::MapLen, &[map_pos], f_int(), sp())?;

    let (_, set_empty) = b.emit_prim(rid, PrimOp::SetMake, &[], f_set_int(), sp())?;
    let (_, set_pos) = b.emit_prim(rid, PrimOp::SetMake, &[c5], f_set_int(), sp())?;
    let (_, setlen_empty) = b.emit_prim(rid, PrimOp::SetLen, &[set_empty], forged_pos, sp())?;
    let (_, setlen_pos) = b.emit_prim(rid, PrimOp::SetLen, &[set_pos], f_int(), sp())?;

    b.set_region_results(rid, &[c0])?;
    let m = b.finish();

    // All forged / empty / bottom / inverted / non-Int values MUST return None / false!
    for bad in [
        ps[0],
        ps[1],
        ps[2],
        c0,
        rlen_empty,
        slen_empty,
        mlen_empty,
        setlen_empty,
    ] {
        assert!(
            proved_nonzero_int_value(&m, bad).is_none(),
            "forged/empty value {bad:?} must NOT prove nonzero"
        );
        assert!(
            !proved_positive_int_value(&m, bad),
            "forged/empty value {bad:?} must NOT prove positive"
        );
    }
    assert!(sound_int_bounds(&m, ps[0]).is_none());
    assert!(sound_int_bounds(&m, ps[1]).is_none());
    assert!(sound_int_bounds(&m, ps[2]).is_none());
    assert_eq!(
        sound_int_bounds(&m, rlen_empty),
        Some((Some(Int::zero()), Some(Int::zero())))
    );
    assert_eq!(
        sound_int_bounds(&m, slen_empty),
        Some((Some(Int::zero()), Some(Int::zero())))
    );
    assert_eq!(
        sound_int_bounds(&m, mlen_empty),
        Some((Some(Int::zero()), Some(Int::zero())))
    );
    assert_eq!(
        sound_int_bounds(&m, setlen_empty),
        Some((Some(Int::zero()), Some(Int::zero())))
    );

    // All valid non-empty / sound positive values MUST prove positive & nonzero!
    assert_eq!(proved_nonzero_int_value(&m, ps[3]), Some(Int::one()));
    assert!(proved_positive_int_value(&m, ps[3]));
    assert_eq!(proved_nonzero_int_value(&m, rlen_pos), Some(Int::from(5)));
    assert!(proved_positive_int_value(&m, rlen_pos));
    assert_eq!(proved_nonzero_int_value(&m, slen_pos), Some(Int::one()));
    assert!(proved_positive_int_value(&m, slen_pos));
    assert_eq!(proved_nonzero_int_value(&m, mlen_pos), Some(Int::one()));
    assert!(proved_positive_int_value(&m, mlen_pos));
    assert_eq!(proved_nonzero_int_value(&m, setlen_pos), Some(Int::one()));
    assert!(proved_positive_int_value(&m, setlen_pos));
    Ok(())
}

#[test]
fn r3r2_06_tcb_parity_unique_entry_params_return_and_borrowed_reads() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("unique_tcb");
    let mut uniq_arr = f_arr_int();
    uniq_arr.alias = AliasClass::Unique;

    // 1. Conflicting multi-use Unique (BOTH Function entry param AND local ArrayMake)
    //    MUST be rejected across ALL TCB entrypoints (even on 0-step identity certs)!
    for is_entry_param in [false, true] {
        let mut b = ModuleBuilder::new();
        let params = if is_entry_param {
            vec![ParamSpec::new(uniq_arr.clone())]
        } else {
            Vec::new()
        };
        let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let src = if is_entry_param {
            ps[0]
        } else {
            b.emit_prim(rid, PrimOp::ArrayMake, &[z], uniq_arr.clone(), sp())?
                .1
        };
        let (_, p1) = b.emit_prim(rid, PrimOp::ArrayPush, &[src, z], f_arr_int(), sp())?;
        let (_, p2) = b.emit_prim(rid, PrimOp::ArrayPush, &[src, z], f_arr_int(), sp())?;
        let (_, l1) = b.emit_prim(rid, PrimOp::ArrayLen, &[p1], f_int(), sp())?;
        let (_, l2) = b.emit_prim(rid, PrimOp::ArrayLen, &[p2], f_int(), sp())?;
        let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[l1, l2], f_int(), sp())?;
        b.set_region_results(rid, &[sum])?;
        let bad = b.finish();
        let h = alpha_hash_module(&bad, &interner)?;
        let empty_cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: Vec::new(),
        };
        let lctx = LawReplayContext::strict();
        let fctx = FuseCheckContext::strict();
        let cctx = CombinedReplayContext::strict();

        assert!(matches!(
            replay_law_cert(&bad, &bad, &empty_cert, &interner, &lctx),
            Err(LawReplayError::ForgedUniqueAlias { .. })
        ));
        assert!(matches!(
            replay_law_trace(&bad, &[], &empty_cert, &interner, &lctx),
            Err(LawReplayError::ForgedUniqueAlias { .. })
        ));
        assert!(matches!(
            verify_fusion_cert(&bad, &bad, &empty_cert, &interner, &fctx),
            Err(FuseCheckError::ForgedUniqueAlias { .. })
        ));
        assert!(matches!(
            verify_fusion_trace(&bad, &[], &empty_cert, &interner, &fctx),
            Err(FuseCheckError::ForgedUniqueAlias { .. })
        ));
        assert!(matches!(
            verify_combined_cert(&bad, &bad, &empty_cert, &interner, &cctx),
            Err(CombinedReplayError::RcOrSignature(
                FuseCheckError::ForgedUniqueAlias { .. }
            ))
        ));
        assert!(matches!(
            verify_combined_trace(&bad, &[], &empty_cert, &interner, &cctx),
            Err(CombinedReplayError::RcOrSignature(
                FuseCheckError::ForgedUniqueAlias { .. }
            ))
        ));
    }

    // 2. Valid single-use Unique with explicit `NodeKind::Return` AND valid same-scope
    //    borrowed read (`ArrayLen(v)`) + single owned consumer (`ArrayPush(v, x)`) MUST PASS!
    for is_entry_param in [false, true] {
        let mut b = ModuleBuilder::new();
        let params = if is_entry_param {
            vec![ParamSpec::new(uniq_arr.clone())]
        } else {
            Vec::new()
        };
        let (fid, rid, ps) = b.begin_function(f, &params, true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let src = if is_entry_param {
            ps[0]
        } else {
            b.emit_prim(rid, PrimOp::ArrayMake, &[z], uniq_arr.clone(), sp())?
                .1
        };
        let (_, len_v) = b.emit_prim(rid, PrimOp::ArrayLen, &[src], f_int(), sp())?;
        let (_, pushed) = b.emit_prim(
            rid,
            PrimOp::ArrayPush,
            &[src, len_v],
            uniq_arr.clone(),
            sp(),
        )?;
        b.emit_return(rid, &[pushed], sp())?;
        b.set_region_results(rid, &[pushed])?;
        let ok_mod = b.finish();
        let h = alpha_hash_module(&ok_mod, &interner)?;
        let empty_cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: Vec::new(),
        };
        assert_eq!(
            replay_law_cert(
                &ok_mod,
                &ok_mod,
                &empty_cert,
                &interner,
                &LawReplayContext::strict()
            )?,
            Grade::Proved
        );
        assert_eq!(
            verify_combined_cert(
                &ok_mod,
                &ok_mod,
                &empty_cert,
                &interner,
                &CombinedReplayContext::strict()
            )?
            .grade,
            Grade::Proved
        );
    }

    // 3. Cross-scope borrowed read (`ArrayLen(src)` captured inside a `Lambda`) + owned `ArrayPush(src)`
    //    MUST be rejected (closure could execute after in-place mutation)!
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, _) = b.begin_function(f, &[], true, sp())?;
        b.set_entry(fid);
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
        let (_, src) = b.emit_prim(rid, PrimOp::ArrayMake, &[z], uniq_arr.clone(), sp())?;
        let (lr, _) = b.create_region(RegionKind::Lambda, &[])?;
        let (_, cap_len) = b.emit_prim(lr, PrimOp::ArrayLen, &[src], f_int(), sp())?;
        b.set_region_results(lr, &[cap_len])?;
        let (_, lam) = b.emit_lambda(
            rid,
            lr,
            0,
            1,
            &[],
            EdgeFact::typed(ZirType::Function {
                params: Vec::new(),
                results: vec![ZirType::Int],
            }),
            sp(),
        )?;
        let (_, pushed) = b.emit_prim(rid, PrimOp::ArrayPush, &[src, z], f_arr_int(), sp())?;
        let (_, tup) = b.emit_prim(
            rid,
            PrimOp::TupleMake,
            &[lam, pushed],
            EdgeFact::typed(ZirType::Tuple(vec![
                ZirType::Function {
                    params: Vec::new(),
                    results: vec![ZirType::Int],
                },
                ZirType::Array(Box::new(ZirType::Int)),
            ])),
            sp(),
        )?;
        b.set_region_results(rid, &[tup])?;
        let bad_cap = b.finish();
        let h = alpha_hash_module(&bad_cap, &interner)?;
        let empty_cert = VerifyCert {
            initial: h,
            final_addr: h,
            steps: Vec::new(),
        };
        assert!(matches!(
            replay_law_cert(
                &bad_cap,
                &bad_cap,
                &empty_cert,
                &interner,
                &LawReplayContext::strict()
            ),
            Err(LawReplayError::ForgedUniqueAlias { .. })
        ));
    }

    // 4. Multi-function Tier-2 fallback to Tier-3 when Law 9 duplicates a single-use
    //    `Unique` init across two canonical `Gamma+Theta` folds in `f0` while `f1` is untouched:
    //    compaction downgrades `z` to `Shared`, matching `after_ok`!
    {
        let f1 = interner.intern("other_fn");
        let emit_gt = |b: &mut ModuleBuilder,
                       rid: RegionId,
                       arr: ValueId,
                       z_v: ValueId|
         -> Result<(zed_zir::NodeId, ValueId), Box<dyn Error>> {
            let f_bool = EdgeFact::typed(ZirType::Bool);
            let (_, lv) = b.emit_prim(rid, PrimOp::ArrayLen, &[arr], f_int(), sp())?;
            let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (_, cond) = b.emit_prim(rid, PrimOp::Lt, &[c0, lv], f_bool.clone(), sp())?;
            let (be, pe) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            )?;
            b.set_region_results(be, &[pe[1]])?;
            let (bl, pl) = b.create_region(
                RegionKind::GammaBranch,
                &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_int())],
            )?;
            let (_, ll) = b.emit_prim(bl, PrimOp::ArrayLen, &[pl[0]], f_int(), sp())?;
            let (_, l0) = b.emit_const(bl, ConstVal::Int(Int::zero()), f_int(), sp())?;
            let (tb, tp) = b.create_region(
                RegionKind::ThetaBody,
                &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
            )?;
            let (_, el) = b.emit_prim(tb, PrimOp::ArrayGet, &[pl[0], tp[0]], f_int(), sp())?;
            let (_, ac) = b.emit_prim(tb, PrimOp::Add, &[tp[1], el], f_int(), sp())?;
            let (_, o1) = b.emit_const(tb, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, i1) = b.emit_prim(tb, PrimOp::Add, &[tp[0], o1], f_int(), sp())?;
            let (_, tc) = b.emit_prim(tb, PrimOp::Lt, &[i1, ll], f_bool, sp())?;
            b.set_region_results(tb, &[tc, i1, ac])?;
            let (_, to) = b.emit_theta(bl, tb, &[l0, pl[1]], &[f_int(), f_int()], sp())?;
            b.set_region_results(bl, &[to[1]])?;
            let (gn, go) = b.emit_gamma(rid, cond, &[arr, z_v], &[be, bl], &[f_int()], sp())?;
            Ok((gn, go[0]))
        };
        let build_split = |split: bool,
                           downgraded: bool|
         -> Result<(ZirModule, Vec<u32>), Box<dyn Error>> {
            let mut b = ModuleBuilder::new();
            let (fid0, rid0, ps0) = b.begin_function(
                f,
                &[ParamSpec::new(f_arr_int()), ParamSpec::new(f_arr_int())],
                true,
                sp(),
            )?;
            b.set_entry(fid0);
            let mut z_f = f_int();
            z_f.alias = if downgraded {
                AliasClass::Shared
            } else {
                AliasClass::Unique
            };
            let (_, z) = b.emit_const(rid0, ConstVal::Int(Int::zero()), z_f, sp())?;
            let (un, uv) = b.emit_prim(
                rid0,
                PrimOp::ArrayConcat,
                &[ps0[0], ps0[1]],
                f_arr_int(),
                sp(),
            )?;
            let (matched, res_v) = if split {
                let (_, alv) = b.emit_prim(rid0, PrimOp::ArrayLen, &[uv], f_int(), sp())?;
                let (_, ac0) = b.emit_const(rid0, ConstVal::Int(Int::zero()), f_int(), sp())?;
                let _ = b.emit_prim(
                    rid0,
                    PrimOp::Lt,
                    &[ac0, alv],
                    EdgeFact::typed(ZirType::Bool),
                    sp(),
                )?;
                let (_, fa) = emit_gt(&mut b, rid0, ps0[0], z)?;
                let (_, fb) = emit_gt(&mut b, rid0, ps0[1], z)?;
                let (_, comb) = b.emit_prim(rid0, PrimOp::Add, &[fa, fb], f_int(), sp())?;
                (Vec::new(), comb)
            } else {
                let (gn, gv) = emit_gt(&mut b, rid0, uv, z)?;
                let mut m = vec![un.0, gn.0];
                m.sort_unstable();
                (m, gv)
            };
            b.set_region_results(rid0, &[res_v])?;
            let (_, rid1, ps1) = b.begin_function(f1, &[ParamSpec::new(f_int())], false, sp())?;
            b.set_region_results(rid1, &[ps1[0]])?;
            Ok((b.finish(), matched))
        };
        let (before, matched) = build_split(false, false)?;
        let (after_ok, _) = build_split(true, true)?;
        let hb = alpha_hash_module(&before, &interner)?;
        let ha = alpha_hash_module(&after_ok, &interner)?;
        let cert = VerifyCert {
            initial: hb,
            final_addr: ha,
            steps: vec![RewriteStep {
                before: hb,
                after: ha,
                matched,
                justification: StepJustification::Law {
                    law: AlgebraLawId::FoldDisjointUnion,
                    side: None,
                },
            }],
        };
        assert_eq!(
            replay_law_cert(
                &before,
                &after_ok,
                &cert,
                &interner,
                &LawReplayContext::strict()
            )?,
            Grade::Proved
        );
    }
    Ok(())
}
