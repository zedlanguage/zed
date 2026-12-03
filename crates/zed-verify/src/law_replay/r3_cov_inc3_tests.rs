//! Targeted unit tests sealing `>= 95%` R/F/L coverage on `domain_fact`,
//! `incremental_hash`, and `incremental` initialization/fallback paths.

use std::collections::BTreeMap;
use std::error::Error;

use zed_hash::Digest;
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstId, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, FuncId, KeyPath,
    KeyStep, LineageTransform, ModuleBuilder, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec,
    PortOp, PrimOp, RegionId, RemapMoveKind, ValueId, ValueKeyPath,
    ZIR_INJECTIVITY_CATALOG_VERSION, ZirCatalogEntry, ZirEdgeInvertibility, ZirInjectivityCert,
    ZirRemapOp, ZirType, ZirWitnessDetail, alpha_hash_cert, alpha_hash_module,
};

use crate::cert::{DomainFactKind, LinearWitness, RewriteStep, StepJustification};
use crate::domain_fact::{sound_int_bounds, verify_domain_fact_step};
use crate::linear::{
    Combine, FarkasCert, FarkasStep, LinearIneq, LinearProblem, LinearTerm, VarDomain,
};

use super::incremental::IncrementalReplayState;
use super::incremental_edits::{in_region_producer, remove_unreached};
use super::incremental_hash::hash_node_and_outputs;
use super::index::ReplayIndex;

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

#[test]
fn cov_domain_fact_refutes_premises_and_sound_bounds_congruence_edges() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("df_cov");
    let mut b = ModuleBuilder::new();
    let mut no_iv = f_int();
    no_iv.domain = Some(DomainSummary {
        interval: None,
        congruence: None,
        finite_set: None,
        is_bottom: false,
    });
    let mut cg_ok = f_int();
    cg_ok.domain = Some(DomainSummary {
        interval: None,
        congruence: Some(zed_zir::Congruence {
            rem: Int::one(),
            modulus: Int::from(4),
        }),
        finite_set: None,
        is_bottom: false,
    });
    let mut cg_bad = f_int();
    cg_bad.domain = Some(DomainSummary {
        interval: None,
        congruence: Some(zed_zir::Congruence {
            rem: Int::from(5),
            modulus: Int::from(4),
        }),
        finite_set: None,
        is_bottom: false,
    });
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(no_iv),
            ParamSpec::new(cg_ok),
            ParamSpec::new(cg_bad),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (_, ct) = b.emit_const(rid, ConstVal::Bool(true), f_bool(), sp())?;
    let (_, rng_p) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[ps[0], c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_b) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[ct, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, rng_ie) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: true },
        &[c5, c4],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, len_p) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_p], f_int(), sp())?;
    let (_, len_b) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_b], f_int(), sp())?;
    let (_, len_ie) = b.emit_prim(rid, PrimOp::RangeLen, &[rng_ie], f_int(), sp())?;
    let (div_n, dv) = b.emit_prim(rid, PrimOp::Div, &[ps[0], c5], f_int(), sp())?;
    let (add_c, _) = b.emit_prim(rid, PrimOp::Add, &[c4, c5], f_int(), sp())?;
    let (mod_c, _) = b.emit_prim(rid, PrimOp::Mod, &[c5, c4], f_int(), sp())?;
    let (mod_b, _) = b.emit_prim(rid, PrimOp::Mod, &[ct, c4], f_int(), sp())?;
    let (mod_nd, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], c4], f_int(), sp())?;
    let (mod_nc, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[1], c4], f_int(), sp())?;
    let (mod_okp, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[2], c4], f_int(), sp())?;
    let (mod_badp, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[3], c4], f_int(), sp())?;
    let (mod_oob, _) = b.emit_prim(rid, PrimOp::Mod, &[ps[0], c4], f_int(), sp())?;
    b.set_region_results(rid, &[dv])?;
    let mut m = b.finish();
    assert!(sound_int_bounds(&m, len_p).is_none());
    assert!(sound_int_bounds(&m, len_b).is_none());
    assert_eq!(
        sound_int_bounds(&m, len_ie),
        Some((Some(Int::zero()), Some(Int::zero())))
    );
    assert!(sound_int_bounds(&m, ps[1]).is_none());
    let h = alpha_hash_module(&m, &interner)?;
    let entails_cert = || FarkasCert {
        steps: vec![
            FarkasStep::Premise(0),
            FarkasStep::NegatedGoal,
            FarkasStep::Combine(Combine {
                w1: Int::one(),
                r1: 0,
                w2: Int::one(),
                r2: 1,
                divisor: None,
            }),
        ],
    };
    let div_ok_lw = LinearWitness {
        problem: crate::domain_fact_problems::bounds_check_problem(
            &Int::from(5),
            &Int::from(5),
            &Int::from(6),
        ),
        cert: entails_cert(),
    };
    let step_chg = RewriteStep {
        before: h,
        after: Digest::ZERO,
        matched: vec![div_n.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::DivByZeroCheck,
            witness: div_ok_lw.clone(),
        },
    };
    assert!(
        verify_domain_fact_step(&m, &step_chg, DomainFactKind::DivByZeroCheck, &div_ok_lw, 0)
            .is_err()
    );
    assert!(super::nonzero_int_problem(&Int::zero()).is_none());
    assert!(super::nonzero_int_problem(&Int::from(-5)).is_some());
    let nz_lw = LinearWitness {
        problem: super::nonzero_int_problem(&Int::from(5)).ok_or("nz")?,
        cert: entails_cert(),
    };
    let step_ok = RewriteStep {
        before: h,
        after: h,
        matched: vec![div_n.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::DivByZeroCheck,
            witness: nz_lw.clone(),
        },
    };
    assert!(
        verify_domain_fact_step(&m, &step_ok, DomainFactKind::DivByZeroCheck, &nz_lw, 0).is_ok()
    );
    let ov_lw = LinearWitness {
        problem: crate::domain_fact_problems::overflow_check_problem(
            &Int::from(9),
            &Int::from(9),
            true,
        ),
        cert: entails_cert(),
    };
    let step_ov = RewriteStep {
        before: h,
        after: h,
        matched: vec![add_c.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::OverflowCheck,
            witness: ov_lw.clone(),
        },
    };
    assert!(
        verify_domain_fact_step(&m, &step_ov, DomainFactKind::OverflowCheck, &ov_lw, 0).is_ok()
    );
    let cg_lw = LinearWitness {
        problem: crate::domain_fact_problems::congruence_mod_problem(&Int::one(), &Int::from(4)),
        cert: entails_cert(),
    };
    let step_cg = RewriteStep {
        before: h,
        after: h,
        matched: vec![mod_c.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::CongruenceElision,
            witness: cg_lw.clone(),
        },
    };
    assert!(
        verify_domain_fact_step(&m, &step_cg, DomainFactKind::CongruenceElision, &cg_lw, 0).is_ok()
    );
    if let Some(n) = m.nodes.get(mod_oob).copied() {
        m.value_pool[n.inputs.start as usize] = ValueId(999);
    }

    let refutes_lw = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    }],
                    bound: Int::zero(),
                },
                LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::from(-1),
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
                    w1: Int::one(),
                    r1: 0,
                    w2: Int::one(),
                    r2: 1,
                    divisor: None,
                }),
            ],
        },
    };
    let step_ref = RewriteStep {
        before: h,
        after: h,
        matched: vec![div_n.0],
        justification: StepJustification::DomainFact {
            kind: DomainFactKind::DivByZeroCheck,
            witness: refutes_lw.clone(),
        },
    };
    assert!(
        verify_domain_fact_step(
            &m,
            &step_ref,
            DomainFactKind::DivByZeroCheck,
            &refutes_lw,
            0
        )
        .is_err()
    );

    let entails_lw = LinearWitness {
        problem: LinearProblem {
            domains: vec![VarDomain::Int],
            premises: vec![LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::from(5),
            }],
            goal: Some(LinearIneq {
                terms: vec![LinearTerm {
                    var: 0,
                    coeff: Int::one(),
                }],
                bound: Int::from(5),
            }),
        },
        cert: FarkasCert {
            steps: vec![
                FarkasStep::Premise(0),
                FarkasStep::NegatedGoal,
                FarkasStep::Combine(Combine {
                    w1: Int::one(),
                    r1: 0,
                    w2: Int::one(),
                    r2: 1,
                    divisor: None,
                }),
            ],
        },
    };
    for nid in [mod_b, mod_nd, mod_nc, mod_okp, mod_badp, mod_oob] {
        let step_c = RewriteStep {
            before: h,
            after: h,
            matched: vec![nid.0],
            justification: StepJustification::DomainFact {
                kind: DomainFactKind::CongruenceElision,
                witness: entails_lw.clone(),
            },
        };
        assert!(
            verify_domain_fact_step(
                &m,
                &step_c,
                DomainFactKind::CongruenceElision,
                &entails_lw,
                0
            )
            .is_err()
        );
    }
    Ok(())
}

#[test]
fn cov_incremental_hash_const_oob_backlinked_and_init_errors() -> Res {
    let mut interner = Interner::new();
    let f0 = interner.intern("ih_f0");
    let f1 = interner.intern("ih_f1");
    let port_sym = interner.intern("p");
    let fld = interner.intern("k");
    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f0,
        &[
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (cn, cv) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (rn, rv) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], cv], f_int(), sp())?;
    let (_, pc_out) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Sync,
        &[ps[1], cv],
        &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
        sp(),
    )?;
    b.set_region_results(rid, &[pc_out[0], pc_out[1], rv])?;
    let (_, r1, p1) = b.begin_function(f1, &[ParamSpec::new(f_int())], true, sp())?;
    let (_, bad_call) = b.emit_apply(
        r1,
        ApplyTarget::Direct(FuncId(99)),
        &[p1[0]],
        &[f_int()],
        sp(),
    )?;
    b.set_region_results(r1, &[bad_call[0]])?;
    let mut m = b.finish();
    let mut back_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Backlinked,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    back_cert.digest = alpha_hash_cert(&back_cert, &interner);
    m.remaps.push(NodeRemapInfo {
        node: rn,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(back_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    let idx = ReplayIndex::build(&m);
    let vd = vec![Some(Digest::ZERO); m.values.len()];
    let rd = vec![Some(Digest::ZERO); m.regions.len()];
    assert!(hash_node_and_outputs(&m, &idx, rn, &vd, &rd, &interner).is_some());
    if let Some(n) = m.nodes.get_mut(cn) {
        n.kind = NodeKind::Const(ConstId(999));
    }
    assert!(hash_node_and_outputs(&m, &idx, cn, &vd, &rd, &interner).is_none());
    let _ = IncrementalReplayState::from_owned(m.clone(), Digest::ZERO, &interner, true);

    let mut un = BTreeMap::new();
    remove_unreached(&mut un, Digest::ZERO);
    assert!(in_region_producer(&m, rid, ValueId(999)).is_none());

    let mut b2 = ModuleBuilder::new();
    let (id2, r2, p2) = b2.begin_function(
        f0,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym)))],
        true,
        sp(),
    )?;
    b2.set_entry(id2);
    let (_, c1) = b2.emit_const(r2, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, po) = b2.emit_port_call(
        r2,
        port_sym,
        PortOp::Sync,
        &[p2[0], c1],
        &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
        sp(),
    )?;
    b2.set_region_results(r2, &[po[0], po[1]])?;
    let mut m2 = b2.finish();
    let h2 = alpha_hash_module(&m2, &interner)?;
    let _ = IncrementalReplayState::new(&m2, h2, &interner);
    let _ = IncrementalReplayState::new(&m2, Digest::ZERO, &interner);
    m2.keypaths.push(ValueKeyPath {
        value: p2[0],
        source: None,
        transform: LineageTransform::Root,
        keypath: KeyPath::from_steps(vec![KeyStep::Field(fld)]),
        origin: OriginDescriptor::new(None, sp()),
    });
    let _ = IncrementalReplayState::new(&m2, h2, &interner);

    let mut b3 = ModuleBuilder::new();
    let (id3, r3, p3) = b3.begin_function(
        f0,
        &[ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym)))],
        true,
        sp(),
    )?;
    b3.set_entry(id3);
    let (_, c1) = b3.emit_const(r3, ConstVal::Int(Int::one()), f_int(), sp())?;
    let mut st_v = p3[0];
    for _ in 0..18 {
        let (_, po) = b3.emit_port_call(
            r3,
            port_sym,
            PortOp::Sync,
            &[st_v, c1],
            &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
            sp(),
        )?;
        st_v = po[0];
    }
    b3.set_region_results(r3, &[st_v])?;
    let mut m3 = b3.finish();
    let h3 = alpha_hash_module(&m3, &interner)?;
    let _ = IncrementalReplayState::new(&m3, h3, &interner);
    if let Some(fd) = m3.funcs.get_mut(id3) {
        fd.body = RegionId(99);
    }
    let _ = IncrementalReplayState::new(&m3, h3, &interner);
    Ok(())
}
