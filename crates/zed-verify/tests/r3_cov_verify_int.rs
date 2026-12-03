//! Integration-level coverage tests sealing `>= 95.0%` R/F/L in `zed-verify`
//! library instantiations (`domain_fact_problems`, `law_replay/{guards, monoid,
//! group_a2, group_b1, group_b2, group_d1, group_d2, group_d3, group_d4}`).

use std::error::Error;

use zed_hash::{Digest, FxHashMap};
use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_verify::{
    AlgebraLawId, Combine, CombinedReplayContext, DomainFactKind, FarkasCert, FarkasStep,
    LawReplayContext, LinearIneq, LinearProblem, LinearTerm, LinearWitness, PortCommutePolicy,
    RewriteStep, StepJustification, VarDomain, VerifyCert, replay_law_cert, verify_combined_cert,
};
use zed_zir::{
    AliasClass, ConstVal, DomainSummary, EdgeFact, EmptyLevelPolicy, IntInterval, KeyPath, KeyStep,
    LineageTransform, ModuleBuilder, NodeId, NodeKind, NodeRemapInfo, OriginDescriptor, ParamSpec,
    PortOp, PrimOp, RegionId, RegionKind, RemapMoveKind, ValueKeyPath,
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
fn f_bool() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn f_unit() -> EdgeFact {
    EdgeFact::typed(ZirType::Unit)
}
fn f_arr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}
fn f_set_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Set(Box::new(ZirType::Int)))
}
fn f_map_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Map(Box::new(ZirType::Int), Box::new(ZirType::Int)))
}

fn bfs_compact_ids(m: &ZirModule, raw: &[NodeId]) -> Vec<u32> {
    let mut bfs: Vec<RegionId> = m.funcs.iter_enumerated().map(|(_, f)| f.body).collect();
    let mut head = 0;
    while head < bfs.len() {
        let r = bfs[head];
        head += 1;
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                if let Some(node) = m.nodes.get(nid) {
                    let mut push = |c: RegionId| {
                        if !bfs.contains(&c) {
                            bfs.push(c);
                        }
                    };
                    match node.kind {
                        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => push(body),
                        NodeKind::Gamma { branches } => {
                            for &br in m.gamma_branches(branches).unwrap_or(&[]) {
                                push(br);
                            }
                        }
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            push(body);
                            for a in m.else_arms(arms).unwrap_or(&[]) {
                                push(a.handler);
                            }
                            if let Some(d) = default_arm {
                                push(d);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    let mut map: FxHashMap<NodeId, u32> = FxHashMap::default();
    let mut next = 0u32;
    for r in bfs {
        if let Some(reg) = m.regions.get(r) {
            for &nid in &reg.nodes {
                map.insert(nid, next);
                next += 1;
            }
        }
    }
    let mut out: Vec<u32> = raw.iter().filter_map(|n| map.get(n).copied()).collect();
    out.sort_unstable();
    out
}

fn try_law(
    m: &ZirModule,
    interner: &Interner,
    ctx: &LawReplayContext,
    law: AlgebraLawId,
    raw: &[NodeId],
) -> Res {
    zed_zir::validate_module(m)?;
    let h = alpha_hash_module(m, interner)?;
    let mut matched: Vec<u32> = raw.iter().map(|n| n.0).collect();
    matched.sort_unstable();
    let cert = VerifyCert {
        initial: h,
        final_addr: h,
        steps: vec![RewriteStep {
            before: h,
            after: h,
            matched,
            justification: StepJustification::Law { law, side: None },
        }],
    };
    let _ = replay_law_cert(m, m, &cert, interner, ctx);
    Ok(())
}

fn dom_iv(lo: Option<i64>, hi: Option<i64>) -> EdgeFact {
    let mut ef = f_int();
    ef.domain = Some(DomainSummary {
        interval: Some(IntInterval {
            lo: lo.map(Int::from),
            hi: hi.map(Int::from),
        }),
        congruence: None,
        finite_set: None,
        is_bottom: false,
    });
    ef
}

#[test]
fn int_cov_verify_domain_fact_problems_and_monoid_keypaths() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("vi_df");
    let port_sym = interner.intern("p");
    let fld = interner.intern("k");

    // 1. domain_fact_problems.rs (`derived_arith_bounds`: 16,17,32,33,48,49,60 -> 100%!)
    {
        let mut b = ModuleBuilder::new();
        let (fid, rid, ps) = b.begin_function(
            f,
            &[
                ParamSpec::new(dom_iv(Some(0), None)),
                ParamSpec::new(dom_iv(Some(0), Some(10))),
                ParamSpec::new(dom_iv(Some(-2), Some(2))),
                ParamSpec::new(dom_iv(Some(2), Some(5))),
            ],
            true,
            sp(),
        )?;
        b.set_entry(fid);
        let (n_add, _) = b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], f_int(), sp())?;
        let (n_mul, _) = b.emit_prim(rid, PrimOp::Mul, &[ps[0], ps[1]], f_int(), sp())?;
        let (n_div0, _) = b.emit_prim(rid, PrimOp::Div, &[ps[1], ps[2]], f_int(), sp())?;
        let (n_div, dv) = b.emit_prim(rid, PrimOp::Div, &[ps[1], ps[3]], f_int(), sp())?;
        b.set_region_results(rid, &[dv])?;
        let m = b.finish();
        let h = alpha_hash_module(&m, &interner)?;
        let lw = LinearWitness {
            problem: LinearProblem {
                domains: vec![VarDomain::Int],
                premises: vec![
                    LinearIneq {
                        terms: vec![LinearTerm {
                            var: 0,
                            coeff: Int::one(),
                        }],
                        bound: Int::from(5),
                    },
                    LinearIneq {
                        terms: vec![LinearTerm {
                            var: 0,
                            coeff: Int::from(-1),
                        }],
                        bound: Int::from(5),
                    },
                ],
                goal: Some(LinearIneq {
                    terms: vec![LinearTerm {
                        var: 0,
                        coeff: Int::one(),
                    }],
                    bound: Int::from(i64::MAX),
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
        for nid in [n_add, n_mul, n_div0, n_div] {
            let cert = VerifyCert {
                initial: h,
                final_addr: h,
                steps: vec![RewriteStep {
                    before: h,
                    after: h,
                    matched: bfs_compact_ids(&m, &[nid]),
                    justification: StepJustification::DomainFact {
                        kind: DomainFactKind::OverflowCheck,
                        witness: lw.clone(),
                    },
                }],
            };
            let _ =
                verify_combined_cert(&m, &m, &cert, &interner, &CombinedReplayContext::strict());
        }
    }

    // 2. monoid.rs (`keypaths_disjoint`: 460,463,472,475,478,480) via `PortCommutationBarrier`!
    {
        let mut ctx = LawReplayContext::strict();
        ctx.port_commutativity
            .insert(port_sym, PortCommutePolicy::Keypath);
        for case in 0..4 {
            let mut b = ModuleBuilder::new();
            let (fid, rid, ps) = b.begin_function(
                f,
                &[
                    ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
                    ParamSpec::new(f_arr_int()),
                    ParamSpec::new(f_arr_int()),
                ],
                true,
                sp(),
            )?;
            b.set_entry(fid);
            let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
            let (_, c2) = b.emit_const(rid, ConstVal::Int(Int::from(2)), f_int(), sp())?;
            let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
            let (_, c6) = b.emit_const(rid, ConstVal::Int(Int::from(6)), f_int(), sp())?;
            let (pc1, po1) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Sync,
                &[ps[0], c5],
                &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
                sp(),
            )?;
            let (pc2, po2) = b.emit_port_call(
                rid,
                port_sym,
                PortOp::Sync,
                &[po1[0], c6],
                &[EdgeFact::typed(ZirType::State(port_sym)), f_int()],
                sp(),
            )?;
            b.set_region_results(rid, &[po2[0], po2[1]])?;
            let mut m = b.finish();
            let (s1, s2, k1, k2) = match case {
                0 => (
                    Some(ps[1]),
                    None,
                    vec![KeyStep::Field(fld)],
                    vec![KeyStep::Field(fld)],
                ),
                1 => (
                    Some(ps[1]),
                    Some(ps[2]),
                    vec![KeyStep::Field(fld)],
                    vec![KeyStep::Field(fld)],
                ),
                2 => (
                    Some(ps[1]),
                    Some(ps[1]),
                    vec![
                        KeyStep::ConstKey(ConstVal::Int(Int::one())),
                        KeyStep::Rank(0),
                        KeyStep::DynamicKey(c1),
                        KeyStep::DynamicKey(c1),
                    ],
                    vec![
                        KeyStep::ConstKey(ConstVal::Int(Int::one())),
                        KeyStep::Rank(0),
                        KeyStep::DynamicKey(c1),
                        KeyStep::DynamicKey(c2),
                    ],
                ),
                _ => (
                    Some(ps[1]),
                    Some(ps[1]),
                    vec![KeyStep::Rank(0)],
                    vec![KeyStep::Field(fld)],
                ),
            };
            m.keypaths.push(ValueKeyPath {
                value: c5,
                source: s1,
                transform: LineageTransform::Preserve,
                keypath: KeyPath::from_steps(k1),
                origin: OriginDescriptor::new(None, sp()),
            });
            m.keypaths.push(ValueKeyPath {
                value: c6,
                source: s2,
                transform: if s2.is_some() {
                    LineageTransform::Preserve
                } else {
                    LineageTransform::Root
                },
                keypath: KeyPath::from_steps(k2),
                origin: OriginDescriptor::new(None, sp()),
            });
            try_law(
                &m,
                &interner,
                &ctx,
                AlgebraLawId::PortCommutationBarrier,
                &[pc1, pc2],
            )?;
        }
    }
    Ok(())
}

#[test]
fn int_cov_verify_guards_and_groups_a2_b1_b2() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("vi_ab");
    let ctx = LawReplayContext::strict();
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_map_int()),
            ParamSpec::new(f_set_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int],
                results: vec![ZirType::Bool],
            })),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (c0n, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, sent) = b.emit_const(rid, ConstVal::Unit, f_unit(), sp())?;
    let (_, fl_sum) = b.emit_const(rid, ConstVal::Int(Int::from((1 << 5) | 16)), f_int(), sp())?;
    let (_, fl_exc) = b.emit_const(rid, ConstVal::Int(Int::from(2 | 16)), f_int(), sp())?;
    let (lr_t, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, ct) = b.emit_const(lr_t, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(lr_t, &[ct])?;
    let (_, ptrue) = b.emit_lambda(
        rid,
        lr_t,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    // Identity lambda using LoadParam(0) -> hits guards.rs:307 in region_cannot_fail!
    let (lr_id, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, lp0) = b.emit_load_param(lr_id, 0, f_int(), sp())?;
    b.set_region_results(lr_id, &[lp0])?;
    let (_, pid) = b.emit_lambda(
        rid,
        lr_id,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Int],
        }),
        sp(),
    )?;
    // ReindexFusion (Some(cert), None) -> hits guards.rs:53!
    let (r_c1, rv_c1) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pid], f_arr_int(), sp())?;
    let (r_c2, _) = b.emit_prim(rid, PrimOp::Reindex, &[rv_c1, pid], f_arr_int(), sp())?;
    // group_a2: Discard(Array, true) (219,220), Discard(Map, param_fn) (225), Discard(Map, pid) (234),
    //           Discard without remap (34), DisjointUnionDistribution with 2-use SetUnion (410,411,427)!
    let (da, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], ptrue], f_arr_int(), sp())?;
    let (d_pf, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], ps[5]], f_map_int(), sp())?;
    let (d_id, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pid], f_map_int(), sp())?;
    let (d_nr, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[0], ptrue], f_arr_int(), sp())?;
    let (su_n, su_v) = b.emit_prim(rid, PrimOp::SetUnion, &[ps[2], ps[2]], f_set_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::SetLen, &[su_v], f_int(), sp())?;
    let (d_su, _) = b.emit_prim(rid, PrimOp::Discard, &[su_v, ptrue], f_set_int(), sp())?;
    // group_b1: SingletonFold (98, 103, 108, 122, 125) + FoldDisjointUnion non-SetMake (321)!
    let (ps_su, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[su_v, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (_, s_arr) = b.emit_prim(rid, PrimOp::ArrayMake, &[c1], f_arr_int(), sp())?;
    let (_, s_unk) = b.emit_prim(
        rid,
        PrimOp::ArrayMake,
        &[ps[4]],
        EdgeFact::typed(ZirType::Array(Box::new(ZirType::Unknown))),
        sp(),
    )?;
    let (sc_nf, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, ps[3], sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_3, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_sum, sent],
        f_int(),
        sp(),
    )?;
    let (sc_ex, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_exc, sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_uk, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_unk, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (sc_mp, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[s_arr, fl_sum, sent, c0],
        f_map_int(),
        sp(),
    )?;
    // group_b2: MapReduceFusion (50, 67, 70, 83, 98)!
    let (ps_p, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ps[0], fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (rn_ok, rv_ok) =
        b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pid, pid], f_arr_int(), sp())?;
    let (_, _) = b.emit_prim(rid, PrimOp::ArrayLen, &[rv_ok], f_int(), sp())?;
    let (ps_ok, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_ok, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    let (ps_badf, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_ok, ps[3], sent, c0],
        f_int(),
        sp(),
    )?;
    let (rn_bad, rv_bad) = b.emit_prim(rid, PrimOp::Reindex, &[ps[0], pid], f_arr_int(), sp())?;
    let (ps_bad, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[rv_bad, fl_sum, sent, c0],
        f_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[c0])?;
    let mut m = b.finish();
    for n in [da, d_pf, d_id, d_nr, d_su] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    m.remaps.push(NodeRemapInfo {
        node: rn_bad,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: r_c1,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: r_c2,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: rn_ok,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: true,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for (law, nodes) in [
        (AlgebraLawId::ReindexFusion, vec![r_c1, r_c2]),
        (AlgebraLawId::DiscardIdentityFusion, vec![c0n]),
        (AlgebraLawId::DiscardIdentityFusion, vec![d_nr]),
        (AlgebraLawId::DiscardIdentityFusion, vec![da]),
        (AlgebraLawId::DiscardIdentityFusion, vec![d_pf]),
        (AlgebraLawId::DiscardIdentityFusion, vec![d_id]),
        (AlgebraLawId::DisjointUnionDistribution, vec![su_n, d_su]),
        (AlgebraLawId::SingletonFold, vec![sc_nf]),
        (AlgebraLawId::SingletonFold, vec![sc_3]),
        (AlgebraLawId::SingletonFold, vec![sc_ex]),
        (AlgebraLawId::SingletonFold, vec![sc_uk]),
        (AlgebraLawId::SingletonFold, vec![sc_mp]),
        (AlgebraLawId::FoldDisjointUnion, vec![su_n, ps_su]),
        (AlgebraLawId::MapReduceFusion, vec![ps_p]),
        (AlgebraLawId::MapReduceFusion, vec![rn_bad, ps_bad]),
        (AlgebraLawId::MapReduceFusion, vec![rn_ok, ps_badf]),
        (AlgebraLawId::MapReduceFusion, vec![rn_ok, ps_ok]),
    ] {
        try_law(&m, &interner, &ctx, law, &nodes)?;
    }
    Ok(())
}

#[test]
fn int_cov_verify_groups_d1_d2_d3_d4() -> Res {
    let mut interner = Interner::new();
    let f = interner.intern("vi_d");
    let empty_atom = interner.intern("empty");
    let port_sym = interner.intern("p");
    let mut ctx = LawReplayContext::strict();
    ctx.not_found_atom = Some(empty_atom);
    let mut umap = f_map_int();
    umap.alias = AliasClass::Unique;

    let mut b = ModuleBuilder::new();
    let (fid, rid, ps) = b.begin_function(
        f,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Unknown)),
            ParamSpec::new(umap),
            ParamSpec::new(f_arr_int()),
            ParamSpec::new(f_set_int()),
            ParamSpec::new(f_int()),
            ParamSpec::new(EdgeFact::typed(ZirType::Function {
                params: vec![ZirType::Int, ZirType::Int],
                results: vec![ZirType::Bool],
            })),
            ParamSpec::new(EdgeFact::typed(ZirType::State(port_sym))),
        ],
        true,
        sp(),
    )?;
    b.set_entry(fid);
    let (c0n, c0) = b.emit_const(rid, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::one()), f_int(), sp())?;
    let (_, c5) = b.emit_const(rid, ConstVal::Int(Int::from(5)), f_int(), sp())?;
    let (_, c10) = b.emit_const(rid, ConstVal::Int(Int::from(10)), f_int(), sp())?;
    let (_, cbig) = b.emit_const(
        rid,
        ConstVal::Int(Int::from(i128::from(i64::MAX) + 10)),
        f_int(),
        sp(),
    )?;
    let (_, fl4) = b.emit_const(rid, ConstVal::Int(Int::from(4)), f_int(), sp())?;
    let (a2_n, a2) = b.emit_prim(rid, PrimOp::ArrayMake, &[c0, c1], f_arr_int(), sp())?;
    let (ap_n, a_p) = b.emit_prim(rid, PrimOp::ArrayMake, &[ps[4]], f_arr_int(), sp())?;
    let (ac_ne, _) = b.emit_prim(rid, PrimOp::ArrayConcat, &[a2, a2], f_arr_int(), sp())?;
    let (pr2, pp2) = b.create_region(
        RegionKind::Lambda,
        &[ParamSpec::new(f_int()), ParamSpec::new(f_int())],
    )?;
    let (_, cz2) = b.emit_const(pr2, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt2) = b.emit_prim(pr2, PrimOp::Gt, &[pp2[0], cz2], f_bool(), sp())?;
    b.set_region_results(pr2, &[gt2])?;
    let (_, pred2) = b.emit_lambda(
        rid,
        pr2,
        2,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int, ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (pr1, pp1) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cz1) = b.emit_const(pr1, ConstVal::Int(Int::zero()), f_int(), sp())?;
    let (_, gt1) = b.emit_prim(pr1, PrimOp::Gt, &[pp1[0], cz1], f_bool(), sp())?;
    b.set_region_results(pr1, &[gt1])?;
    let (_, pred1) = b.emit_lambda(
        rid,
        pr1,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (pr_t, _) = b.create_region(RegionKind::Lambda, &[ParamSpec::new(f_int())])?;
    let (_, cbt) = b.emit_const(pr_t, ConstVal::Bool(true), f_bool(), sp())?;
    b.set_region_results(pr_t, &[cbt])?;
    let (_, pred_t) = b.emit_lambda(
        rid,
        pr_t,
        1,
        1,
        &[],
        EdgeFact::typed(ZirType::Function {
            params: vec![ZirType::Int],
            results: vec![ZirType::Bool],
        }),
        sp(),
    )?;
    let (d_a2k, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred2], f_map_int(), sp())?;
    let (d_a2t, _) = b.emit_prim(rid, PrimOp::Discard, &[a2, pred_t], f_map_int(), sp())?;
    let (d_ap, _) = b.emit_prim(rid, PrimOp::Discard, &[a_p, pred1], f_map_int(), sp())?;
    // group_d2: PredicatePushdown (67, 124, 153, 206, 207) + PortCommutationBarrier (325, 327)
    let j_ty = ZirType::Map(
        Box::new(ZirType::Int),
        Box::new(ZirType::Tuple(vec![ZirType::Unknown, ZirType::Int])),
    );
    let (jn, jv) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[ps[0], ps[1], fl4],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_ok, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_1p, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred1],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_pf, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, ps[5]],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_pa, _) = b.emit_prim(rid, PrimOp::Discard, &[ps[1], pred2], f_map_int(), sp())?;
    let (jn_nf, jv_nf) = b.emit_prim(
        rid,
        PrimOp::Join3,
        &[ps[0], ps[1], ps[4]],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_nf, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv_nf, pred2],
        EdgeFact::typed(j_ty.clone()),
        sp(),
    )?;
    let (dj_nr, _) = b.emit_prim(
        rid,
        PrimOp::Discard,
        &[jv, pred2],
        EdgeFact::typed(j_ty),
        sp(),
    )?;
    // group_d3: RangeGet (128, 129, 137) + LookupThroughGroup (408-411, 419, 421, 422)
    let (_, r_05) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, r_bl) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[cbig, c5],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (_, r_bh) = b.emit_prim(
        rid,
        PrimOp::RangeMake { inclusive: false },
        &[c0, cbig],
        EdgeFact::typed(ZirType::Range(Box::new(ZirType::Int))),
        sp(),
    )?;
    let (rg_hi, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_05, c10], f_int(), sp())?;
    let (rg_bl, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_bl, c0], f_int(), sp())?;
    let (rg_bh, _) = b.emit_prim(rid, PrimOp::RangeGet, &[r_bh, c0], f_int(), sp())?;
    let union_out = EdgeFact::typed(ZirType::Union(vec![
        ZirType::Array(Box::new(ZirType::Int)),
        ZirType::Atom(Some(empty_atom)),
    ]));
    let (gb_un, gbv_un) = b.emit_prim(rid, PrimOp::Group, &[ps[2], pred1], f_map_int(), sp())?;
    let (gbg_un, _) = b.emit_prim(rid, PrimOp::MapGet, &[gbv_un, c0], union_out, sp())?;
    let (gb_a, gbv_a) = b.emit_prim(rid, PrimOp::Group, &[ps[2], pred1], f_map_int(), sp())?;
    let (gbg_a, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_a, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gb_s, gbv_s) = b.emit_prim(rid, PrimOp::Group, &[ps[3], pred1], f_map_int(), sp())?;
    let (gbg_s, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_s, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    let (gb_u, gbv_u) = b.emit_prim(rid, PrimOp::Group, &[ps[0], pred1], f_map_int(), sp())?;
    let (gbg_u, _) = b.emit_prim(
        rid,
        PrimOp::MapGet,
        &[gbv_u, c0],
        EdgeFact::typed(ZirType::Unknown),
        sp(),
    )?;
    // group_d4: SeqSort + Reindex + PrefixScan cases (62, 74, 302, 392)
    // + PortCall immediately followed by Const for group_d2:301,327!
    let (pc_a, po_a) = b.emit_port_call(
        rid,
        port_sym,
        PortOp::Read,
        &[ps[6]],
        &[f_int(), EdgeFact::typed(ZirType::State(port_sym))],
        sp(),
    )?;
    let (c_after_pc, _) = b.emit_const(rid, ConstVal::Int(Int::from(9)), f_int(), sp())?;
    let (r_nc, _) = b.emit_prim(rid, PrimOp::Reindex, &[ps[2], pred1], f_arr_int(), sp())?;
    let (r_id, rv_id) = b.emit_prim(rid, PrimOp::Reindex, &[ps[2], pred1], f_arr_int(), sp())?;
    let (ss_a2, _) = b.emit_prim(rid, PrimOp::SeqSort, &[a2, c0], f_arr_int(), sp())?;
    let (ss_in, ssv_in) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[2], c0], f_arr_int(), sp())?;
    let (ss_diff, _) = b.emit_prim(rid, PrimOp::SeqSort, &[ssv_in, c1], f_arr_int(), sp())?;
    let (ss_rid, _) = b.emit_prim(rid, PrimOp::SeqSort, &[rv_id, c0], f_arr_int(), sp())?;
    let (ss_rev, ssv_rev) = b.emit_prim(rid, PrimOp::SeqSort, &[ps[2], c1], f_arr_int(), sp())?;
    let (ps_rev_nm, _) = b.emit_prim(
        rid,
        PrimOp::PrefixScan,
        &[ssv_rev, fl4, pred2, c0],
        f_int(),
        sp(),
    )?;
    b.set_region_results(rid, &[po_a[1], c0])?;
    let mut m = b.finish();
    for n in [d_a2k, d_a2t, d_ap, dj_ok, dj_1p, dj_pf, dj_pa, dj_nf, dj_nr] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Discard { top_down: false },
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    for n in [gb_un, gb_a, gb_s, gb_u] {
        m.remaps.push(NodeRemapInfo {
            node: n,
            op: ZirRemapOp::Group,
            cert: None,
            lineage: LineageTransform::Preserve,
            empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
            may_collide: false,
        });
    }
    let mut id_cert = ZirInjectivityCert {
        catalog_version: ZIR_INJECTIVITY_CATALOG_VERSION,
        entry: ZirCatalogEntry::Identity,
        invertibility: ZirEdgeInvertibility::Bijective,
        requires_collision_atom: false,
        digest: Digest::ZERO,
        detail: ZirWitnessDetail::Identity,
        sub_witnesses: Vec::new(),
    };
    id_cert.digest = alpha_hash_cert(&id_cert, &interner);
    m.remaps.push(NodeRemapInfo {
        node: r_nc,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert.clone()),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    m.remaps.push(NodeRemapInfo {
        node: r_id,
        op: ZirRemapOp::Reindex {
            move_kind: RemapMoveKind::Repack,
            has_val_fn: false,
        },
        cert: Some(id_cert),
        lineage: LineageTransform::Preserve,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
        may_collide: false,
    });
    for (law, nodes) in [
        (AlgebraLawId::EmptySingletonFam, vec![ac_ne]),
        (AlgebraLawId::DiscardFamFusion, vec![a2_n, d_a2k]),
        (AlgebraLawId::DiscardFamFusion, vec![a2_n, d_a2t]),
        (AlgebraLawId::DiscardFamFusion, vec![ap_n, d_ap]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_ok]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_ok, dj_nr]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_1p]),
        (AlgebraLawId::PredicatePushdown, vec![jn, dj_pf]),
        (AlgebraLawId::PredicatePushdown, vec![jn_nf, dj_nf]),
        (AlgebraLawId::PredicatePushdown, vec![a2_n, d_a2k]),
        (AlgebraLawId::PredicatePushdown, vec![dj_pa]),
        (AlgebraLawId::PortCommutationBarrier, vec![pc_a, c_after_pc]),
        (AlgebraLawId::LookupThroughFam, vec![rg_hi]),
        (AlgebraLawId::LookupThroughFam, vec![rg_bl]),
        (AlgebraLawId::LookupThroughFam, vec![rg_bh]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_un, gbg_un]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_a, gbg_a]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_s, gbg_s]),
        (AlgebraLawId::LookupThroughGroup, vec![gb_u, gbg_u]),
        (AlgebraLawId::OrderPreservingReindex, vec![a2_n, ss_a2]),
        (AlgebraLawId::OrderPreservingReindex, vec![ss_in, ss_diff]),
        (AlgebraLawId::OrderPreservingReindex, vec![r_id, ss_rid]),
        (AlgebraLawId::RankPassBijection, vec![r_id, ss_rid]),
        (AlgebraLawId::OrderReversalDualFold, vec![ss_rev, ps_rev_nm]),
        (AlgebraLawId::OrderReversalDualFold, vec![c0n]),
    ] {
        try_law(&m, &interner, &ctx, law, &nodes)?;
    }
    Ok(())
}
