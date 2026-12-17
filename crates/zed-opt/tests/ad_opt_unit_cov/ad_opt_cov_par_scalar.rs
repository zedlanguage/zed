//! Unit coverage tests for `scalarize`, `scalarize_emit`, `rebuild`, and `rebuild_par`.

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_num::{CanonF64, Int};
use zed_span::Span;
use zed_zir::{
    ConstVal, DagChunkEdge, DagChunkMeta, DagInputSource, DagScheduleEmitSpec, EdgeFact, ElseArm,
    ForkMode, JoinMode, ModuleBuilder, ParBoolOp, ParForkEmitSpec, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, WorkQuantum, ZirModule, ZirType,
};

use super::super::rebuild::{AdBuilder, copy_module_into_builder};
use super::super::{AdOptConfig, optimize_ad_module};

fn sp() -> Span {
    Span::synthetic()
}
fn ef(ty: ZirType) -> EdgeFact {
    EdgeFact::typed(ty)
}

fn build_theta_gamma_scalarize_module(mark_crypto: bool) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let f64_t = ef(ZirType::F64);
    let int_t = ef(ZirType::Int);
    let bool_t = ef(ZirType::Bool);
    let pair_t = ef(ZirType::Tuple(vec![ZirType::F64, ZirType::F64]));
    let (fid, body, ps) = b
        .begin_function(
            SymId(1),
            &[
                ParamSpec::new(f64_t.clone()),
                ParamSpec::new(f64_t.clone()),
                ParamSpec::new(int_t.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");
    if mark_crypto {
        b.record_cryptosafe(fid);
    }
    let init_pair = b
        .emit_prim(
            body,
            PrimOp::TupleMake,
            &[ps[0], ps[1]],
            pair_t.clone(),
            sp(),
        )
        .expect("init_pair")
        .1;

    // Theta with 1 scalarized tuple slot + 1 scalar counter slot.
    let (tb, tp) = b
        .create_region(
            RegionKind::ThetaBody,
            &[
                ParamSpec::new(pair_t.clone()),
                ParamSpec::new(int_t.clone()),
            ],
        )
        .expect("tb");
    let e0 = b
        .emit_prim(tb, PrimOp::TupleGet(0), &[tp[0]], f64_t.clone(), sp())
        .expect("e0")
        .1;
    let e1 = b
        .emit_prim(tb, PrimOp::TupleGet(1), &[tp[0]], f64_t.clone(), sp())
        .expect("e1")
        .1;
    let ne0 = b
        .emit_prim(tb, PrimOp::Add, &[e0, e1], f64_t.clone(), sp())
        .expect("ne0")
        .1;
    let next_pair = b
        .emit_prim(tb, PrimOp::TupleMake, &[ne0, e1], pair_t.clone(), sp())
        .expect("np")
        .1;
    let one = b
        .emit_const(tb, ConstVal::Int(Int::from(1)), int_t.clone(), sp())
        .expect("1")
        .1;
    let zero = b
        .emit_const(tb, ConstVal::Int(Int::from(0)), int_t.clone(), sp())
        .expect("0")
        .1;
    let ncnt = b
        .emit_prim(tb, PrimOp::Sub, &[tp[1], one], int_t.clone(), sp())
        .expect("ncnt")
        .1;
    let cond = b
        .emit_prim(tb, PrimOp::Gt, &[ncnt, zero], bool_t.clone(), sp())
        .expect("cond")
        .1;
    b.set_region_results(tb, &[cond, next_pair, ncnt])
        .expect("tres");
    let (_, touts) = b
        .emit_theta(
            body,
            tb,
            &[init_pair, ps[2]],
            &[pair_t.clone(), int_t.clone()],
            sp(),
        )
        .expect("theta");

    // Gamma returning (Tuple(F64, F64), Int) where slot 0 is scalarized and slot 1 is scalar.
    let z0 = b
        .emit_const(body, ConstVal::Int(Int::from(0)), int_t.clone(), sp())
        .expect("z0")
        .1;
    let pred = b
        .emit_prim(body, PrimOp::Eq, &[touts[1], z0], bool_t, sp())
        .expect("pred")
        .1;
    let (br0, bp0) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(pair_t.clone()),
                ParamSpec::new(int_t.clone()),
            ],
        )
        .expect("br0");
    let b0_a = b
        .emit_prim(br0, PrimOp::TupleGet(0), &[bp0[0]], f64_t.clone(), sp())
        .expect("b0a")
        .1;
    let b0_b = b
        .emit_prim(br0, PrimOp::TupleGet(1), &[bp0[0]], f64_t.clone(), sp())
        .expect("b0b")
        .1;
    let b0_one = b
        .emit_const(br0, ConstVal::F64(CanonF64::new(1.0)), f64_t.clone(), sp())
        .expect("b01")
        .1;
    let b0_a2 = b
        .emit_prim(br0, PrimOp::Add, &[b0_a, b0_one], f64_t.clone(), sp())
        .expect("b0a2")
        .1;
    let b0_p = b
        .emit_prim(br0, PrimOp::TupleMake, &[b0_a2, b0_b], pair_t.clone(), sp())
        .expect("b0p")
        .1;
    b.set_region_results(br0, &[b0_p, bp0[1]]).expect("b0res");

    let (br1, bp1) = b
        .create_region(
            RegionKind::GammaBranch,
            &[
                ParamSpec::new(pair_t.clone()),
                ParamSpec::new(int_t.clone()),
            ],
        )
        .expect("br1");
    let b1_a = b
        .emit_prim(br1, PrimOp::TupleGet(0), &[bp1[0]], f64_t.clone(), sp())
        .expect("b1a")
        .1;
    let b1_b = b
        .emit_prim(br1, PrimOp::TupleGet(1), &[bp1[0]], f64_t.clone(), sp())
        .expect("b1b")
        .1;
    let b1_p = b
        .emit_prim(br1, PrimOp::TupleMake, &[b1_b, b1_a], pair_t.clone(), sp())
        .expect("b1p")
        .1;
    b.set_region_results(br1, &[b1_p, bp1[1]]).expect("b1res");

    let (_, gouts) = b
        .emit_gamma(
            body,
            pred,
            &[touts[0], touts[1]],
            &[br0, br1],
            &[pair_t, int_t],
            sp(),
        )
        .expect("gamma");
    let out0 = b
        .emit_prim(body, PrimOp::TupleGet(0), &[gouts[0]], f64_t.clone(), sp())
        .expect("out0")
        .1;
    let out1 = b
        .emit_prim(body, PrimOp::TupleGet(1), &[gouts[0]], f64_t.clone(), sp())
        .expect("out1")
        .1;
    let sum = b
        .emit_prim(body, PrimOp::Add, &[out0, out1], f64_t, sp())
        .expect("sum")
        .1;
    b.set_region_results(body, &[sum, gouts[1]]).expect("fres");
    b.set_entry(fid);
    b.finish()
}

#[test]
fn ad_opt_scalarize_theta_and_gamma_plus_cryptosafe_barrier() {
    let m = build_theta_gamma_scalarize_module(false);
    let res = optimize_ad_module(&m, &AdOptConfig::strict_ieee()).expect("opt");
    assert!(res.stats.tuple_projections_folded >= 4);

    let mc = build_theta_gamma_scalarize_module(true);
    let resc = optimize_ad_module(&mc, &AdOptConfig::reals()).expect("opt crypto reals");
    assert_eq!(resc.stats.tuple_projections_folded, 0);
    assert_eq!(resc.stats.dead_nodes_eliminated, 0);
}

#[test]
fn ad_opt_rebuild_par_nodes_else_handle_and_builder_latch() {
    let mut b = ModuleBuilder::new();
    let bool_t = ef(ZirType::Bool);
    let f64_t = ef(ZirType::F64);
    let atom_t = ef(ZirType::Union(vec![
        ZirType::F64,
        ZirType::Atom(Some(SymId(50))),
    ]));
    let (fid, body, ps) = b
        .begin_function(
            SymId(2),
            &[
                ParamSpec::new(bool_t.clone()),
                ParamSpec::new(f64_t.clone()),
                ParamSpec::new(atom_t.clone()),
            ],
            true,
            sp(),
        )
        .expect("fn");

    // ParBool
    let (pb0, pp0) = b
        .create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_t.clone())])
        .expect("pb0");
    b.set_region_results(pb0, &[pp0[0]]).expect("pb0r");
    let (pb1, pp1) = b
        .create_region(RegionKind::ParBoolBranch, &[ParamSpec::new(bool_t.clone())])
        .expect("pb1");
    b.set_region_results(pb1, &[pp1[0]]).expect("pb1r");
    let (_, pb_out) = b
        .emit_par_bool(
            body,
            ParBoolOp::And,
            true,
            &[ps[0]],
            &[pb0, pb1],
            bool_t.clone(),
            sp(),
        )
        .expect("par_bool");

    // ParFork with explicit ParForkPlan
    let (pf0, pfp0) = b
        .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f64_t.clone())])
        .expect("pf0");
    b.set_region_results(pf0, &[pfp0[0]]).expect("pf0r");
    let (pf1, pfp1) = b
        .create_region(RegionKind::ParForkBranch, &[ParamSpec::new(f64_t.clone())])
        .expect("pf1");
    b.set_region_results(pf1, &[pfp1[0]]).expect("pf1r");
    let (_, pf_outs) = b
        .emit_par_fork(
            body,
            ParForkEmitSpec {
                join_mode: JoinMode::All,
                fork_mode: ForkMode::Guarded,
                spec_arm_mask: 0,
                guard: Some(pb_out),
                forwarded_inputs: &[ps[1]],
                branches: &[pf0, pf1],
                branch_quanta: vec![WorkQuantum::ZERO, WorkQuantum::ZERO],
                out_facts: &[f64_t.clone(), f64_t.clone()],
                spec_mem_headroom_pct: 0,
                cryptosafe: false,
            },
            sp(),
        )
        .expect("par_fork");

    // DagSchedule
    let (dc0, dcp0) = b
        .create_region(RegionKind::DagChunk, &[ParamSpec::new(f64_t.clone())])
        .expect("dc0");
    b.set_region_results(dc0, &[dcp0[0]]).expect("dc0r");
    let (dc1, dcp1) = b
        .create_region(
            RegionKind::DagChunk,
            &[ParamSpec::new(f64_t.clone()), ParamSpec::new(f64_t.clone())],
        )
        .expect("dc1");
    let dsum = b
        .emit_prim(dc1, PrimOp::Add, &[dcp1[0], dcp1[1]], f64_t.clone(), sp())
        .expect("dsum")
        .1;
    b.set_region_results(dc1, &[dsum]).expect("dc1r");
    let (_, dag_outs) = b
        .emit_dag_schedule(
            body,
            DagScheduleEmitSpec {
                fork_mode: ForkMode::Guarded,
                guard: Some(pb_out),
                outer_inputs: &[pf_outs[0]],
                chunks: vec![
                    DagChunkMeta {
                        region: dc0,
                        quantum: WorkQuantum::ZERO,
                        heft_rank: 2,
                        lpt_rank: 2,
                        heft_lane: 0,
                        input_sources: vec![DagInputSource::OuterInput(0)],
                        result_count: 1,
                    },
                    DagChunkMeta {
                        region: dc1,
                        quantum: WorkQuantum::ZERO,
                        heft_rank: 1,
                        lpt_rank: 1,
                        heft_lane: 1,
                        input_sources: vec![
                            DagInputSource::OuterInput(0),
                            DagInputSource::ChunkOutput {
                                chunk: 0,
                                result_idx: 0,
                            },
                        ],
                        result_count: 1,
                    },
                ],
                edges: vec![DagChunkEdge {
                    from_chunk: 0,
                    to_chunk: 1,
                }],
                output_sources: vec![(1, 0)],
                out_facts: std::slice::from_ref(&f64_t),
            },
            sp(),
        )
        .expect("dag");

    // ElseHandle with arm + default_arm
    let (eh_b, eh_bp) = b
        .create_region(RegionKind::ElseBody, &[ParamSpec::new(atom_t.clone())])
        .expect("ehb");
    b.set_region_results(eh_b, &[eh_bp[0]]).expect("ehbr");
    let (eh_a, _eh_ap) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(ef(ZirType::Unit)),
                ParamSpec::new(atom_t.clone()),
            ],
        )
        .expect("eha");
    let z1 = b
        .emit_const(eh_a, ConstVal::F64(CanonF64::new(1.0)), f64_t.clone(), sp())
        .expect("z1")
        .1;
    b.set_region_results(eh_a, &[z1]).expect("ehar");
    let (eh_d, _eh_dp) = b
        .create_region(
            RegionKind::ElseHandler,
            &[
                ParamSpec::new(ef(ZirType::Atom(None))),
                ParamSpec::new(atom_t),
            ],
        )
        .expect("ehd");
    let z2 = b
        .emit_const(eh_d, ConstVal::F64(CanonF64::new(2.0)), f64_t.clone(), sp())
        .expect("z2")
        .1;
    b.set_region_results(eh_d, &[z2]).expect("ehdr");
    let (_, eh_outs) = b
        .emit_else_handle(
            body,
            eh_b,
            &[ElseArm {
                atom: SymId(50),
                handler: eh_a,
            }],
            Some(eh_d),
            &[ps[2]],
            std::slice::from_ref(&f64_t),
            sp(),
        )
        .expect("else_handle");

    let fin = b
        .emit_prim(body, PrimOp::Add, &[dag_outs[0], eh_outs[0]], f64_t, sp())
        .expect("fin")
        .1;
    b.set_region_results(body, &[fin]).expect("res");
    b.set_entry(fid);
    let m = b.finish();

    let copied = copy_module_into_builder(&m).finish().expect("copy");
    assert_eq!(copied.par_fork_plans.len(), 1);
    let res = optimize_ad_module(&m, &AdOptConfig::reals()).expect("opt par reals");
    assert_eq!(res.module.par_fork_plans.len(), 1);
    assert!(!res.module.par_fork_plans[0].cryptosafe);

    // Exercise AdBuilder::latch error path cleanly.
    let mut ab = AdBuilder::new();
    ab.set_region_results(RegionId(999), &[ValueId(0)]);
    ab.set_region_results(RegionId(998), &[ValueId(0)]);
    assert!(ab.finish().is_err());
}
