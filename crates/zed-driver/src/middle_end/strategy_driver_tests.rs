//! Unit tests for [`super`] covering mode selection, zero-alloc `@cryptosafe`
//! validation parity, safe niche + DDG proof unlocks, and negative controls.

use zed_intern::Interner;
use zed_num::Int;
use zed_opt::strategy::{OptStrategyMode, validate_opt_strategy_plan};
use zed_span::Span;
use zed_zir::{
    DdgEdgeRank, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, ZirType,
};

use super::*;

#[test]
fn mode_selection_and_validation_cover_off_debug_release_and_cryptosafe() {
    let host = host_target_kind();
    assert_eq!(select_strategy_mode(MiddleEndLevel::Off, false), None);
    assert_eq!(select_strategy_mode(MiddleEndLevel::Off, true), None);
    assert_eq!(
        select_strategy_mode(MiddleEndLevel::Debug, false),
        Some(OptStrategyMode::Debug)
    );
    assert_eq!(
        select_strategy_mode(MiddleEndLevel::Release, false),
        Some(OptStrategyMode::R7EGraphSpeed)
    );
    assert_eq!(
        select_strategy_mode(MiddleEndLevel::Release, true),
        Some(OptStrategyMode::Cryptosafe)
    );

    assert!(
        select_and_validate_strategy(MiddleEndLevel::Off, false, host)
            .unwrap()
            .is_none()
    );
    let dbg = select_and_validate_strategy(MiddleEndLevel::Debug, false, host)
        .unwrap()
        .unwrap();
    assert!(dbg.run_laws && !dbg.run_fusion && !dbg.run_egraph && !dbg.run_newton_fix);
    assert!(dbg.run_niche_unlocks && !dbg.run_ddg_unlocks);

    let rel = select_and_validate_strategy(MiddleEndLevel::Release, false, host)
        .unwrap()
        .unwrap();
    assert!(rel.run_laws && rel.run_fusion && rel.run_egraph && rel.run_newton_fix);
    assert!(rel.run_niche_unlocks && rel.run_ddg_unlocks);
    assert_ne!(dbg.opt_plan_digest, rel.opt_plan_digest);
    assert_ne!(dbg.codegen_plan_digest, rel.codegen_plan_digest);

    let cs = select_and_validate_strategy(MiddleEndLevel::Release, true, host)
        .unwrap()
        .unwrap();
    assert!(cs.cryptosafe && !cs.run_newton_fix);

    // Zero-alloc @cryptosafe fast path MUST produce bit-identical digests to full validation.
    let fast = validate_cryptosafe_fast_path(host).unwrap();
    let expected_opt = validate_opt_strategy_plan(
        OptStrategyMode::Cryptosafe,
        zed_cryptosafe_opt_pipeline(),
        &STRICT_PROPOSALS,
    )
    .unwrap();
    assert_eq!(fast.strategy_digest, expected_opt.plan_digest);
    assert_eq!(fast.strategy_digest, cs.opt_plan_digest);
    assert_eq!(fast.codegen_strategy_digest, cs.codegen_plan_digest);
    assert_eq!(fast.catalog_unlocks, cs.catalog_unlock_count);

    // FPU-less MCU target validates I64 cleanly without F64 FPU error.
    let mcu = select_and_validate_strategy(MiddleEndLevel::Release, false, TargetKind::McuRv32im)
        .unwrap()
        .unwrap();
    assert!(mcu.active_stage_count > 0);
}

#[test]
fn proof_unlocks_classify_niche_unions_ddg_ranks_and_negative_controls() {
    let mut interner = Interner::new();
    let atom = interner.intern("err");
    let mut b = ModuleBuilder::new();
    let nonneg_dom =
        DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(100)));
    let sum_dom = DomainSummary::from_interval(IntInterval::closed(Int::from(0), Int::from(200)));
    let niched_ty = ZirType::Union(vec![ZirType::Int, ZirType::Atom(Some(atom))]);
    let niched_fact = EdgeFact::typed(niched_ty).with_domain(nonneg_dom.clone());
    let bounded_int = EdgeFact::typed(ZirType::Int).with_domain(nonneg_dom);
    let sp = Span::synthetic();
    let (fid, rid, ps) = b
        .begin_function(
            interner.intern("f"),
            &[
                ParamSpec::new(niched_fact),
                ParamSpec::new(bounded_int),
                ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ],
            true,
            sp,
        )
        .unwrap();
    b.set_entry(fid);
    let (_, v_sum) = b
        .emit_prim(
            rid,
            PrimOp::Add,
            &[ps[1], ps[1]],
            EdgeFact::typed(ZirType::Int).with_domain(sum_dom),
            sp,
        )
        .unwrap();
    b.set_region_results(rid, &[v_sum]).unwrap();
    let mut m = b.finish();
    let cert = crate::emit_module_ddg_ranks(&mut m, &interner).unwrap();

    let sched = select_and_validate_strategy(MiddleEndLevel::Release, false, host_target_kind())
        .unwrap()
        .unwrap();
    let summary = compute_module_proof_unlocks(&m, Some(&cert), &sched).unwrap();
    // Bounded NichedI64 + bounded Int param + bounded Int sum = 3 unboxed 8B registers;
    // unbounded Int param `ps[2]` remains 16B StandardWord.
    assert_eq!(summary.niche_unboxed, 3);
    assert_eq!(summary.niche_tag_elided, 1);
    assert!(summary.ddg_vectorizable >= 3);
    assert!(summary.unlocked_proof_count > summary.catalog_unlocks);
    assert_ne!(summary.strategy_digest, [0u8; 32]);
    assert_ne!(summary.ddg_report_digest, [0u8; 32]);

    // Tampered TraceOrderCert digest must fail closed.
    let mut bad_cert = cert;
    bad_cert.cert_digest.0[0] ^= 1;
    assert!(compute_module_proof_unlocks(&m, Some(&bad_cert), &sched).is_err());

    // Zero-alloc @cryptosafe stage validator negative controls.
    assert!(validate_cryptosafe_stages_zero_alloc(&[OptStageId::SpeculativeSelectPlan]).is_err());
    assert!(
        validate_cryptosafe_stages_zero_alloc(&[
            OptStageId::Tier1LinearCanonicalizer,
            OptStageId::ZedVerifyCertEmit,
            OptStageId::SafeNicheUnboxing,
        ])
        .is_err()
    );
    assert!(validate_cryptosafe_stages_zero_alloc(&[OptStageId::WeldBuilderFusion]).is_err());
    assert!(
        validate_cryptosafe_stages_zero_alloc(&[OptStageId::Tier1LinearCanonicalizer]).is_err()
    );
    assert!(count_validated_stage_unlocks(&[OptStageId::SpeculativeSelectPlan], true).is_err());

    // Enrich guard paths (`!applied`, `Debug`, missing residual/cert).
    let mut rep = MiddleEndReport::default();
    enrich_report_with_ddg_unlocks(&mut rep, None, None, &interner).unwrap();
    rep.applied = true;
    rep.level = MiddleEndLevel::Release;
    enrich_report_with_ddg_unlocks(&mut rep, None, None, &interner).unwrap();
}

#[test]
fn enrich_ddg_unlocks_handles_parbool_and_uncertified_rec_while_rejecting_forgeries() {
    // 1. ParBool (`&&&`) compiles cleanly under Release and earns grounded Tier2BranchInduced DDG unlocks.
    let pb_src = "par_check(a: bool, b: bool) -> bool = a &&& b;\n\
                  main() -> bool = par_check(true, true);\n";
    let pb_unit =
        crate::compile_source("pb_reg.zed", pb_src, crate::CompileConfig::default()).unwrap();
    assert!(!pb_unit.has_errors());
    let pb_rep = pb_unit.middle_end.unwrap();
    assert!(pb_rep.applied);
    assert!(pb_rep.ddg_vectorizable > 0);

    // 2. Uncertified general recursion compiles cleanly with `ddg_vectorizable == 0`,
    //    while tampering its `TraceOrderCert` digest STILL fails closed with `Err`.
    let rec_src = "spin(n: int) -> int = spin(n + 1);\nmain() -> int = spin(0);\n";
    let rec_unit =
        crate::compile_source("rec_reg.zed", rec_src, crate::CompileConfig::default()).unwrap();
    assert!(!rec_unit.has_errors());
    let mut rec_rep = rec_unit.middle_end.unwrap();
    assert!(rec_rep.applied);
    assert_eq!(rec_rep.ddg_vectorizable, 0);
    let mut tampered = rec_unit.trace_order_cert.clone().unwrap();
    tampered.cert_digest.0[0] ^= 0xff;
    assert!(
        enrich_report_with_ddg_unlocks(
            &mut rec_rep,
            rec_unit.residual(),
            Some(&tampered),
            &rec_unit.interner,
        )
        .is_err()
    );

    // 3. Forged `Tier2BranchInduced` on a plain non-ParBool `Add` value MUST fail closed!
    let add_src = "f(x: int) -> int = x + 1;\nmain() -> int = f(5);\n";
    let mut add_unit =
        crate::compile_source("forged_br.zed", add_src, crate::CompileConfig::default()).unwrap();
    let res = add_unit.staged.residual.as_mut().unwrap();
    let target = res
        .residual_module
        .ddg_ranks
        .iter_mut()
        .find(|r| r.edge_rank == DdgEdgeRank::Tier1Static)
        .unwrap();
    target.edge_rank = DdgEdgeRank::Tier2BranchInduced;
    let forged_alpha =
        zed_zir::alpha_hash_module(&res.residual_module, &add_unit.interner).unwrap();
    let forged_cert = TraceOrderCert::new(forged_alpha, Vec::new(), Vec::new(), Vec::new());
    let mut forged_rep = add_unit.middle_end.unwrap();
    assert!(
        enrich_report_with_ddg_unlocks(
            &mut forged_rep,
            add_unit.residual(),
            Some(&forged_cert),
            &add_unit.interner,
        )
        .is_err()
    );
}

#[test]
fn is_par_bool_value_covers_node_output_parbool() {
    let unit = crate::compile_source(
        "pb_node.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(2);\n",
        crate::CompileConfig::default(),
    )
    .expect("compile");
    let mut m = unit.residual().expect("residual").residual_module.clone();
    if let Some(fdef) = m.funcs.get(zed_zir::FuncId(0))
        && let Some(mut node) = m.nodes.get(zed_zir::NodeId(0)).cloned()
        && let Some(mut vdef) = m.values.get(zed_zir::ValueId(0)).cloned()
    {
        node.kind = zed_zir::NodeKind::ParBool {
            op: zed_zir::ParBoolOp::And,
            full_scan: false,
            branches: zed_zir::IdSpan::EMPTY,
        };
        let nid = m.nodes.push(node);
        vdef.region = fdef.body;
        vdef.origin = zed_zir::ValueOrigin::NodeOutput {
            node: nid,
            index: 0,
        };
        let vid = m.values.push(vdef);
        assert!(is_par_bool_value(&m, vid));
    }
}
