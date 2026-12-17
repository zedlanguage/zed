use super::*;
use crate::middle_end::MiddleEndLevel;
use crate::middle_end::egraph_pass::{
    EGraphPassConfig, egraph_pass_with_config, is_skippable_egraph_err,
};
use crate::middle_end::strategy_driver::{
    select_and_validate_strategy, validate_strategy_for_mode,
};
use zed_codegen::strategy::TargetKind;
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::egraph::zir_bridge::ZirBridgeError;
use zed_opt::egraph::{
    EAcOp, EGraph, ENode, EUnaryOp, ExtractedId, MergeReason, standard_algebraic_rules,
};
use zed_opt::newton_fix::NewtonConfig;
use zed_opt::strategy::OptStrategyMode;
use zed_zir::ZirError;

fn empty_extracted_dag() -> ExtractedDag {
    ExtractedDag {
        nodes: Vec::new(),
        source_classes: Vec::new(),
        root: ExtractedId(0),
        total_tree_cost: 0,
        total_dag_cost: 0,
        root_is_secret: false,
        contains_wipe: false,
    }
}

#[test]
fn egraph_newton_wipe_selective_superior_and_boundary_error_paths() {
    let model = DefaultCostModel::default();

    // 1. Wipe-preserving class with both non-wipe and wipe-carrying child exercises lines 80-91.
    let mut eg = EGraph::new();
    let x = eg.add(ENode::Var(0)).expect("var");
    let c0 = eg.add(ENode::ConstInt(Int::from(0_i64))).expect("c0");
    let w = eg.add(ENode::Unary(EUnaryOp::Wipe, x)).expect("wipe");
    let add_w = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![w, c0]))
        .expect("add_w");
    let plain_x = eg
        .add(ENode::AcMulti(EAcOp::Add, vec![x, c0]))
        .expect("plain");
    // Merge wipe-carrying class with plain non-wipe node so `live_has_wipe` skips `plain_x`
    // while keeping `add_w` (`child_wipe = true`).
    let _ = eg.union(w, add_w, MergeReason::Congruence);
    let _ = eg.union(w, plain_x, MergeReason::Congruence);
    eg.rebuild().expect("rebuild");

    let (cost_ok, sccs) =
        solve_egraph_newton_costs(&mut eg, w, &model, NewtonConfig::default()).expect("newton");
    assert!(cost_ok > 0 && sccs >= 1);

    // 2. Build a 2-class SCC (`a = Neg(b)`, `b = Neg(a)`) and set `max_scc_dim: 1`
    //    to trigger `NewtonError::SccDimExceeded` -> `solve_selective_superior` fallback!
    let mut eg2 = EGraph::new();
    let x2 = eg2.add(ENode::Var(0)).expect("x2");
    let na = eg2.add(ENode::Unary(EUnaryOp::Neg, x2)).expect("na");
    let nb = eg2.add(ENode::Unary(EUnaryOp::Neg, na)).expect("nb");
    let _ = eg2.union(x2, nb, MergeReason::Congruence);
    eg2.rebuild().expect("rebuild2");
    let (cost_2, _) =
        solve_egraph_newton_costs(&mut eg2, x2, &model, NewtonConfig::default()).expect("ok2");
    let tiny_cfg = NewtonConfig {
        max_scc_dim: 1,
        ..NewtonConfig::default()
    };
    let (cost_fb, _) = solve_egraph_newton_costs(&mut eg2, x2, &model, tiny_cfg).expect("fallback");
    assert_eq!(cost_fb, cost_2);

    // 3. Invalid config (`max_scc_dim: 0`), invalid root EClassId (triggers `egraph_err_val`),
    //    and non-converging / infinite-cost cyclic class (no finite representative).
    let mut eg_inf = EGraph::new();
    let v = eg_inf.add(ENode::Var(0)).expect("v");
    let neg_v = eg_inf.add(ENode::Unary(EUnaryOp::Neg, v)).expect("neg");
    assert!(
        solve_egraph_newton_costs(
            &mut eg_inf,
            neg_v,
            &model,
            NewtonConfig {
                max_scc_dim: 0,
                ..NewtonConfig::default()
            },
        )
        .is_err()
    );
    assert!(
        solve_egraph_newton_costs(&mut eg_inf, EClassId(999), &model, NewtonConfig::default())
            .is_err()
    );
    // Purely-wipe class merged with non-wipe leaf where no term survives (no finite rep).
    let mut eg_no_fin = EGraph::new();
    let w_x = eg_no_fin.add(ENode::Var(0)).expect("wx");
    let w_u = eg_no_fin
        .add(ENode::Unary(EUnaryOp::Wipe, w_x))
        .expect("wu");
    let _ = eg_no_fin.union(w_x, w_u, MergeReason::Congruence);
    eg_no_fin.rebuild().expect("rebuild_nf");
    let _ = solve_egraph_newton_costs(
        &mut eg_no_fin,
        w_u,
        &model,
        NewtonConfig {
            max_rounds: 1,
            ..NewtonConfig::default()
        },
    );

    // 4. `is_skippable_egraph_err` non-skippable ZirError branch.
    assert!(!is_skippable_egraph_err(&ZirBridgeError::Zir(
        ZirError::EmptyGraph
    )));

    // 5. `egraph_pass_with_config` with include_distributive + extra_rules + Rat/Str/f64 functions,
    //    `run_newton_cost_check = false`, multi-result function skip, and tiny limits.
    let unit = crate::compile_source_with_mode(
        "eg_cov.zed",
        "f(x: int, y: int) -> int = x * (y + 1) + (-(-x));\n\
         r(a: rat, b: rat) -> rat = a + b;\n\
         s(msg: Utf8String) -> int = msg.len;\n\
         fl(a: f64, b: f64) -> f64 = a + b;\n\
         main() -> int = f(3, 4);\n",
        crate::CompileConfig::at(MiddleEndLevel::Debug),
        zed_syntax::SyntaxMode::DotAssign,
    )
    .expect("compile");
    let zir = unit.residual().expect("res").residual_module.clone();
    let mut cfg = EGraphPassConfig::default();
    cfg.converge.include_distributive = true;
    cfg.converge.extra_rules = standard_algebraic_rules().into_iter().take(1).collect();
    cfg.use_dag_aware_extract = false;
    cfg.run_newton_cost_check = true;
    let out = egraph_pass_with_config(&zir, &unit.interner, &cfg).expect("egraph pass");
    assert!(out.funcs >= 1);

    let cfg_no_newton = EGraphPassConfig {
        run_newton_cost_check: false,
        ..EGraphPassConfig::default()
    };
    let _ = egraph_pass_with_config(&zir, &unit.interner, &cfg_no_newton).expect("no newton");

    // Tiny e-graph limits -> exercises capacity/rebuild error paths cleanly.
    let mut cfg_tiny = EGraphPassConfig::default();
    cfg_tiny.converge.limits.max_nodes = 1;
    let _ = egraph_pass_with_config(&zir, &unit.interner, &cfg_tiny);

    // Also test `snapshot_boundaries` & `splice_and_verify_boundaries` error paths.
    let empty_zir = ZirModule::default();
    let fake_fid = FuncId(99);
    assert!(
        splice_and_verify_boundaries(&zir, &[(fake_fid, empty_extracted_dag())], &Interner::new())
            .is_err()
    );
    assert!(snapshot_boundaries(&empty_zir, &[(fake_fid, empty_extracted_dag())]).is_err());
    // Module with function pointing to invalid body RegionId(999) hits line 123 & egraph_pass line 260!
    let mut broken_body_zir = zir.clone();
    if let Some(f0) = broken_body_zir.funcs.get_mut(FuncId(0)) {
        f0.body = zed_zir::RegionId(999);
    }
    assert!(snapshot_boundaries(&broken_body_zir, &[(FuncId(0), empty_extracted_dag())]).is_err());
    let _ = egraph_pass_with_config(&broken_body_zir, &unit.interner, &cfg_no_newton);
    // Function with empty results hits egraph_pass line 263 (`region.results.len() != 1`).
    let mut no_res_zir = zir.clone();
    if let Some(f0) = no_res_zir.funcs.get(FuncId(0)) {
        let body = f0.body;
        if let Some(reg) = no_res_zir.regions.get_mut(body) {
            reg.results.clear();
        }
    }
    let _ = egraph_pass_with_config(&no_res_zir, &unit.interner, &cfg_no_newton);
    // Splice error on empty ExtractedDag for FuncId(0) hits splice error path.
    assert!(
        splice_and_verify_boundaries(&zir, &[(FuncId(0), empty_extracted_dag())], &unit.interner)
            .is_err()
    );

    // 6. `strategy_driver` Arm64Neon target validation + cryptosafe mode.
    let s_arm = select_and_validate_strategy(MiddleEndLevel::Release, false, TargetKind::Arm64Neon)
        .expect("arm64 release");
    assert!(s_arm.is_some());
    let s_crypto = validate_strategy_for_mode(
        OptStrategyMode::Cryptosafe,
        MiddleEndLevel::Release,
        TargetKind::Arm64Neon,
    )
    .expect("arm64 crypto");
    assert_eq!(s_crypto.mode, OptStrategyMode::Cryptosafe);

    // 7. `strategy_driver::validate_codegen_passes_zero_alloc` reversed-pass error (L291).
    let mut rev_passes = zed_codegen::strategy::cranelift_default_pipeline().to_vec();
    rev_passes.reverse();
    assert!(
        super::super::strategy_driver::validate_codegen_passes_zero_alloc(
            TargetKind::X86_64Avx2,
            &rev_passes,
            true
        )
        .is_err()
    );

    // 8. `egraph_newton::verify_spliced_boundaries` every drift/disappearance error arm (L165..L196).
    let mut s_mod = zir.clone();
    assert!(
        verify_spliced_boundaries(
            &mut s_mod,
            &[FuncBoundarySnapshot {
                fid: FuncId(999),
                param_reprs: Vec::new(),
                result_repr: ValueRepr::HeapRc,
                result_domain: None,
            }]
        )
        .is_err()
    );
    let mut s_bad_body = zir.clone();
    s_bad_body.funcs.get_mut(FuncId(0)).expect("f0").body = zed_zir::RegionId(999);
    assert!(
        verify_spliced_boundaries(
            &mut s_bad_body,
            &[FuncBoundarySnapshot {
                fid: FuncId(0),
                param_reprs: Vec::new(),
                result_repr: ValueRepr::HeapRc,
                result_domain: None,
            }]
        )
        .is_err()
    );
    let f0_body = zir.funcs.get(FuncId(0)).expect("f0").body;
    let f0_reg = zir.regions.get(f0_body).expect("f0 reg");
    let f0_p_reprs: Vec<ValueRepr> = f0_reg
        .params
        .iter()
        .map(|&pv| {
            zir.edge_fact(pv)
                .map_or(ValueRepr::Mixed, EdgeFact::value_repr)
        })
        .collect();
    let f0_r_repr = zir
        .edge_fact(f0_reg.results[0])
        .map_or(ValueRepr::Mixed, EdgeFact::value_repr);
    let wrong_repr = if f0_r_repr == ValueRepr::HeapRc {
        ValueRepr::UnboxedScalar
    } else {
        ValueRepr::HeapRc
    };
    assert!(
        verify_spliced_boundaries(
            &mut s_mod,
            &[FuncBoundarySnapshot {
                fid: FuncId(0),
                param_reprs: Vec::new(), // arity mismatch (f takes 2 params)
                result_repr: f0_r_repr,
                result_domain: None,
            }]
        )
        .is_err()
    );
    let mut drifted_params = f0_p_reprs.clone();
    if let Some(first) = drifted_params.first_mut() {
        *first = if *first == ValueRepr::HeapRc {
            ValueRepr::UnboxedScalar
        } else {
            ValueRepr::HeapRc
        };
    }
    assert!(
        verify_spliced_boundaries(
            &mut s_mod,
            &[FuncBoundarySnapshot {
                fid: FuncId(0),
                param_reprs: drifted_params,
                result_repr: f0_r_repr,
                result_domain: None,
            }]
        )
        .is_err()
    );
    assert!(
        verify_spliced_boundaries(
            &mut s_mod,
            &[FuncBoundarySnapshot {
                fid: FuncId(0),
                param_reprs: f0_p_reprs,
                result_repr: wrong_repr,
                result_domain: None,
            }]
        )
        .is_err()
    );

    // 9. `egraph_pass` remaining branches: derive_var_sorts (Rat + Str/None), converge_single_func(OOB),
    //    EGraph::with_capacity error, scheduler error, float rewrite rejection (L318), extract error.
    let sorts = super::super::egraph_pass::derive_var_sorts(&[
        zed_zir::ZirType::Int,
        zed_zir::ZirType::Rat,
        zed_zir::ZirType::F64,
        zed_zir::ZirType::F32,
        zed_zir::ZirType::Bool,
        zed_zir::ZirType::Str,
    ]);
    assert_eq!(sorts.len(), 5);
    assert!(
        super::super::egraph_pass::converge_single_func(
            &zir,
            FuncId(999),
            &cfg_no_newton,
            &unit.interner
        )
        .expect("oob fid")
        .is_none()
    );
    let mut cfg_zero_cap = EGraphPassConfig::default();
    cfg_zero_cap.converge.limits.max_nodes = 0;
    assert!(
        super::super::egraph_pass::converge_single_func(
            &zir,
            FuncId(0),
            &cfg_zero_cap,
            &unit.interner
        )
        .is_err()
    );
    let mut cfg_bad_sched = EGraphPassConfig::default();
    cfg_bad_sched.converge.scheduler.max_iterations = 0;
    let mut eg_fl = EGraph::new();
    let v0 = eg_fl.add(ENode::Var(0)).expect("v0");
    let z0 = eg_fl
        .add(ENode::ConstInt(zed_num::Int::from(0_i64)))
        .expect("z0");
    let add_fl = eg_fl
        .add(ENode::AcMulti(zed_opt::egraph::EAcOp::Add, vec![v0, z0]))
        .expect("add");
    eg_fl.rebuild().expect("rb");
    let _ =
        super::super::egraph_pass::saturate_and_extract(&mut eg_fl, add_fl, false, &cfg_bad_sched);
    // Strict float rejection when a rule merges (`x + 0 -> x`) inside a float function (L318)!
    assert!(
        super::super::egraph_pass::saturate_and_extract(
            &mut eg_fl,
            add_fl,
            true,
            &EGraphPassConfig::default()
        )
        .is_err()
    );
    // Extract error (`max_nodes = 0`) on non-empty e-graph hits L329.
    let mut cfg_bad_ext = EGraphPassConfig::default();
    cfg_bad_ext.converge.extract.max_nodes = 0;
    let mut eg_ext = EGraph::new();
    let ev = eg_ext.add(ENode::Var(0)).expect("ev");
    let _ = super::super::egraph_pass::saturate_and_extract(&mut eg_ext, ev, false, &cfg_bad_ext);

    // 10. `egraph_newton::verify_spliced_boundaries` L203 (`validate_module` Err) +
    //     `egraph_pass` L285 (`saturate_and_extract` Err via `max_nodes = 0`), L332 (Newton Err),
    //     L443 (non-empty `var_sorts`), and L177 (`egraph_pass_with_config` Err propagation).
    let mut bad_valid_mod = zir.clone();
    bad_valid_mod.entry = Some(FuncId(999));
    assert!(verify_spliced_boundaries(&mut bad_valid_mod, &[]).is_err());
    assert!(
        super::super::egraph_pass::converge_single_func(
            &zir,
            FuncId(0),
            &cfg_bad_ext,
            &unit.interner
        )
        .is_err()
    );
    assert!(egraph_pass_with_config(&zir, &unit.interner, &cfg_bad_ext).is_err());
    let mut cfg_bad_newton = EGraphPassConfig::default();
    cfg_bad_newton.newton.max_rounds = 0;
    assert!(
        super::super::egraph_pass::converge_single_func(
            &zir,
            FuncId(0),
            &cfg_bad_newton,
            &unit.interner
        )
        .is_err()
    );
    let mut cfg_preset_sorts = EGraphPassConfig::default();
    cfg_preset_sorts.converge.cert.var_sorts = vec![(0, zed_verify::egraph_verify::CertSort::Int)];
    assert!(
        super::super::egraph_pass::converge_single_func(
            &zir,
            FuncId(0),
            &cfg_preset_sorts,
            &unit.interner
        )
        .is_ok()
    );
}

#[test]
fn snapshot_boundaries_rejects_empty_results_without_panic() {
    let unit = crate::compile_source(
        "empty_res.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(2);\n",
        crate::CompileConfig::default(),
    )
    .expect("compile");
    let mut zir = unit.residual().expect("residual").residual_module.clone();
    if let Some(fdef) = zir.funcs.get(FuncId(0))
        && let Some(reg) = zir.regions.get_mut(fdef.body)
    {
        reg.results.clear();
    }
    assert!(snapshot_boundaries(&zir, &[(FuncId(0), empty_extracted_dag())]).is_err());
}

#[test]
fn dense_class_idx_and_invalid_root_cover_error_paths() {
    let mut eg = EGraph::default();
    assert!(build_egraph_cost_system(&mut eg, EClassId(99), &DefaultCostModel::default()).is_err());
    let cid = eg.add(ENode::Var(0)).expect("var");
    assert!(dense_class_idx(&eg, &[], cid).is_err());
    assert!(dense_class_idx(&eg, &[u32::MAX], cid).is_err());
    assert_eq!(dense_class_idx(&eg, &[3], cid).ok(), Some(3));
}
