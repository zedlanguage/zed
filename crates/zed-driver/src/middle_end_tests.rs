//! Middle-end unit tests and negative controls on a real on-disk program:
//! a tampered rewrite, a structurally broken output, an invalid input, and a
//! tampered e-graph certificate must all fail the compile closed.

use super::*;
use zed_num::Int;
use zed_opt::egraph::zir_bridge::{ZirConvergeConfig, ZirConvergeResult, converge_zir_func};
use zed_zir::{ConstVal, FuncId, NodeKind, PrimOp, RegionId};

const HANDLE_TABLE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../zed/bootstrap_full/rt/retained_port/handle_table.zed"
);

/// Compiles with the middle end off, then drops the `ddg_ranks` table that
/// `attach_compiled_ddg_certs` derives after the middle end, so the residual
/// matches what the middle end sees inside the pipeline.
fn unoptimized() -> crate::CompiledUnit {
    let src = std::fs::read_to_string(HANDLE_TABLE).unwrap();
    let cfg = CompileConfig::at(MiddleEndLevel::Off);
    let mut unit = crate::compile_source_with_mode(
        "handle_table.zed",
        &src,
        cfg,
        zed_syntax::SyntaxMode::DotAssign,
    )
    .unwrap();
    assert!(!unit.has_errors());
    let res = unit.staged.residual.as_mut().unwrap();
    assert_eq!(unsupported_table(&res.residual_module), Some("ddg_ranks"));
    res.residual_module.ddg_ranks.clear();
    unit
}

fn residual_of(unit: &crate::CompiledUnit) -> ZirModule {
    unit.residual().unwrap().residual_module.clone()
}

fn broken(mut m: ZirModule) -> ZirModule {
    let f = m.funcs.get_mut(FuncId(0)).unwrap();
    f.body = RegionId(u32::MAX);
    m
}

/// Runs the real optimizer, then rewrites an integer constant the certificate
/// does not account for.
fn tamper_const(
    m: &ZirModule,
    i: &Interner,
    c: &PipelineOptConfig,
) -> Result<PipelineOptResult, OptError> {
    let mut out = optimize_module(m, i, c)?;
    let slot = out
        .module
        .consts
        .iter_enumerated_mut()
        .find_map(|(_, v)| matches!(v, ConstVal::Int(_)).then_some(v))
        .unwrap();
    *slot = ConstVal::Int(Int::from(987_654_321_i64));
    Ok(out)
}

/// Runs the real optimizer, then breaks the module structure.
fn tamper_structure(
    m: &ZirModule,
    i: &Interner,
    c: &PipelineOptConfig,
) -> Result<PipelineOptResult, OptError> {
    let mut out = optimize_module(m, i, c)?;
    out.module = broken(out.module);
    Ok(out)
}

fn first_converged(m: &ZirModule, i: &Interner) -> ZirConvergeResult {
    let cfg = ZirConvergeConfig::default();
    (0..m.funcs.len())
        .find_map(|idx| converge_zir_func(m, FuncId(idx as u32), &cfg, i).ok())
        .unwrap()
}

#[test]
fn release_replaces_residual_and_reports_counters() {
    let mut unit = unoptimized();
    let before = residual_of(&unit);
    let rep = run_middle_end(&mut unit.staged, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert!(rep.applied && rep.skipped.is_none());
    assert!(rep.law_rewrites > 0 && rep.cert_steps > 0 && rep.egraph_funcs > 0);
    assert_eq!(rep.nodes_before, before.nodes.len());
    let after = residual_of(&unit);
    assert_eq!(rep.nodes_after, after.nodes.len());
    assert_ne!(before, after);
    validate_module(&after).unwrap();
}

#[test]
fn debug_and_off_levels() {
    let unit = unoptimized();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();
    let (opt, dbg) = optimize_residual(&m, &unit.interner, MiddleEndLevel::Debug).unwrap();
    assert!(opt.is_some() && dbg.applied);
    assert_eq!(
        (dbg.fold_plans, dbg.egraph_funcs, dbg.egraph_merges),
        (0, 0, 0)
    );
    let (none, off) = optimize_residual(&m, &unit.interner, MiddleEndLevel::Off).unwrap();
    assert!(none.is_none());
    assert_eq!((off.applied, off.skipped), (false, Some("disabled")));
    assert_eq!(off.to_string().rsplit(' ').next(), Some("skipped=disabled"));
}

#[test]
fn unsupported_tables_and_missing_residual_skip() {
    let mut unit = unoptimized();
    let mut m = residual_of(&unit);
    assert_eq!(unsupported_table(&m), None);
    m.cryptosafe_funcs.push(FuncId(0));
    assert_eq!(unsupported_table(&m), Some("cryptosafe_funcs"));
    let (none, rep) = optimize_residual(&m, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert!(none.is_none() && !rep.applied);
    assert_eq!(rep.skipped, Some("cryptosafe_funcs"));
    unit.staged.residual = None;
    let rep = run_middle_end(&mut unit.staged, &unit.interner, MiddleEndLevel::Release).unwrap();
    assert_eq!(rep.skipped, Some("no residual module"));
}

#[test]
fn tampered_rewrite_fails_certificate_replay() {
    let unit = unoptimized();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();
    let lvl = MiddleEndLevel::Release;
    let err = optimize_residual_with(&m, &unit.interner, lvl, tamper_const).unwrap_err();
    assert!(
        err.to_string().contains("combined cert replay failed"),
        "{err}"
    );
}

#[test]
fn broken_output_and_input_fail_validation() {
    let unit = unoptimized();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();
    let lvl = MiddleEndLevel::Release;
    assert!(optimize_residual_with(&m, &unit.interner, lvl, tamper_structure).is_err());
    assert!(optimize_residual(&broken(m), &unit.interner, lvl).is_err());
}

#[test]
fn egraph_certificate_tamper_is_rejected() {
    let mut unit = unoptimized();
    run_middle_end(&mut unit.staged, &unit.interner, MiddleEndLevel::Release).unwrap();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();
    let mut cert = first_converged(&m, &unit.interner).cert;
    check_egraph_cert(&cert).unwrap();
    cert.cert_digest.0[0] ^= 1;
    let err = check_egraph_cert(&cert).unwrap_err();
    assert!(err.to_string().contains("e-graph pass failed"), "{err}");
}

#[test]
fn egraph_limits_skip_functions() {
    let unit = unoptimized();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();
    let eg = egraph_pass(&m, &unit.interner, &ZirConvergeConfig::default()).unwrap();
    assert!(
        eg.funcs > 0 && eg.funcs < m.funcs.len(),
        "{} of {}",
        eg.funcs,
        m.funcs.len()
    );
    let mut tiny = ZirConvergeConfig::default();
    tiny.limits.max_nodes = 1;
    tiny.limits.max_classes = 1;
    let tiny_eg = egraph_pass(&m, &unit.interner, &tiny).unwrap();
    assert!(
        tiny_eg.funcs < eg.funcs,
        "{} >= {}",
        tiny_eg.funcs,
        eg.funcs
    );
}

/// Corpus `#27` parent-chain walks: re-planning marks a multi-use value
/// `Unique` here unless the middle end downgrades it.
const PARENT_CHAIN: [&str; 2] = [
    "{ local p = up(par, v); if p == v { v } else { walk(par, p) } }",
    "loop { initial cur = v; p = up(par, cur); cur' = p; until cur' == cur; }.cur",
];

#[test]
fn release_output_has_no_multi_use_unique_values() {
    let mut cases: Vec<(String, zed_syntax::SyntaxMode)> = PARENT_CHAIN
        .iter()
        .map(|body| {
            (
                format!(
                    "up(par: Vec(int), v: int) -> int = par[v] else #outOfBounds -> v;\n\
                     walk(par: Vec(int), v: int) -> int = {body};\n\
                     main() -> int = walk([0, 0, 1, 2, 1, 5, 5, 6, 7], 3);\n"
                ),
                zed_syntax::SyntaxMode::Legacy,
            )
        })
        .collect();
    cases.push((
        std::fs::read_to_string(HANDLE_TABLE).unwrap(),
        zed_syntax::SyntaxMode::DotAssign,
    ));
    for (idx, (src, mode)) in cases.iter().enumerate() {
        let tag = format!("case{idx}.zed");
        let unit =
            crate::compile_source_with_mode(&tag, src, CompileConfig::default(), *mode).unwrap();
        assert!(unit.middle_end.unwrap().applied, "{tag}");
        let mut m = residual_of(&unit);
        m.ddg_ranks.clear();
        let multi = zed_verify::find_multi_use_unique_values(&m);
        assert!(multi.is_empty(), "{tag}: {multi:?}");
    }
}

#[test]
fn rewrites_sums_laws_and_fusions() {
    let report = MiddleEndReport {
        law_rewrites: 3,
        fusions: 2,
        ..MiddleEndReport::default()
    };
    assert_eq!(report.rewrites(), 5);
    assert_eq!(MiddleEndLevel::default(), MiddleEndLevel::Release);
    assert_eq!(CompileConfig::default().middle_end, MiddleEndLevel::Release);
    assert!(!report.to_string().contains("skipped="));
}

#[test]
fn empty_cert_rejects_swapped_exported_function_bodies() {
    fn find_pair(m: &ZirModule, i: &Interner) -> (FuncId, FuncId) {
        let red = m
            .funcs
            .iter_enumerated()
            .find(|(_, f)| i.resolve(f.name) == Some("red"))
            .map(|(id, _)| id)
            .unwrap();
        let blue = m
            .funcs
            .iter_enumerated()
            .find(|(_, f)| i.resolve(f.name) == Some("blue"))
            .map(|(id, _)| id)
            .unwrap();
        (red, blue)
    }

    let src = "red() -> int = 11;\nblue() -> int = 22;\nmain() -> int = 0;\n";
    let unit =
        crate::compile_source("swap.zed", src, CompileConfig::at(MiddleEndLevel::Off)).unwrap();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();

    // Swapping exported bodies must fail closed even when the rewrite certificate is empty.
    let err = optimize_residual_with(&m, &unit.interner, MiddleEndLevel::Release, |m, i, c| {
        let mut out = optimize_module(m, i, c)?;
        assert!(out.cert.steps.is_empty(), "expected empty cert");
        let (red_id, blue_id) = find_pair(&out.module, i);
        let rb = out.module.funcs.get(red_id).unwrap().body;
        let bb = out.module.funcs.get(blue_id).unwrap().body;
        out.module.funcs.get_mut(red_id).unwrap().body = bb;
        out.module.funcs.get_mut(blue_id).unwrap().body = rb;
        Ok(out)
    })
    .unwrap_err();
    assert!(
        err.to_string().contains("combined cert replay failed"),
        "expected export-binding failure, got: {err}"
    );

    // Swapping exported names must also fail closed.
    let err_name =
        optimize_residual_with(&m, &unit.interner, MiddleEndLevel::Release, |m, i, c| {
            let mut out = optimize_module(m, i, c)?;
            let (red_id, blue_id) = find_pair(&out.module, i);
            let rn = out.module.funcs.get(red_id).unwrap().name;
            let bn = out.module.funcs.get(blue_id).unwrap().name;
            out.module.funcs.get_mut(red_id).unwrap().name = bn;
            out.module.funcs.get_mut(blue_id).unwrap().name = rn;
            Ok(out)
        })
        .unwrap_err();
    assert!(
        err_name.to_string().contains("combined cert replay failed"),
        "expected export-name failure, got: {err_name}"
    );
}

#[test]
fn release_egraph_applies_replacement_and_fails_closed_on_cert_error() {
    let src = "f(x: int) -> int = x - x;\nmain() -> int = f(42);\n";
    let unit = crate::compile_source(
        "eg_sub.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
    )
    .unwrap();
    assert!(!unit.has_errors());
    let rep = unit.middle_end.unwrap();
    assert!(rep.applied, "{rep}");
    assert!(rep.egraph_funcs >= 1, "expected egraph_funcs >= 1: {rep}");
    assert!(rep.egraph_merges >= 1, "expected egraph_merges >= 1: {rep}");

    // Verify `f` in the ACTUAL emitted residual ZIR has eliminated `Sub` -> `Const(0)`.
    let res_mod = residual_of(&unit);
    let f_def = res_mod
        .funcs
        .iter_enumerated()
        .find(|(_, f)| unit.interner.resolve(f.name) == Some("f"))
        .map(|(_, f)| f)
        .expect("f present in residual module");
    let body = res_mod.regions.get(f_def.body).unwrap();
    let has_sub = body.nodes.iter().any(|&nid| {
        res_mod
            .nodes
            .get(nid)
            .is_some_and(|n| matches!(n.kind, NodeKind::Prim(PrimOp::Sub)))
    });
    let has_zero = body.nodes.iter().any(|&nid| {
        res_mod.nodes.get(nid).is_some_and(|n| {
            matches!(
                n.kind,
                NodeKind::Const(cid)
                    if matches!(res_mod.consts.get(cid), Some(ConstVal::Int(v)) if *v == Int::zero())
            )
        })
    });
    assert!(
        !has_sub && has_zero,
        "expected e-graph replacement to replace x - x with Const(0): has_sub={has_sub}, has_zero={has_zero}"
    );
    let jit = crate::run_jit(&unit, &crate::RunConfig::default(), None).unwrap();
    assert_eq!(jit.canonical, "int:0");

    // Negative control: forced proof-emission failure (`CertEmit(LimitExceeded)`) MUST fail closed!
    let unopt =
        crate::compile_source("eg_neg.zed", src, CompileConfig::at(MiddleEndLevel::Off)).unwrap();
    let m = residual_of(&unopt);
    let mut bad_cfg = ZirConvergeConfig::default();
    bad_cfg.cert.max_terms = 0;
    let err = egraph_pass(&m, &unopt.interner, &bad_cfg).unwrap_err();
    assert!(
        err.to_string().contains("e-graph pass failed"),
        "expected fail-closed CertEmit error, got: {err}"
    );
}

#[test]
fn middle_end_propagates_optimizer_and_invalid_residual_errors() {
    let src = "main() -> int = 1 + 2;\n";
    let mut unit =
        crate::compile_source("err_prop.zed", src, CompileConfig::at(MiddleEndLevel::Off)).unwrap();
    let mut m = residual_of(&unit);
    m.ddg_ranks.clear();

    // Optimizer returning Err propagates cleanly through `optimize_residual_with`.
    let opt_err = optimize_residual_with(&m, &unit.interner, MiddleEndLevel::Release, |m, _, _| {
        let mut bad = m.clone();
        bad.entry = Some(FuncId(99));
        Err(zed_opt::OptError::InvalidZir(
            zed_zir::validate_module(&bad).unwrap_err(),
        ))
    })
    .unwrap_err();
    assert!(matches!(opt_err, DriverError::Opt(_)), "{opt_err}");

    // Corrupted residual entry propagates cleanly through `run_middle_end`.
    if let Some(res) = unit.staged.residual.as_mut() {
        res.residual_module.ddg_ranks.clear();
        res.residual_module.entry = Some(FuncId(99));
    }
    let run_err =
        run_middle_end(&mut unit.staged, &unit.interner, MiddleEndLevel::Release).unwrap_err();
    assert!(matches!(run_err, DriverError::Opt(_)), "{run_err}");
}

#[test]
fn newton_cost_and_cryptosafe_modes_in_egraph_pass() {
    use zed_opt::egraph::{
        DefaultCostModel, EAcOp, EGraph, ENode, EUnaryOp, MergeReason, RewriteSafety,
    };
    use zed_opt::newton_fix::NewtonConfig;
    use zed_span::Span;
    use zed_zir::{EdgeFact, ModuleBuilder, ParamSpec, ZirType};

    let mut eg = EGraph::new();
    let x = eg.add_secret(ENode::Var(0)).unwrap();
    let w = eg.add(ENode::Unary(EUnaryOp::Wipe, x)).unwrap();
    let _ = eg.rebuild().unwrap();
    let (cost, sccs) = egraph_pass::solve_egraph_newton_costs(
        &mut eg,
        w,
        &DefaultCostModel::default(),
        NewtonConfig::default(),
    )
    .unwrap();
    assert_eq!(cost, 3);
    assert!(sccs >= 2);

    let zero = eg.add(ENode::ConstInt(Int::zero())).unwrap();
    let sum = eg.add(ENode::AcMulti(EAcOp::Add, vec![x, zero])).unwrap();
    let _ = eg
        .union(
            sum,
            x,
            MergeReason::Explicit {
                rule_id: 1,
                safety: RewriteSafety::SecretSafe,
            },
        )
        .unwrap();
    let _ = eg.rebuild().unwrap();
    let (c_newton, _) = egraph_pass::solve_egraph_newton_costs(
        &mut eg,
        sum,
        &DefaultCostModel::default(),
        NewtonConfig::default(),
    )
    .unwrap();
    let (c_knuth, _) = egraph_pass::solve_egraph_newton_costs(
        &mut eg,
        sum,
        &DefaultCostModel::default(),
        NewtonConfig {
            max_rounds: 1,
            max_scc_dim: 1,
        },
    )
    .unwrap();
    assert_eq!(c_newton, c_knuth);

    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let (fid, rid, ps) = b
        .begin_function(
            interner.intern("cs_mul_zero"),
            &[ParamSpec::new(f_int.clone())],
            true,
            sp,
        )
        .unwrap();
    b.set_entry(fid);
    let (_, z) = b
        .emit_const(rid, ConstVal::Int(Int::zero()), f_int.clone(), sp)
        .unwrap();
    let (_, prod) = b
        .emit_prim(rid, PrimOp::Mul, &[ps[0], z], f_int, sp)
        .unwrap();
    b.set_region_results(rid, &[prod]).unwrap();
    b.record_cryptosafe(fid);
    let module = b.finish();

    let skip_cfg = EGraphPassConfig {
        skip_cryptosafe: true,
        ..EGraphPassConfig::default()
    };
    let skipped = egraph_pass_with_config(&module, &interner, &skip_cfg).unwrap();
    assert_eq!(skipped.cryptosafe_skipped, 1);
    assert_eq!(skipped.funcs, 0);
    assert!(skipped.module.is_none());

    let run_cfg = EGraphPassConfig {
        use_dag_aware_extract: false,
        run_newton_cost_check: false,
        ..EGraphPassConfig::default()
    };
    let checked = egraph_pass_with_config(&module, &interner, &run_cfg).unwrap();
    assert_eq!(checked.funcs, 1);
    assert_eq!(checked.merges, 0);
    assert_eq!(checked.certs.len(), 1);
    assert!(checked.certs[0].is_cryptosafe);
    assert!(checked.certs[0].verify_report.root_is_secret);
}

#[test]
fn middle_end_and_ddg_and_validate_helper_propagate_errors_and_vector_par_replans() {
    let mut unit = unoptimized();
    let mut bad_mod = broken(residual_of(&unit));
    assert!(validate_and_plan_rc(&mut bad_mod).is_err());

    // `run_middle_end_and_ddg` propagates `run_middle_end_with_certs` error on corrupted residual.
    if let Some(res) = unit.staged.residual.as_mut() {
        res.residual_module.entry = Some(FuncId(99));
    }
    let empty_diags = zed_diag::DiagBag::new();
    assert!(
        run_middle_end_and_ddg(
            &mut unit.staged,
            &empty_diags,
            &unit.interner,
            MiddleEndLevel::Release
        )
        .is_err()
    );

    // `run_middle_end_and_ddg` propagates `attach_compiled_ddg_certs` error on corrupted elaborated.
    let mut unit_elab_bad = unoptimized();
    if let Some(elab) = unit_elab_bad.staged.elaborated.as_mut() {
        elab.module.entry = Some(FuncId(99));
    }
    assert!(
        run_middle_end_and_ddg(
            &mut unit_elab_bad.staged,
            &empty_diags,
            &unit_elab_bad.interner,
            MiddleEndLevel::Off,
        )
        .is_err()
    );

    // Invalid attached `StreamPlan` propagates fail-closed through `run_stream_fuse_pass` (L429).
    let simple = crate::compile_source(
        "stream_err.zed",
        "main() -> int = 1 + 2;\n",
        CompileConfig::at(MiddleEndLevel::Off),
    )
    .unwrap();
    let mut bad_stream = residual_of(&simple);
    bad_stream.ddg_ranks.clear();
    bad_stream.stream_plans.push(zed_zir::StreamPlan {
        stages: Vec::new(),
        outputs: vec![zed_zir::StreamStageId(99)],
    });
    assert!(optimize_residual(&bad_stream, &simple.interner, MiddleEndLevel::Release).is_err());

    // Directly exercise both Ok and Err paths of `validate_and_plan_rc`.
    let mut ok_mod = residual_of(&simple);
    assert!(validate_and_plan_rc(&mut ok_mod).is_ok());
    let mut err_mod = broken(residual_of(&simple));
    assert!(validate_and_plan_rc(&mut err_mod).is_err());

    // Unsupported-table + `ad_sites` path propagates `validate_and_plan_rc` failure (L367).
    let mut bad_ad_mod = residual_of(&simple);
    bad_ad_mod.ad_sites.push(zed_zir::ZirAdSite {
        func: FuncId(0),
        primal_func: FuncId(0),
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: false,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    bad_ad_mod.entry = Some(FuncId(99));
    assert!(optimize_residual(&bad_ad_mod, &simple.interner, MiddleEndLevel::Release).is_err());

    // Exercise `vector_par_pass::run_vector_par_passes` promotion error / RC re-plan path via
    // heavy ParBool inside `optimize_residual`.
    let mut interner = Interner::new();
    let sp = zed_span::Span::synthetic();
    let f_int = zed_zir::EdgeFact::typed(zed_zir::ZirType::Int);
    let f_bool = zed_zir::EdgeFact::typed(zed_zir::ZirType::Bool);
    let mut pb = zed_zir::ModuleBuilder::new();
    let (fid, rid, ps) = pb
        .begin_function(
            interner.intern("heavy_pb"),
            &[zed_zir::ParamSpec::new(f_int.clone())],
            true,
            sp,
        )
        .unwrap();
    pb.set_entry(fid);
    let mut branches = Vec::new();
    for _ in 0..2 {
        let (arid, bp) = pb
            .create_region(
                zed_zir::RegionKind::ParBoolBranch,
                &[zed_zir::ParamSpec::new(f_int.clone())],
            )
            .unwrap();
        let mut acc = bp[0];
        for _ in 0..200 {
            let (_, nxt) = pb
                .emit_prim(arid, PrimOp::Mul, &[acc, bp[0]], f_int.clone(), sp)
                .unwrap();
            acc = nxt;
        }
        let (_, z) = pb
            .emit_const(arid, ConstVal::Int(Int::zero()), f_int.clone(), sp)
            .unwrap();
        let (_, cmp) = pb
            .emit_prim(arid, PrimOp::Gt, &[acc, z], f_bool.clone(), sp)
            .unwrap();
        pb.set_region_results(arid, &[cmp]).unwrap();
        branches.push(arid);
    }
    let (_, pb_out) = pb
        .emit_par_bool(
            rid,
            zed_zir::ParBoolOp::Or,
            false,
            &[ps[0]],
            &branches,
            f_bool,
            sp,
        )
        .unwrap();
    pb.set_region_results(rid, &[pb_out]).unwrap();
    let pb_mod = pb.finish();
    let _ = optimize_residual(&pb_mod, &interner, MiddleEndLevel::Release);
}
