//! Unit tests covering error propagation and formatting `?` paths in `guard.rs`.

use std::fmt::{self, Write};

use zed_intern::Interner;
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

use super::*;
use crate::{CompileConfig, MiddleEndLevel, SyntaxMode, compile_source_with_mode};

struct FailWriter(usize);

impl Write for FailWriter {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        if self.0 == 0 {
            Err(fmt::Error)
        } else {
            self.0 -= 1;
            Ok(())
        }
    }
}

#[test]
fn middle_end_report_display_propagates_all_write_errors() {
    let mut rep = MiddleEndReport {
        applied: true,
        strategy_digest: [0xAB; 32],
        ..MiddleEndReport::default()
    };
    for skipped in [None, Some("cryptosafe_funcs")] {
        rep.skipped = skipped;
        let mut saw_err = false;
        let mut saw_ok = false;
        for budget in 0..160 {
            match fmt::write(&mut FailWriter(budget), format_args!("{rep}")) {
                Ok(()) => saw_ok = true,
                Err(_) => saw_err = true,
            }
        }
        assert!(saw_err && saw_ok);
    }
}

#[test]
fn guard_reactive_stream_and_rec_dp_ddg_paths_covered() {
    // 1. Invalid module hits `?` error path in `run_reactive_and_stream_passes`.
    let mut bad = ZirModule {
        entry: Some(FuncId(99)),
        ..ZirModule::default()
    };
    let mut rc = ModuleRcPlan::default();
    let interner = Interner::new();
    let mut rep = MiddleEndReport::default();
    assert!(run_reactive_and_stream_passes(&mut bad, &mut rc, &interner, &mut rep).is_err());

    // 2. Recursive DP + loop with pre-populated DDG ranks hits `emit_module_ddg_ranks` in `run_rec_dp_pass`.
    let dp_src = "fib(n: int) -> int = if n <= 1 { n } else { fib(n - 1) + fib(n - 2) };\n\
                  acc(n: int[0..=16]) -> int = (loop i { initial .s: int = 0;\n\
                  while i < n; s' = s + i; }).s;\n\
                  main() -> int = fib(10) + acc(8);\n";
    let dp_unit = compile_source_with_mode(
        "guard_dp_ddg.zed",
        dp_src,
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )
    .expect("compile dp_src");
    let mut dp_mod = dp_unit
        .residual()
        .expect("dp residual")
        .residual_module
        .clone();
    let _ = crate::ddg_emit::emit_module_ddg_ranks(&mut dp_mod, &dp_unit.interner).expect("ddg");
    let mut dp_rc = ModuleRcPlan::default();
    let mut dp_rep = MiddleEndReport::default();
    run_rec_dp_pass(
        &mut dp_mod,
        &mut dp_rc,
        &dp_unit.interner,
        true,
        &mut dp_rep,
    )
    .expect("rec_dp with ddg");
    assert!(dp_rep.rec_dp_lowered >= 1);
}

#[test]
fn guard_all_funcs_cryptosafe_and_ad_opt_cryptosafe_skip() {
    let unit = compile_source_with_mode(
        "guard_cs.zed",
        "f(x: int) -> int = x + 1;\nmain() -> int = f(2);\n",
        CompileConfig::at(MiddleEndLevel::Off),
        SyntaxMode::DotAssign,
    )
    .expect("compile");
    let mut m = unit.residual().expect("res").residual_module.clone();
    assert!(!all_funcs_cryptosafe(&m));
    // Reversed + duplicate + out-of-range FuncIds exercise the non-identity scan branch.
    m.cryptosafe_funcs = vec![
        zed_zir::FuncId(99),
        zed_zir::FuncId(1),
        zed_zir::FuncId(1),
        zed_zir::FuncId(0),
    ];
    assert!(all_funcs_cryptosafe(&m));
    let mut rep = MiddleEndReport::default();
    m.ad_sites.push(zed_zir::ZirAdSite {
        func: zed_zir::FuncId(0),
        primal_func: zed_zir::FuncId(0),
        kind: zed_zir::ZirAdKind::Jvp,
        axis: 0,
        use_reals: true,
        kinks_zero: false,
        checkpoints: None,
        steps: None,
        lowered: true,
    });
    assert!(run_ad_opt_pass(&m, &mut rep).expect("ad skip").is_none());

    // Exercise optimize_and_check error propagation on bad input and failing optimizer.
    let mut bad_in = m.clone();
    bad_in.funcs.get_mut(zed_zir::FuncId(0)).expect("f0").body = zed_zir::RegionId(u32::MAX);
    let cfg = zed_opt::PipelineOptConfig::default();
    assert!(
        optimize_and_check(
            &bad_in,
            &unit.interner,
            &cfg,
            zed_opt::optimize_module,
            &mut rep
        )
        .is_err()
    );
    let mut ok_m = unit.residual().expect("res").residual_module.clone();
    ok_m.ddg_ranks.clear();
    fn fail_opt(
        m: &zed_zir::ZirModule,
        _: &Interner,
        _: &zed_opt::PipelineOptConfig,
    ) -> Result<zed_opt::PipelineOptResult, zed_opt::OptError> {
        let mut bad = m.clone();
        if let Some(f) = bad.funcs.get_mut(zed_zir::FuncId(0)) {
            f.body = zed_zir::RegionId(u32::MAX);
        }
        Err(zed_opt::OptError::from(
            zed_zir::validate_module(&bad).expect_err("bad"),
        ))
    }
    assert!(optimize_and_check(&ok_m, &unit.interner, &cfg, fail_opt, &mut rep).is_err());
    let mut bad_rc = ModuleRcPlan::default();
    assert!(reemit_ddg_and_rc(&mut bad_in, &mut bad_rc, &unit.interner, false).is_err());
    assert!(reemit_ddg_and_rc(&mut bad_in, &mut bad_rc, &unit.interner, true).is_err());
}

#[test]
fn guard_fuel_gates_loop_nest_and_propagates_errors() {
    let src = "@fuel(3)\nfuel_loop3(n: int) -> int | #fuelExhausted = loop t { while t < n; initial .s = 0; s' = s + t + 1; }.s;\nmain() -> int = fuel_loop3(5) else #fuelExhausted -> 70;\n";
    let unit = crate::compile_source("guard_fuel_gate", src, crate::CompileConfig::default())
        .expect("compile");
    assert!(!unit.has_errors());
    let mut m_allow_false = unit.elaborated().expect("elab").module.clone();
    let mut rc = unit.elaborated().expect("elab").rc_plan.clone();
    let mut rep = MiddleEndReport::default();
    let nodes_before = m_allow_false.nodes.len();
    run_wave_o8_fusion_and_loop_nests(
        &mut m_allow_false,
        &mut rc,
        &unit.interner,
        false,
        false,
        false,
        &mut rep,
    )
    .expect("allow=false ok");
    assert_eq!(rep.nested_reductions_hoisted, 0);
    assert!(m_allow_false.nodes.len() <= nodes_before + 32);

    // Hit L267 (reemit_ddg_and_replan_rc error inside run_wave_o8_fusion_and_loop_nests)
    let mut bad = m_allow_false.clone();
    if let Some(f) = bad.funcs.get_mut(zed_zir::FuncId(0)) {
        f.body = zed_zir::RegionId(u32::MAX);
    }
    assert!(
        run_wave_o8_fusion_and_loop_nests(
            &mut bad,
            &mut rc,
            &unit.interner,
            false,
            false,
            true,
            &mut rep,
        )
        .is_err()
    );

    // Hit L141 (run_stream_fuse_pass error propagation inside run_reactive_and_stream_passes)
    let mut bad_stream = zed_zir::ZirModule::new();
    bad_stream.stream_plans.push(zed_zir::StreamPlan {
        stages: Vec::new(),
        outputs: vec![zed_zir::StreamStageId(0)],
    });
    assert!(
        run_reactive_and_stream_passes(&mut bad_stream, &mut rc, &unit.interner, &mut rep).is_err()
    );
}
