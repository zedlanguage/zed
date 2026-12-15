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
                  acc(n: int[0..=16]) -> int = (loop i { initial .s: int = 0; while i < n; s' = s + i; }).s;\n\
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
