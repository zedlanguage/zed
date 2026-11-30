//! Native Cranelift JIT test runner for inline `test { input -> expected }`
//! tables and zero-argument `test_*() -> bool` declarations (`zedc test`).

use std::fmt::Write as _;

use zed_codegen::{JitConfig, JitModule, rt_cmp};
use zed_intern::Interner;
use zed_rt::RtContext;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId};
use zed_syntax::format::format_expr;

use crate::pipeline::{CompileConfig, RunConfig, compile_source};
use crate::value_codec::format_word_surface;
use crate::{DriverError, check_zero_leaks, rt_err};

/// Outcome of executing a single Zed test case natively via Cranelift JIT.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestCaseOutcome {
    /// Human-readable test label (e.g. `double[0]` or `test_arith`).
    pub name: String,
    /// `true` iff the test case passed with zero heap leaks.
    pub passed: bool,
    /// Surface-formatted actual value produced by JIT execution.
    pub actual: String,
    /// Surface-formatted expected value.
    pub expected: String,
}

/// Summary returned by [`run_tests_source`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TestSuiteReport {
    /// Ordered per-case outcomes.
    pub cases: Vec<TestCaseOutcome>,
    /// Number of passing test cases.
    pub passed: usize,
    /// Number of failing test cases.
    pub failed: usize,
}

struct PlannedTest {
    label: String,
    actual_fn: String,
    expect_fn: String,
}

/// Compiles `source` and runs all inline `test { input -> expected }` rows and
/// zero-argument `test_*() -> bool` functions natively via Cranelift JIT.
pub fn run_tests_source(
    file_name: &str,
    source: &str,
    config: &RunConfig,
) -> Result<TestSuiteReport, DriverError> {
    let base = compile_source(file_name, source, CompileConfig::default())?;
    if base.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: base.diagnostics.error_count(),
            rendered: base.render_diagnostics(crate::DiagFormat::Plain),
        });
    }

    let (harness_src, planned) = build_test_harness(
        source,
        &base.staged.parsed.arena,
        &base.staged.parsed.top_decls,
        &base.interner,
    );
    if planned.is_empty() {
        return Ok(TestSuiteReport {
            cases: Vec::new(),
            passed: 0,
            failed: 0,
        });
    }

    let compiled = compile_source(file_name, &harness_src, CompileConfig::default())?;
    if compiled.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: compiled.diagnostics.error_count(),
            rendered: compiled.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    let res = compiled.residual().ok_or(DriverError::MissingEntry)?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: config.opt_level,
            enable_proof_opts: config.enable_proof_opts,
            atoms: compiled.atoms,
        },
    )?;

    execute_planned_tests(&jit, &compiled.interner, &planned, config.stack_limit)
}

fn build_test_harness(
    source: &str,
    ast: &AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
) -> (String, Vec<PlannedTest>) {
    let mut harness = String::from(source);
    if !harness.ends_with('\n') {
        harness.push('\n');
    }
    let mut planned = Vec::new();
    let mut idx = 0usize;

    for &raw_id in top_decls {
        if ast
            .decl_span(raw_id)
            .is_some_and(|sp| sp.start.as_usize() >= source.len())
        {
            continue;
        }
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = ast.decl(id) {
            id = *decl;
        }
        let Some(Decl::Function {
            name,
            params,
            tests,
            ..
        }) = ast.decl(id)
        else {
            continue;
        };
        let Some(fname) = interner.resolve(*name) else {
            continue;
        };
        if !tests.is_empty() {
            for (row_idx, case) in tests.iter().enumerate() {
                let call_args = format_test_args(ast, interner, case.input, params.len());
                let exp_text = format_expr(ast, interner, case.expected);
                let actual_fn = format!("__zed_test_actual_{idx}");
                let expect_fn = format!("__zed_test_expect_{idx}");
                let _ = writeln!(harness, "{actual_fn}() = {fname}({call_args});");
                let _ = writeln!(harness, "{expect_fn}() = {exp_text};");
                planned.push(PlannedTest {
                    label: format!("{fname}[{row_idx}]"),
                    actual_fn,
                    expect_fn,
                });
                idx += 1;
            }
        } else if params.is_empty() && fname.starts_with("test_") {
            let actual_fn = format!("__zed_test_actual_{idx}");
            let expect_fn = format!("__zed_test_expect_{idx}");
            let _ = writeln!(harness, "{actual_fn}() = {fname}();");
            let _ = writeln!(harness, "{expect_fn}() = true;");
            planned.push(PlannedTest {
                label: fname.to_owned(),
                actual_fn,
                expect_fn,
            });
            idx += 1;
        }
    }
    (harness, planned)
}

fn format_test_args(
    ast: &AstArena,
    interner: &Interner,
    input: ExprId,
    param_count: usize,
) -> String {
    if param_count == 0 {
        return String::new();
    }
    if param_count > 1
        && let Some(Expr::Tuple(items)) = ast.expr(input)
        && items.len() == param_count
    {
        return items
            .iter()
            .map(|&e| format_expr(ast, interner, e))
            .collect::<Vec<_>>()
            .join(", ");
    }
    format_expr(ast, interner, input)
}

fn execute_planned_tests(
    jit: &JitModule,
    interner: &Interner,
    planned: &[PlannedTest],
    stack_limit: u32,
) -> Result<TestSuiteReport, DriverError> {
    let mut cases = Vec::with_capacity(planned.len());
    let mut passed = 0usize;
    let mut failed = 0usize;

    for plan in planned {
        let actual_sym = interner
            .get(&plan.actual_fn)
            .ok_or(DriverError::MissingEntry)?;
        let expect_sym = interner
            .get(&plan.expect_fn)
            .ok_or(DriverError::MissingEntry)?;

        let mut rt = RtContext::new(stack_limit);
        let actual_w = jit.call_by_name(actual_sym, &mut rt, &[])?;
        let expect_w = jit.call_by_name(expect_sym, &mut rt, &[])?;
        let ok = rt_cmp::word_surface_eq(&rt, actual_w, expect_w);
        let actual_str = format_word_surface(&rt, actual_w, interner);
        let expect_str = format_word_surface(&rt, expect_w, interner);

        rt.heap.dec_rc(actual_w).map_err(rt_err)?;
        rt.heap.dec_rc(expect_w).map_err(rt_err)?;
        let _ = check_zero_leaks(&rt)?;

        if ok {
            passed += 1;
        } else {
            failed += 1;
        }
        cases.push(TestCaseOutcome {
            name: plan.label.clone(),
            passed: ok,
            actual: actual_str,
            expected: expect_str,
        });
    }

    Ok(TestSuiteReport {
        cases,
        passed,
        failed,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn execute_planned_tests_diagnoses_missing_and_invalid_entries() {
        let rep = run_tests_source(
            "smoke.zed",
            "inc(x: int) -> int = x + 1\ntest { 1 -> 2, 2 -> 9 }\n",
            &RunConfig::default(),
        )
        .unwrap();
        assert_eq!((rep.passed, rep.failed), (1, 1));

        let unit = compile_source(
            "unit.zed",
            "id(x: int) -> int = x;\nok() -> int = 1;\n",
            CompileConfig::default(),
        )
        .unwrap();
        let res = unit.residual().unwrap();
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )
        .unwrap();

        let missing_actual = [PlannedTest {
            label: "m1".to_owned(),
            actual_fn: "no_such_actual".to_owned(),
            expect_fn: "ok".to_owned(),
        }];
        assert!(execute_planned_tests(&jit, &unit.interner, &missing_actual, 64).is_err());

        let missing_expect = [PlannedTest {
            label: "m2".to_owned(),
            actual_fn: "ok".to_owned(),
            expect_fn: "no_such_expect".to_owned(),
        }];
        assert!(execute_planned_tests(&jit, &unit.interner, &missing_expect, 64).is_err());

        let bad_actual_arity = [PlannedTest {
            label: "m3".to_owned(),
            actual_fn: "id".to_owned(),
            expect_fn: "ok".to_owned(),
        }];
        assert!(execute_planned_tests(&jit, &unit.interner, &bad_actual_arity, 64).is_err());

        let bad_expect_arity = [PlannedTest {
            label: "m4".to_owned(),
            actual_fn: "ok".to_owned(),
            expect_fn: "id".to_owned(),
        }];
        assert!(execute_planned_tests(&jit, &unit.interner, &bad_expect_arity, 64).is_err());
    }
}
