//! Native Cranelift JIT test runner for inline `test { input -> expected }`
//! tables and zero-argument `test_*() -> bool` declarations (`zedc test`).

use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use zed_codegen::{JitConfig, JitModule};
use zed_intern::{Interner, SymId};
use zed_rt::RtContext;
use zed_syntax::ast::{AstArena, Decl, Expr, ExprId};
use zed_syntax::{SyntaxMode, format_expr_with_mode};

use crate::pipeline::{CompileConfig, RunConfig, compile_source_with_mode};
use crate::unit_link::{compile_workspace_file, compile_workspace_with_overlays_opts};
use crate::value_codec::surface_eq_and_format_owned;
use crate::workspace_fs::{discover_package_root, source_has_imports};
use crate::workspace_loader::PackageConfig;
use crate::{DriverError, check_zero_leaks, io_err, rt_err};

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

/// Compiles `path` (automatically using multi-unit workspace linking when
/// `path` belongs to a `zed.manifest` package or contains `import`s) and runs
/// all inline `test { ... }` tables (on functions and methods) and `test_*`
/// functions natively via Cranelift JIT.
pub fn run_tests_file(path: &Path, config: &RunConfig) -> Result<TestSuiteReport, DriverError> {
    run_tests_file_with_mode(path, config, SyntaxMode::DotAssign)
}

/// Like [`run_tests_file`], parsing under an explicit [`SyntaxMode`].
pub fn run_tests_file_with_mode(
    path: &Path,
    config: &RunConfig,
    mode: SyntaxMode,
) -> Result<TestSuiteReport, DriverError> {
    let source = fs::read_to_string(path).map_err(io_err)?;
    let label = path.display().to_string();
    if discover_package_root(path).is_none() && !source_has_imports(&source) {
        return run_tests_source_with_mode(&label, &source, config, mode);
    }
    let pkg_cfg = PackageConfig {
        syntax_mode: mode,
        ..PackageConfig::default()
    };
    let ws = compile_workspace_file(path, pkg_cfg)?;
    let _ = ws.require_compiled()?;
    let Some(loaded) = ws.workspace.as_ref() else {
        return Err(DriverError::MissingEntry);
    };
    let effective_mode = loaded.syntax_mode;
    let entry_u = &loaded.units[loaded.entry_unit.index()];
    let (harness_src, planned) = build_test_harness(
        &entry_u.source,
        &entry_u.parsed.arena,
        &entry_u.parsed.top_decls,
        &loaded.interner,
        effective_mode,
    );
    if planned.is_empty() {
        return Ok(TestSuiteReport {
            cases: Vec::new(),
            passed: 0,
            failed: 0,
        });
    }
    let canon = fs::canonicalize(path).map_err(io_err)?;
    let mut overlays = BTreeMap::new();
    overlays.insert(canon, harness_src);
    let harness_pkg = PackageConfig {
        syntax_mode: effective_mode,
        ..PackageConfig::default()
    };
    let (ws_harness, _) = compile_workspace_with_overlays_opts(path, harness_pkg, &overlays, true)?;
    run_compiled_planned(ws_harness.require_compiled()?, &planned, config)
}

/// Compiles `source` and runs all inline `test { input -> expected }` rows (on
/// functions and methods) and zero-argument `test_*() -> bool` functions
/// natively via Cranelift JIT.
pub fn run_tests_source(
    file_name: &str,
    source: &str,
    config: &RunConfig,
) -> Result<TestSuiteReport, DriverError> {
    run_tests_source_with_mode(file_name, source, config, SyntaxMode::DotAssign)
}

/// Like [`run_tests_source`], parsing under an explicit [`SyntaxMode`].
pub fn run_tests_source_with_mode(
    file_name: &str,
    source: &str,
    config: &RunConfig,
    mode: SyntaxMode,
) -> Result<TestSuiteReport, DriverError> {
    let base = compile_source_with_mode(file_name, source, CompileConfig::default(), mode)?;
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
        mode,
    );
    if planned.is_empty() {
        return Ok(TestSuiteReport {
            cases: Vec::new(),
            passed: 0,
            failed: 0,
        });
    }
    let compiled =
        compile_source_with_mode(file_name, &harness_src, CompileConfig::default(), mode)?;
    if compiled.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: compiled.diagnostics.error_count(),
            rendered: compiled.render_diagnostics(crate::DiagFormat::Plain),
        });
    }
    run_compiled_planned(&compiled, &planned, config)
}

fn run_compiled_planned(
    compiled: &crate::pipeline::CompiledUnit,
    planned: &[PlannedTest],
    config: &RunConfig,
) -> Result<TestSuiteReport, DriverError> {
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
    execute_planned_tests(&jit, &compiled.interner, planned, config.stack_limit)
}

fn build_test_harness(
    source: &str,
    ast: &AstArena,
    top_decls: &[zed_syntax::ast::DeclId],
    interner: &Interner,
    mode: SyntaxMode,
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
        append_decl_tests(
            ast,
            id,
            interner,
            mode,
            &mut harness,
            &mut planned,
            &mut idx,
        );
    }
    (harness, planned)
}

fn append_decl_tests(
    ast: &AstArena,
    id: zed_syntax::ast::DeclId,
    interner: &Interner,
    mode: SyntaxMode,
    harness: &mut String,
    planned: &mut Vec<PlannedTest>,
    idx: &mut usize,
) {
    match ast.decl(id) {
        Some(Decl::Function {
            name,
            params,
            tests,
            ..
        }) => {
            let Some(fname) = interner.resolve(*name) else {
                return;
            };
            if !tests.is_empty() {
                for (row_idx, case) in tests.iter().enumerate() {
                    let call_args = format_test_args(ast, interner, case.input, params.len(), mode);
                    let exp_text = format_expr_with_mode(ast, interner, case.expected, mode);
                    let (actual_fn, expect_fn) = next_fresh_test_pair(interner, idx);
                    let _ = writeln!(harness, "{actual_fn}() = {fname}({call_args});");
                    let _ = writeln!(harness, "{expect_fn}() = {exp_text};");
                    planned.push(PlannedTest {
                        label: format!("{fname}[{row_idx}]"),
                        actual_fn,
                        expect_fn,
                    });
                }
            } else if params.is_empty() && fname.starts_with("test_") {
                let (actual_fn, expect_fn) = next_fresh_test_pair(interner, idx);
                let _ = writeln!(harness, "{actual_fn}() = {fname}();");
                let _ = writeln!(harness, "{expect_fn}() = true;");
                planned.push(PlannedTest {
                    label: fname.to_owned(),
                    actual_fn,
                    expect_fn,
                });
            }
        }
        Some(Decl::Method {
            receiver,
            name,
            params,
            tests,
            ..
        }) if !tests.is_empty() => {
            let (Some(rname), Some(mname)) = (interner.resolve(*receiver), interner.resolve(*name))
            else {
                return;
            };
            for (row_idx, case) in tests.iter().enumerate() {
                let call_expr =
                    format_method_test_call(ast, interner, mname, case.input, params.len(), mode);
                let exp_text = format_expr_with_mode(ast, interner, case.expected, mode);
                let (actual_fn, expect_fn) = next_fresh_test_pair(interner, idx);
                let _ = writeln!(harness, "{actual_fn}() = {call_expr};");
                let _ = writeln!(harness, "{expect_fn}() = {exp_text};");
                planned.push(PlannedTest {
                    label: format!("{rname}.{mname}[{row_idx}]"),
                    actual_fn,
                    expect_fn,
                });
            }
        }
        _ => {}
    }
}

fn next_fresh_test_pair(interner: &Interner, idx: &mut usize) -> (String, String) {
    loop {
        let cur = *idx;
        *idx = cur.saturating_add(1);
        let actual_fn = format!("__zed_test_actual_{cur}");
        let expect_fn = format!("__zed_test_expect_{cur}");
        if interner.get(&actual_fn).is_none() && interner.get(&expect_fn).is_none() {
            return (actual_fn, expect_fn);
        }
    }
}

fn format_method_test_call(
    ast: &AstArena,
    interner: &Interner,
    mname: &str,
    input: ExprId,
    extra_param_count: usize,
    mode: SyntaxMode,
) -> String {
    if extra_param_count == 0 {
        let recv = format_expr_with_mode(ast, interner, input, mode);
        return format!("({recv}).{mname}()");
    }
    if let Some(Expr::Tuple(items)) = ast.expr(input)
        && items.len() == extra_param_count + 1
    {
        let recv = format_expr_with_mode(ast, interner, items[0], mode);
        let rest = items[1..]
            .iter()
            .map(|&e| format_expr_with_mode(ast, interner, e, mode))
            .collect::<Vec<_>>()
            .join(", ");
        return format!("({recv}).{mname}({rest})");
    }
    let recv = format_expr_with_mode(ast, interner, input, mode);
    format!("({recv}).{mname}()")
}

fn format_test_args(
    ast: &AstArena,
    interner: &Interner,
    input: ExprId,
    param_count: usize,
    mode: SyntaxMode,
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
            .map(|&e| format_expr_with_mode(ast, interner, e, mode))
            .collect::<Vec<_>>()
            .join(", ");
    }
    format_expr_with_mode(ast, interner, input, mode)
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
        let (ok, actual_str, expect_str) =
            run_planned_case(jit, actual_sym, expect_sym, interner, &mut rt)?;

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

fn run_planned_case(
    jit: &JitModule,
    actual_sym: SymId,
    expect_sym: SymId,
    interner: &Interner,
    rt: &mut RtContext,
) -> Result<(bool, String, String), DriverError> {
    let actual_w = jit.call_by_name_owned(actual_sym, rt, &[])?;
    let expect_w = match jit.call_by_name_owned(expect_sym, rt, &[]) {
        Ok(w) => w,
        Err(err) => {
            let _ = rt.heap.release(actual_w);
            return Err(err.into());
        }
    };
    let out = surface_eq_and_format_owned(rt, &actual_w, &expect_w, interner);
    rt.heap.release(actual_w).map_err(rt_err)?;
    rt.heap.release(expect_w).map_err(rt_err)?;
    let _ = check_zero_leaks(rt)?;
    Ok(out)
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

        let unit = compile_source_with_mode(
            "unit.zed",
            "id(x: int) -> int = x;\nok() -> int = 1;\nheap_ok() -> (int, int) = (1, 2);\n",
            CompileConfig::default(),
            SyntaxMode::Legacy,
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

        for (label, actual_fn, expect_fn) in [
            ("m1", "no_such_actual", "ok"),
            ("m2", "ok", "no_such_expect"),
            ("m3", "id", "ok"),
            ("m4", "ok", "id"),
        ] {
            let plan = [PlannedTest {
                label: label.to_owned(),
                actual_fn: actual_fn.to_owned(),
                expect_fn: expect_fn.to_owned(),
            }];
            assert!(execute_planned_tests(&jit, &unit.interner, &plan, 64).is_err());
        }

        // Regression: error evaluating `expect_sym` releases heap-allocated `actual_w` cleanly.
        let heap_sym = unit.interner.get("heap_ok").unwrap();
        let id_sym = unit.interner.get("id").unwrap();
        let mut leak_rt = RtContext::new(64);
        assert!(run_planned_case(&jit, heap_sym, id_sym, &unit.interner, &mut leak_rt).is_err());
        assert!(leak_rt.heap.stats().total_frees >= 1);
        assert_eq!(leak_rt.heap.live_objects(), 0);

        // Exercise defensive `interner.resolve(...) == None` guards in `append_decl_tests`.
        let parsed = compile_source_with_mode(
            "m_cov.zed",
            "struct Pt { x: int }\nf(x: int) -> int = x\ntest { 1 -> 1 }\nPt.add(k: int) -> int = this.x + k\ntest { (Pt(x: 1), 2) -> 3 }\n",
            CompileConfig::default(),
            SyntaxMode::Legacy,
        )
        .unwrap();
        let (empty, mut h, mut pl, mut idx) = (Interner::new(), String::new(), Vec::new(), 0);
        for &d in &parsed.staged.parsed.top_decls {
            append_decl_tests(
                &parsed.staged.parsed.arena,
                d,
                &empty,
                SyntaxMode::Legacy,
                &mut h,
                &mut pl,
                &mut idx,
            );
        }
        assert!(pl.is_empty());
    }
}
