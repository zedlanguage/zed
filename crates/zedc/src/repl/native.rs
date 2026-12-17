//! Checked source units and leak-checked native calls.
#![forbid(unsafe_code)]
use anyhow::{Context, Result, ensure};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{
    CompiledUnit, DiagFormat, SyntaxMode, compile_source_with_mode, format_word_surface,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

pub(crate) fn check(label: &str, source: &str, mode: SyntaxMode) -> Result<CompiledUnit> {
    let unit = compile_source_with_mode(label, source, Default::default(), mode)?;
    ensure!(
        !unit.has_errors(),
        "{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

pub(crate) fn compile(unit: &CompiledUnit) -> Result<JitModule> {
    let res = unit.residual().context("missing residual ZIR")?;
    JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )
    .map_err(Into::into)
}

pub(crate) struct NativeValue {
    pub text: String,
    pub boolean: Option<bool>,
    failure: bool,
}

pub(crate) fn call(
    jit: &JitModule,
    unit: &CompiledUnit,
    name: SymId,
    args: &[&OwnedWord],
    limit: u32,
) -> Result<NativeValue> {
    let mut rt = RtContext::new(limit);
    let result = jit
        .call_by_name_owned(name, &mut rt, args)
        .map_err(anyhow::Error::from)
        .and_then(|word| {
            let text = word.as_ref(&rt.heap).map(|r| {
                let text = match r.as_f64() {
                    Some(f) => format!("{f:?}"),
                    None => format_word_surface(&rt, r, &unit.interner),
                };
                let failure = zed_codegen::rt_owned::user_atom_id_of_ref(&rt, r)
                    .is_some_and(|id| is_runtime_failure(&unit.atoms, id));
                NativeValue {
                    text,
                    boolean: r.as_bool(),
                    failure,
                }
            });
            check_release(&rt.heap.release(word))?;
            text.map_err(Into::into)
        });
    check_heap(&rt)?;
    result
}

pub(crate) fn check_release(result: &Result<(), zed_rt::ReleaseError>) -> Result<()> {
    if let Err(error) = result {
        anyhow::bail!("{}", error.error);
    }
    Ok(())
}

pub(crate) fn check_heap(rt: &RtContext) -> Result<()> {
    ensure!(
        rt.heap.live_objects() == 0,
        "JIT evaluation leaked heap objects"
    );
    Ok(())
}

pub(crate) fn evaluate(
    jit: &JitModule,
    unit: &CompiledUnit,
    name: SymId,
    limit: u32,
    span: zed_span::Span,
) -> Result<String> {
    let value = call(jit, unit, name, &[], limit);
    let failure = match value {
        Ok(value) if value.failure => value.text,
        Ok(value) => return Ok(value.text),
        Err(err) => err.to_string(),
    };
    let diag = zed_diag::DiagDoc::error("E_REPL_RUNTIME", span, failure);
    anyhow::bail!("{}", zed_diag::render_plain(&diag, &unit.sources))
}

pub(crate) fn is_runtime_failure(a: &zed_codegen::AtomTable, id: u32) -> bool {
    [
        a.div_by_zero,
        a.int_overflow,
        a.out_of_bounds,
        a.invalid,
        a.stack_overflow,
        a.type_mismatch,
        a.arity_mismatch,
        a.alloc_failed,
        a.errs,
        a.invalid_utf8,
        a.timeout,
        a.permission_denied,
        a.io_error,
        a.replay_mismatch,
        a.not_found,
        a.empty,
        a.collision,
        a.boundary,
        a.assert_empty,
        a.invalid_limit,
        a.fuel_exhausted,
        a.bad_encoding,
        a.not_finite,
        a.pmu_unavailable,
        a.pmu_multiplexed,
    ]
    .contains(&id)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn eval_expr(expr: &str) -> Result<String> {
        let code = format!("__zed_repl_value() = {expr};");
        let unit = check("repl_native_cov", &code, SyntaxMode::Legacy)?;
        let (name, _, span, _) =
            super::super::session::query_metadata(&unit).context("missing query")?;
        evaluate(&compile(&unit)?, &unit, name, 1024, span)
    }

    #[test]
    fn evaluate_covers_float_string_and_runtime_failure_atoms() -> Result<()> {
        assert!(eval_expr("\"hi\"")?.contains("hi"));
        assert!(eval_expr("1.5")?.contains("1.5"));
        assert!(eval_expr("let x = 0 in 1 / x").is_err());
        let unit = check("atoms", "main() = 0;", SyntaxMode::Legacy)?;
        assert!(is_runtime_failure(&unit.atoms, unit.atoms.div_by_zero));
        assert!(!is_runtime_failure(&unit.atoms, u32::MAX));
        Ok(())
    }
}
