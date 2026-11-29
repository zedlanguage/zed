//! Checked end-to-end elaboration entrypoint (`elab-check`, `R1-07b`).
//!
//! Enforces the hard compiler invariant that Zed NEVER generates IR or code
//! from untypechecked inputs, and guarantees that every returned [`zed_zir::ZirModule`]
//! passes `zed_zir::validate_module`, `zed_zir::plan_module_rc`, and
//! `zed_zir::verify_rc_balance` before reaching Cranelift code generation.

use zed_intern::Interner;
use zed_resolve::ResolvedUnit;
use zed_span::FileId;
use zed_syntax::ParseOutput;
use zed_syntax::ast::{AstArena, DeclId};
use zed_zir::{apply_alias_facts, plan_module_rc, validate_module, verify_rc_balance};

use crate::check_module_source;
use crate::elab::kernel_bridge::lower_unit_to_kernel;
use crate::elab::lower_expr::lower_unit_to_zir;
use crate::elab::{ElabError, ElaboratedUnit, collect_top_decls};
use crate::env::TypedUnit;

/// Elaborates a checked unit into a structurally validated, RC-verified
/// [`zed_zir::ZirModule`], its [`zed_zir::ModuleRcPlan`], and a differential
/// [`crate::elab::KernelOracle`].
///
/// Refuses immediately with [`ElabError::UntypecheckedInput`] if either
/// `resolved` or `typed` contains any errors.
pub fn elaborate_checked(
    ast: &AstArena,
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    let top_decls = collect_top_decls(ast);
    elaborate_unit_checked(ast, &top_decls, resolved, typed, interner)
}

/// Elaborates a checked unit using an explicit `top_decls` slice, enforcing
/// zero-error typechecked input, ZIR structural validation, Perceus RC
/// planning, alias-fact refinement, static RC balance verification, and
/// `zed-kernel` oracle translation.
pub fn elaborate_unit_checked(
    ast: &AstArena,
    top_decls: &[DeclId],
    resolved: &ResolvedUnit,
    typed: &TypedUnit,
    interner: &Interner,
) -> Result<ElaboratedUnit, ElabError> {
    let type_errors = typed.diags.error_count();
    let resolve_errors = resolved.errors.len();
    if type_errors > 0 || resolve_errors > 0 {
        return Err(ElabError::UntypecheckedInput {
            error_count: type_errors.saturating_add(resolve_errors),
        });
    }

    let (mut module, func_ids) = lower_unit_to_zir(ast, top_decls, resolved, typed, interner)?;
    validate_module(&module)?;
    let rc_plan = plan_module_rc(&module)?;
    apply_alias_facts(&mut module, &rc_plan);
    verify_rc_balance(&module, &rc_plan)?;

    let kernel = lower_unit_to_kernel(ast, top_decls, resolved, typed, interner)?;
    Ok(ElaboratedUnit {
        module,
        rc_plan,
        kernel,
        func_ids,
    })
}

/// End-to-end pure pipeline: parses `source`, resolves names, typechecks with
/// [`crate::check_unit`], and runs [`elaborate_unit_checked`], refusing any
/// parse, resolution, or type errors before IR emission.
pub fn elaborate_module_source(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> Result<(ParseOutput, ResolvedUnit, TypedUnit, ElaboratedUnit), ElabError> {
    let (parsed, resolved, typed) = check_module_source(file, source, interner);
    if !parsed.errors.is_empty() {
        return Err(ElabError::UntypecheckedInput {
            error_count: parsed.errors.len(),
        });
    }
    let elaborated = elaborate_unit_checked(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        interner,
    )?;
    Ok((parsed, resolved, typed, elaborated))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verify_pipeline_checks_valid_and_rejects_errors() {
        let mut i1 = Interner::new();
        assert!(elaborate_module_source(FileId(0), "main() -> int = 1 + 2;\n", &mut i1).is_ok());

        let mut i2 = Interner::new();
        let bad_ty = elaborate_module_source(FileId(0), "f() -> bool = 1;\n", &mut i2);
        assert!(matches!(bad_ty, Err(ElabError::UntypecheckedInput { .. })));

        let mut i3 = Interner::new();
        let bad_elab =
            elaborate_module_source(FileId(0), "f(x: int) -> Utf8String = show(x);\n", &mut i3);
        assert!(matches!(bad_elab, Err(ElabError::UnsupportedExpr { .. })));

        let mut i4 = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), "g(x: int) -> int = x + 1;\n", &mut i4);
        assert!(elaborate_checked(&p.arena, &r, &t, &i4).is_ok());
    }
}
