//! Compile a source projection against the public functions of a checked unit.
#![forbid(unsafe_code)]

use zed_check::lit::{eval_const_int, parse_rat_lit, unescape_string_lit};
use zed_intern::Interner;
use zed_resolve::PublicLookup;
use zed_span::FileId;
use zed_stage::SpecArg;
use zed_stage::bta::extract_staged_bta_seeds;
use zed_stage::rt_compile::{
    CompileCapabilityGrant, InputTaint, RtCompileConfig, RtCompileError, RtCompileRefusal,
    RtCompileRequest, StaticInput,
};
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};
use zed_syntax::{SyntaxMode, parse_expr_with_mode};
use zed_zir::{ConstVal, FuncId};

use super::{RtJitCompileOutcome, RtJitEngine, RtJitError};
use crate::{CompiledUnit, DiagFormat, DriverError};

impl RtJitEngine {
    /// Evaluates a host-provided `compile(f, static_args...)` expression against
    /// a compiled module. Trailing unbound parameters survive in the callable
    /// native handle. Source text and checked target facts undergo independent
    /// admission checks before a cache lookup.
    pub fn compile_expression(
        &mut self,
        unit: &mut CompiledUnit,
        expression: &str,
        mode: SyntaxMode,
        source_taint: InputTaint,
        grant: Option<&CompileCapabilityGrant>,
        config: RtCompileConfig,
    ) -> Result<RtJitCompileOutcome, RtJitError> {
        zed_stage::rt_compile::validate_admission(
            grant,
            source_taint,
            None,
            &[],
            &Default::default(),
            &config,
            false,
        )?;
        if unit.has_errors() {
            return Err(DriverError::CompileFailed {
                error_count: unit.diagnostics.error_count(),
                rendered: unit.render_diagnostics(DiagFormat::Plain),
            }
            .into());
        }
        if expression.len() > config.limits.mem_limit_bytes {
            return Err(zed_stage::StageError::MemoryLimitExceeded {
                limit: config.limits.mem_limit_bytes,
            }
            .into());
        }
        let mut names = Interner::new();
        let (ast, root, errors) = parse_expr_with_mode(FileId(0), expression, &mut names, mode);
        if let Some(error) = errors.into_iter().next() {
            return Err(DriverError::Syntax(error).into());
        }
        let (target, inputs) = projection(unit, &ast, root, &names)?;
        let seeds = extract_staged_bta_seeds(&unit.staged, &unit.interner);
        let elab = unit
            .staged
            .elaborated
            .as_ref()
            .ok_or(DriverError::MissingEntry)?;
        self.compile_or_fetch(
            &RtCompileRequest {
                pre_spec: &elab.module,
                target: Some(target),
                static_inputs: &inputs,
                source_taint,
                seeds: &seeds,
                capability: grant,
                config,
            },
            &mut unit.interner,
        )
    }
}

fn invalid(reason: &str) -> RtCompileError {
    RtCompileRefusal::InvalidTarget {
        reason: reason.to_owned(),
    }
    .into()
}

fn projection(
    unit: &CompiledUnit,
    ast: &AstArena,
    root: ExprId,
    names: &Interner,
) -> Result<(FuncId, Vec<StaticInput>), RtCompileError> {
    let Some(Expr::Call { callee, args }) = ast.expr(root) else {
        return Err(invalid("expected compile(function, static arguments...)"));
    };
    let Some(Expr::Name(op)) = ast.expr(*callee) else {
        return Err(invalid("expected the compile operation"));
    };
    let Some((first, tail)) = args.split_first() else {
        return Err(invalid("compile requires a declared function"));
    };
    if names.resolve(*op) != Some("compile") || first.label.is_some() {
        return Err(invalid(
            "expected compile with a positional function argument",
        ));
    }
    let Some(Expr::Name(target)) = first.value.and_then(|id| ast.expr(id)) else {
        return Err(invalid("compile requires a declared function"));
    };
    let target = unit
        .interner
        .get(names.resolve_or_empty(*target))
        .and_then(
            |sym| match unit.staged.resolved.exports.lookup_public_value(sym) {
                PublicLookup::Found([def]) => unit.elaborated()?.func_ids.get(*def).copied(),
                _ => None,
            },
        )
        .ok_or_else(|| invalid("target must be an unambiguous exported function"))?;
    let inputs = tail
        .iter()
        .map(|arg| literal(ast, names, arg))
        .collect::<Result<_, _>>()?;
    Ok((target, inputs))
}

fn literal(ast: &AstArena, names: &Interner, arg: &CallArg) -> Result<StaticInput, RtCompileError> {
    let id = arg
        .value
        .filter(|_| arg.label.is_none())
        .ok_or_else(|| invalid("expected a positional static literal"))?;
    let value = match ast.expr(id) {
        Some(Expr::Bool(b)) => Some(ConstVal::Bool(*b)),
        Some(Expr::String(s)) => unescape_string_lit(names.resolve_or_empty(*s)).map(ConstVal::Str),
        Some(Expr::Rat(r)) => parse_rat_lit(names.resolve_or_empty(*r)).map(ConstVal::Rat),
        _ => eval_const_int(ast, names, id).map(ConstVal::Int),
    }
    .ok_or_else(|| invalid("expected a boolean, string, rational, or integer static literal"))?;
    Ok(StaticInput::clean(SpecArg::Const(value)))
}
