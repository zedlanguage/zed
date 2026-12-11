//! Opt-in optimization remark channel (`A2`) and compiler-side CLIF/`vcode`
//! inspection driver helpers (`A3`).
//!
//! Strictly obeys `P13(2)`: remarks are opt-in (`RemarkFilter::None` by default,
//! zero allocations when disabled), never alter `Error`/`Warning` diagnostics,
//! never fail `--deny-warnings`, and never affect emitted ZIR or AOT ELF bytes.

use std::fmt::Write as _;
use std::path::Path;

use zed_codegen::{
    EmitKind, FuncCodegenInfo, InspectConfig, OptLevel, OptStats, inspect_function_codegen,
    inspect_module_codegen, summarize_func_opt_stats,
};
use zed_diag::{DiagBag, DiagDoc};
use zed_span::Span;

use crate::agent_json::JsonWriter;
use crate::diag_bridge::render_diagnostics;
use crate::pipeline::{CompileConfig, CompiledUnit, compile_source};
use crate::unit_link::{CompiledWorkspace, compile_workspace_file};
use crate::workspace_loader::PackageConfig;
use crate::{DiagFormat, DriverError};

/// Opt-in filter controlling emission of optimization-dependent `Severity::Remark` diagnostics.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum RemarkFilter {
    /// Remarks disabled (default; zero overhead and zero heap allocations).
    #[default]
    None,
    /// Emit all optimization remarks (`reuse`, `tailcall`/`contify`, `bounds`).
    All,
    /// Emit general optimization remarks (`reuse`, `tailcall`/`contify`, `bounds`).
    Opt,
    /// Emit Perceus in-place reuse remarks (`R_OPT_REUSE`).
    Reuse,
    /// Emit tail-call lowering and contification remarks (`R_OPT_TAILCALL`, `R_OPT_CONTIFY`).
    TailCall,
    /// Emit reactive staging, soft-reactive hoisting, and retained-port remarks (`R_OPT_REACTIVE_*`).
    Reactive,
}

impl RemarkFilter {
    /// Parses a CLI `--remarks=<none|all|opt|reuse|tailcall|reactive>` flag value.
    pub fn parse(raw: &str) -> Result<Self, DriverError> {
        match raw {
            "none" => Ok(Self::None),
            "all" => Ok(Self::All),
            "opt" => Ok(Self::Opt),
            "reuse" => Ok(Self::Reuse),
            "tailcall" => Ok(Self::TailCall),
            "reactive" => Ok(Self::Reactive),
            other => Err(DriverError::Runtime(format!(
                "invalid --remarks value `{other}`: expected one of none, all, opt, reuse, tailcall, reactive"
            ))),
        }
    }

    /// Returns the canonical lowercase CLI label.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::None => "none",
            Self::All => "all",
            Self::Opt => "opt",
            Self::Reuse => "reuse",
            Self::TailCall => "tailcall",
            Self::Reactive => "reactive",
        }
    }

    /// Returns `true` when any remark category is active.
    #[must_use]
    pub const fn is_enabled(self) -> bool {
        !matches!(self, Self::None)
    }

    const fn allows_reuse(self) -> bool {
        matches!(self, Self::All | Self::Opt | Self::Reuse)
    }

    const fn allows_tailcall(self) -> bool {
        matches!(self, Self::All | Self::Opt | Self::TailCall)
    }

    const fn allows_bounds(self) -> bool {
        matches!(self, Self::All | Self::Opt)
    }

    const fn allows_reactive(self) -> bool {
        matches!(self, Self::All | Self::Opt | Self::Reactive)
    }
}

/// Formats structured `Severity::Remark` diagnostics from `stats` according to `filter`.
///
/// Allocates zero heap bytes when `filter == RemarkFilter::None`.
#[must_use]
pub fn remarks_from_opt_stats(
    span: Span,
    scope_name: Option<&str>,
    stats: OptStats,
    opt_level: OptLevel,
    filter: RemarkFilter,
) -> Vec<DiagDoc> {
    if !filter.is_enabled() {
        return Vec::new();
    }
    let opt_str = match opt_level {
        OptLevel::Fast => "fast",
        OptLevel::Speed => "speed",
    };
    let loc = scope_name.map_or_else(String::new, |n| format!(" in `{n}`"));
    let mut out = Vec::new();
    if filter.allows_reuse() && stats.reuse_sites > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_REUSE",
                span,
                format!(
                    "Perceus in-place reuse lowered {} allocation site(s){loc}",
                    stats.reuse_sites
                ),
            )
            .with_note("category: opt.reuse")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
    if filter.allows_tailcall() && stats.contified_lambdas > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_CONTIFY",
                span,
                format!(
                    "contified {} local tail-called lambda(s){loc}",
                    stats.contified_lambdas
                ),
            )
            .with_note("category: opt.tailcall")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
    if filter.allows_tailcall() && stats.tail_calls_lowered > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_TAILCALL",
                span,
                format!(
                    "lowered {} self-tail-call(s){loc} to zero-frame loop jump",
                    stats.tail_calls_lowered
                ),
            )
            .with_note("category: opt.tailcall")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
    if filter.allows_bounds() && stats.elided_bounds_checks > 0 {
        out.push(
            DiagDoc::remark(
                "R_OPT_BOUNDS",
                span,
                format!(
                    "elided {} array bounds check(s){loc} via domain proof",
                    stats.elided_bounds_checks
                ),
            )
            .with_note("category: opt.bounds")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
    out
}

/// Computes deterministic per-function and module optimization remarks for `unit`.
///
/// Performs zero heap allocations and zero codegen work when `filter == RemarkFilter::None`.
pub fn collect_unit_opt_remarks(
    unit: &CompiledUnit,
    opt_level: OptLevel,
    enable_proof_opts: bool,
    filter: RemarkFilter,
) -> Result<Vec<DiagDoc>, DriverError> {
    if !filter.is_enabled() {
        return Ok(Vec::new());
    }
    let Some(res) = unit.residual() else {
        return Ok(Vec::new());
    };
    let (_mod_stats, funcs) = summarize_func_opt_stats(
        &res.residual_module,
        &res.residual_rc_plan,
        enable_proof_opts,
    )?;
    let mut bag = DiagBag::new();
    for f in &funcs {
        let name = unit.interner.resolve(f.name);
        bag.extend_docs(remarks_from_opt_stats(
            f.span, name, f.stats, opt_level, filter,
        ));
    }
    let mod_span = funcs.first().map_or_else(Span::synthetic, |f| f.span);
    append_middle_end_remarks(&mut bag, unit.middle_end, mod_span, opt_level, filter);
    if filter.allows_reactive()
        && let Some(me) = unit.middle_end
        && me.reactive.has_remarks()
    {
        let opt_str = match opt_level {
            OptLevel::Fast => "fast",
            OptLevel::Speed => "speed",
        };
        bag.extend_docs(
            crate::middle_end::reactive_pass::reactive_stats_to_diag_docs(
                mod_span,
                me.reactive,
                "balanced",
            )
            .into_iter()
            .map(|doc| doc.with_note(format!("opt_level: {opt_str}"))),
        );
    }
    Ok(bag.into_sorted())
}

fn append_middle_end_remarks(
    bag: &mut DiagBag,
    report: Option<crate::MiddleEndReport>,
    span: Span,
    opt_level: OptLevel,
    filter: RemarkFilter,
) {
    let Some(rep) = report else {
        return;
    };
    let opt_str = match opt_level {
        OptLevel::Fast => "fast",
        OptLevel::Speed => "speed",
    };
    if filter.allows_reuse() && rep.trmc_lowered > 0 {
        bag.push(
            DiagDoc::remark(
                "R_OPT_TRMC",
                span,
                format!(
                    "Value-Hole TRMC lowered {} constructor-tail recursive function(s) to O(1)-stack Theta loop(s)",
                    rep.trmc_lowered
                ),
            )
            .with_note("category: opt.reuse")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
    if filter.allows_bounds() && rep.rec_fusions_verified > 0 {
        bag.push(
            DiagDoc::remark(
                "R_OPT_REC_FUSE",
                span,
                format!(
                    "verified {} recursive/container fusion step(s) via zed-verify::rec_fuse_check",
                    rep.rec_fusions_verified
                ),
            )
            .with_note("category: opt.rec_fuse")
            .with_note(format!("opt_level: {opt_str}")),
        );
    }
}

/// Renders only optimization remarks for `unit` in `format`.
///
/// Allocates zero heap bytes and skips codegen analysis when `filter == RemarkFilter::None`.
pub fn render_unit_opt_remarks(
    unit: &CompiledUnit,
    format: DiagFormat,
    opt_level: OptLevel,
    enable_proof_opts: bool,
    filter: RemarkFilter,
) -> Result<String, DriverError> {
    if !filter.is_enabled() {
        return Ok(String::new());
    }
    let remarks = collect_unit_opt_remarks(unit, opt_level, enable_proof_opts, filter)?;
    if remarks.is_empty() {
        return Ok(String::new());
    }
    Ok(render_diagnostics(&remarks, &unit.sources, format))
}

/// Renders workspace diagnostics merged with opt-in optimization remarks.
///
/// Performs zero remark allocations and zero codegen work when `filter == RemarkFilter::None`
/// or when `ws.has_errors()`.
pub fn render_workspace_diagnostics_with_remarks(
    ws: &CompiledWorkspace,
    format: DiagFormat,
    opt_level: OptLevel,
    enable_proof_opts: bool,
    filter: RemarkFilter,
) -> Result<String, DriverError> {
    if !filter.is_enabled() || ws.has_errors() {
        return Ok(ws.render_diagnostics(format));
    }
    let Some(unit) = &ws.compiled else {
        return Ok(ws.render_diagnostics(format));
    };
    let remarks = collect_unit_opt_remarks(unit, opt_level, enable_proof_opts, filter)?;
    if remarks.is_empty() {
        return Ok(ws.render_diagnostics(format));
    }
    let mut bag = ws.diagnostics.clone();
    bag.extend_docs(remarks);
    bag.sort_and_dedup();
    Ok(render_diagnostics(bag.as_slice(), &unit.sources, format))
}

/// Compiles `source` and inspects one named top-level function (`A3`).
pub(crate) fn inspect_single_function(
    source: &str,
    fn_name: &str,
    config: &InspectConfig,
) -> Result<FuncCodegenInfo, DriverError> {
    let mut unit = compile_source("inspect.zed", source, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    let target = unit.interner.intern(fn_name);
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    Ok(inspect_function_codegen(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        Some(&unit.interner),
        target,
        *config,
    )?)
}

/// Compiles `source` and inspects either one named top-level function (`fn_name == Some`)
/// or every top-level function (`fn_name == None`), returning deterministic CLIF and
/// optional native `vcode` disassembly (`A3`).
pub fn inspect_compiled_source(
    file_name: &str,
    source: &str,
    fn_name: Option<&str>,
    config: &InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, DriverError> {
    let mut unit = compile_source(file_name, source, CompileConfig::default())?;
    inspect_compiled_unit(&mut unit, fn_name, config)
}

/// Compiles a `.zed` entry file (with multi-unit workspace linking if applicable) and
/// inspects lowered CLIF / native `vcode` for `fn_name` or all top-level functions (`A3`).
pub fn inspect_compiled_file(
    path: &Path,
    fn_name: Option<&str>,
    config: &InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, DriverError> {
    let mut ws = compile_workspace_file(path, PackageConfig::default())?;
    if ws.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: ws.diagnostics.error_count(),
            rendered: ws.render_diagnostics(DiagFormat::Plain),
        });
    }
    let unit = ws.compiled.as_mut().ok_or(DriverError::MissingEntry)?;
    inspect_compiled_unit(unit, fn_name, config)
}

pub(crate) fn inspect_compiled_unit(
    unit: &mut CompiledUnit,
    fn_name: Option<&str>,
    config: &InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, DriverError> {
    if unit.has_errors() {
        return Err(DriverError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    let sym = fn_name.map(|n| unit.interner.intern(n));
    let res = unit.residual().ok_or(DriverError::MissingEntry)?;
    let zir = &res.residual_module;
    let rc = &res.residual_rc_plan;
    if let Some(target) = sym {
        let info =
            inspect_function_codegen(zir, rc, unit.atoms, Some(&unit.interner), target, *config)?;
        Ok(vec![info])
    } else {
        Ok(inspect_module_codegen(
            zir,
            rc,
            unit.atoms,
            Some(&unit.interner),
            *config,
        )?)
    }
}

/// Renders [`FuncCodegenInfo`] records as concise plain text or deterministic RFC 8259 JSON.
#[must_use]
pub fn render_inspect_report(items: &[FuncCodegenInfo], emit: EmitKind, json: bool) -> String {
    if json {
        let mut w = JsonWriter::with_capacity(256 + items.len().saturating_mul(512));
        w.begin_obj();
        w.field_str("schema", "zedc.inspect.v1");
        w.field_str("emit", emit.as_str());
        w.begin_field_arr("functions");
        for item in items {
            w.begin_obj();
            w.field_str("name", &item.name);
            w.field_usize("code_bytes", item.code_bytes);
            w.field_str("clif", &item.clif);
            w.field_opt_str("vcode", item.vcode.as_deref());
            w.begin_field_obj("opt_stats");
            w.field_usize("unboxed_scalars", item.opt_stats.unboxed_scalars);
            w.field_usize("elided_bounds_checks", item.opt_stats.elided_bounds_checks);
            w.field_usize("reuse_sites", item.opt_stats.reuse_sites);
            w.field_usize("contified_lambdas", item.opt_stats.contified_lambdas);
            w.field_usize("tail_calls_lowered", item.opt_stats.tail_calls_lowered);
            w.end_obj();
            w.end_obj();
        }
        w.end_arr();
        w.end_obj();
        return w.finish();
    }
    let mut out = String::new();
    for (idx, item) in items.iter().enumerate() {
        if idx > 0 {
            out.push('\n');
        }
        let _ = writeln!(
            out,
            "; fn {} (emit={}, code_bytes={}, reuse={}, tail_calls={}, bounds_elided={})",
            item.name,
            emit.as_str(),
            item.code_bytes,
            item.opt_stats.reuse_sites,
            item.opt_stats.tail_calls_lowered,
            item.opt_stats.elided_bounds_checks,
        );
        match emit {
            EmitKind::Clif => out.push_str(item.clif.trim_end()),
            EmitKind::VCode => {
                if let Some(vc) = &item.vcode {
                    out.push_str(vc.trim_end());
                }
            }
        }
        out.push('\n');
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn remark_filter_labels_and_middle_end_trmc_rec_fuse_remarks_covered() {
        assert_eq!(RemarkFilter::Reactive.as_str(), "reactive");
        let mut bag = DiagBag::new();
        append_middle_end_remarks(
            &mut bag,
            None,
            Span::synthetic(),
            OptLevel::Fast,
            RemarkFilter::All,
        );
        assert!(bag.is_empty());
        let rep = crate::MiddleEndReport {
            trmc_lowered: 1,
            rec_fusions_verified: 2,
            ..Default::default()
        };
        append_middle_end_remarks(
            &mut bag,
            Some(rep),
            Span::synthetic(),
            OptLevel::Speed,
            RemarkFilter::All,
        );
        let codes: Vec<&str> = bag.as_slice().iter().map(|d| d.code.as_str()).collect();
        assert!(codes.contains(&"R_OPT_TRMC"));
        assert!(codes.contains(&"R_OPT_REC_FUSE"));
    }
}
