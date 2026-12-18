//! Compiler-side read-only per-function Cranelift IR (`clif`) and native
//! machine instruction (`vcode`) inspection (`A3`).
//!
//! Strictly compiler-side pure-safe tooling: zero new Cargo dependencies,
//! zero exposure to runtime user values, and zero impact on `zed-aot-rt` or AOT
//! binary size.

#![forbid(unsafe_code)]

#[path = "ssa_fast_loop_opt_clif.rs"]
pub(crate) mod clif_opt;
pub(crate) mod clif_opt_peephole;
#[cfg(test)]
mod clif_opt_peephole_tests;
#[cfg(test)]
#[path = "ssa_fast_loop_opt_clif_tests.rs"]
mod clif_opt_tests;
#[path = "ssa_fast_loop_opt_simd.rs"]
mod simd_opt;
#[cfg(test)]
#[path = "ssa_fast_loop_opt_simd_tests.rs"]
mod simd_opt_tests;

use std::fmt::Write as _;

use cranelift_module::{Module, default_libcall_names};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_intern::{Interner, SymId};
use zed_zir::{FuncId, ModuleRcPlan, ZirModule};

use crate::abi_map::AtomTable;
use crate::opt_summary::collect_func_region_stats;
use crate::proof_opts::{OptStats, analyze_module_opts};
use crate::rt_symbols::declare_rt_symbols;
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::{LowerModuleCtx, LowerOpts, lower_module_inner};
use crate::tail_call::prepare_module_for_codegen;
use crate::{CodegenError, OptLevel};

/// Requested compiler inspection output tier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum EmitKind {
    /// Lowered Cranelift intermediate representation (`clif`).
    Clif,
    /// Lowered Cranelift IR plus native target machine instructions (`vcode`).
    #[default]
    VCode,
}

impl EmitKind {
    /// Parses a CLI `--emit` flag (`clif` or `vcode`).
    pub fn parse(raw: &str) -> Result<Self, CodegenError> {
        match raw {
            "clif" => Ok(Self::Clif),
            "vcode" => Ok(Self::VCode),
            other => Err(CodegenError::Backend(format!(
                "invalid --emit value `{other}`: expected `clif` or `vcode`"
            ))),
        }
    }

    /// Returns the canonical lowercase CLI/JSON identifier.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Clif => "clif",
            Self::VCode => "vcode",
        }
    }
}

/// Configuration for [`inspect_function_codegen`] and [`inspect_module_codegen`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct InspectConfig {
    /// Cranelift backend optimization level (`Fast` or `Speed`).
    pub opt_level: OptLevel,
    /// Enables proof-driven lowering optimizations (`proof-opts`).
    pub enable_proof_opts: bool,
    /// Output tier (`Clif` or `VCode`).
    pub emit: EmitKind,
}

impl Default for InspectConfig {
    fn default() -> Self {
        Self {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            emit: EmitKind::VCode,
        }
    }
}

/// Deterministic compiler-side inspection output for one top-level function.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FuncCodegenInfo {
    /// Resolved human-readable function name (or `zed_fn_<id>` fallback).
    pub name: String,
    /// Lowered Cranelift IR text for this function.
    pub clif: String,
    /// Native Cranelift `vcode` disassembly when [`EmitKind::VCode`] was requested.
    pub vcode: Option<String>,
    /// Compiled machine-code byte length for this function.
    pub code_bytes: usize,
    /// Optimization counters collected while lowering this function/module.
    pub opt_stats: OptStats,
}

pub(crate) struct CapturedFunc {
    pub(crate) zir_id: FuncId,
    pub(crate) name: String,
    pub(crate) clif: String,
    pub(crate) vcode: Option<String>,
    pub(crate) code_bytes: usize,
    pub(crate) tail_calls_lowered: usize,
}

#[derive(Default)]
pub(crate) struct InspectCapture {
    pub(crate) want_vcode: bool,
    pub(crate) target_fn: Option<SymId>,
    pub(crate) results: Vec<CapturedFunc>,
}

/// Defines `meta.clif_id` inside `mctx.clif`, optionally dumping CLIF and/or
/// capturing per-function `clif` + Cranelift `vcode` on a local `Context`.
pub(crate) fn define_and_capture_top<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    tail_count: usize,
    ctx: &mut cranelift_codegen::Context,
) -> Result<(), CodegenError> {
    if mctx.opt.enabled {
        clif_opt::optimize_clif_function(&mut ctx.func);
        clif_opt_peephole::optimize_clif_peepholes(&mut ctx.func);
    }
    if let Some(buf) = &mut mctx.clif_dump {
        let _ = writeln!(
            buf,
            "; zed_fn_{} clif=u0:{} tail_calls={} lambdas={}",
            meta.zir_id.0,
            meta.clif_id.as_u32(),
            tail_count,
            mctx.lambdas.len()
        );
        buf.push_str(&ctx.func.display().to_string());
        buf.push('\n');
    }
    let capture_vcode = mctx
        .inspect_capture
        .as_ref()
        .filter(|cap| cap.target_fn.is_none_or(|sym| sym == meta.name))
        .map(|cap| cap.want_vcode);
    let captured_clif = capture_vcode.map(|want_vcode| {
        if want_vcode {
            ctx.set_disasm(true);
        }
        (want_vcode, ctx.func.display().to_string())
    });
    let tier_isa = mctx.ext.tier_index.tier_isa_for_func(meta.zir_id);
    crate::intrinsics::define_func_with_tier_isa(mctx.clif, meta.clif_id, tier_isa, ctx)?;
    let dbg_name = mctx.func_debug_name(meta);
    if let (Some((want_vcode, clif)), Some(cap), Some(cc)) = (
        captured_clif,
        &mut mctx.inspect_capture,
        ctx.compiled_code(),
    ) {
        cap.results.push(CapturedFunc {
            zir_id: meta.zir_id,
            name: dbg_name.clone(),
            clif,
            vcode: want_vcode.then(|| cc.vcode.clone()).flatten(),
            code_bytes: cc.code_buffer().len(),
            tail_calls_lowered: tail_count,
        });
    }
    mctx.record_compiled_debug(meta.clif_id, dbg_name, meta.span, ctx);
    mctx.clif.clear_context(ctx);
    Ok(())
}

/// Compiles a single named top-level function in `zir` on an isolated local
/// Cranelift `ObjectModule` and returns its deterministic CLIF, optional native
/// `vcode` disassembly, machine-code byte length, and optimization statistics.
///
/// Returns [`CodegenError::MissingFunction`] when `func_name` is not defined in `zir`.
pub fn inspect_function_codegen(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    names: Option<&Interner>,
    func_name: SymId,
    config: InspectConfig,
) -> Result<FuncCodegenInfo, CodegenError> {
    let mut items = inspect_codegen_inner(zir, rc, atoms, names, Some(func_name), config)?;
    items
        .pop()
        .ok_or(CodegenError::MissingFunction { name: func_name })
}

/// Compiles all top-level functions in `zir` in deterministic [`FuncId`] order
/// and returns each function's CLIF, optional `vcode`, byte size, and `OptStats`.
pub fn inspect_module_codegen(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    names: Option<&Interner>,
    config: InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, CodegenError> {
    inspect_codegen_inner(zir, rc, atoms, names, None, config)
}

fn inspect_codegen_inner(
    zir: &ZirModule,
    rc: &ModuleRcPlan,
    atoms: AtomTable,
    names: Option<&Interner>,
    target_fn: Option<SymId>,
    config: InspectConfig,
) -> Result<Vec<FuncCodegenInfo>, CodegenError> {
    let prepared = prepare_module_for_codegen(zir, rc)?;
    let p_zir = prepared.zir();
    let p_rc = prepared.rc();
    let opt_plan = analyze_module_opts(p_zir, p_rc, config.enable_proof_opts);
    let isa = crate::intrinsics::isa_for_module(config.opt_level, false, p_zir, false)?;
    let builder = ObjectBuilder::new(isa, "zed_inspect", default_libcall_names())?;
    let mut obj = ObjectModule::new(builder);
    let rt = declare_rt_symbols(&mut obj)?;

    let opts = LowerOpts {
        names,
        strict_share: true,
        inspect: Some(InspectCapture {
            want_vcode: config.emit == EmitKind::VCode,
            target_fn,
            results: Vec::new(),
        }),
        ..LowerOpts::default()
    };
    let (_, _, capture) = lower_module_inner(p_zir, p_rc, &opt_plan, &mut obj, rt, atoms, opts)?;
    let captured = capture.unwrap_or_default().results;

    let mut out = Vec::with_capacity(captured.len());
    for item in captured {
        let mut stats = p_zir.funcs.get(item.zir_id).map_or(opt_plan.stats, |fdef| {
            collect_func_region_stats(p_zir, &opt_plan, fdef.body, item.tail_calls_lowered)
        });
        stats.contified_lambdas = prepared.contified_for_func(item.zir_id);
        out.push(FuncCodegenInfo {
            name: item.name,
            clif: item.clif,
            vcode: item.vcode,
            code_bytes: item.code_bytes,
            opt_stats: stats,
        });
    }
    Ok(out)
}
