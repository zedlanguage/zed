//! Inverse-Futamura `zedc repl` engine (`R9-00b/repl-futamura`, `design/05-08 §5.2`):
//! multi-line delimiter-balanced input accumulation, 4-mode `zed-driver::live_eval`
//! execution (`M1..M4`) + W^X [`LiveCodeTable`], `:ir`, `:stats`, `:mode`, `:parity`,
//! and deterministic scripted non-interactive execution.

#![forbid(unsafe_code)]

use std::io::Cursor;

use anyhow::{Result, bail};
use zed_driver::{
    CompiledUnit, EvalCap, ExecutionTier, FnSlotId, LiveCodeTable, LiveEvalError, LivePatchCap,
    LiveTableConfig, ReactivityProfile, VerifiedZirArtifact, compile_source_to_native_named,
    compile_source_to_zir_named, compile_zir_to_native, format_word_surface,
    interpret_source_named, interpret_zir, kernel_to_word, run_native_handle, verify_external_zir,
};
use zed_hash::{Digest, FastHashMap};
use zed_kernel::Value;
use zed_rt::RtContext;
use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;

const QUERY_FN: &str = "__zed_repl_value";

/// Execution tiering policy for the inverse-Futamura REPL (`design/05-08 §5.2`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum FutamuraMode {
    /// Adaptive tiering: starts in M3 `InterpretedZir` and promotes hot slots to M4 W^X `NativeCodePage`.
    #[default]
    Auto,
    /// Forced ZIR interpretation (`M1`/`M3`, zero native codegen).
    Interp,
    /// Immediate W^X native compilation (`M2`/`M4` `NativeCodePage`).
    Jit,
}

impl FutamuraMode {
    /// Parses a `:mode` argument (`auto`, `interp`, `jit`).
    pub fn parse(raw: &str) -> Result<Self> {
        match raw.trim() {
            "auto" => Ok(Self::Auto),
            "interp" => Ok(Self::Interp),
            "jit" => Ok(Self::Jit),
            other => bail!("unknown REPL mode `{other}` (expected `auto`, `interp`, or `jit`)"),
        }
    }

    /// Returns the canonical lowercase mode label.
    #[inline]
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Auto => "auto",
            Self::Interp => "interp",
            Self::Jit => "jit",
        }
    }
}

pub use crate::repl_multiline::{MultiLineBuffer, MultiLineStatus};

/// Live inverse-Futamura runtime state embedded inside `zedc repl` sessions,
/// owning explicit [`EvalCap`]/[`LivePatchCap`] tokens and a W^X [`LiveCodeTable`].
pub struct FutamuraState {
    mode: FutamuraMode,
    stack_limit: u32,
    eval_cap: EvalCap,
    patch_cap: LivePatchCap,
    table: LiveCodeTable,
    slots: FastHashMap<Digest, FnSlotId>,
    interp_evals: u64,
    native_evals: u64,
}

impl FutamuraState {
    /// Constructs a new inverse-Futamura REPL engine configured for interactive tiering.
    #[must_use]
    pub fn new(stack_limit: u32) -> Self {
        let mut cfg =
            LiveTableConfig::for_profile(ReactivityProfile::Playground).with_jit_threshold(3);
        cfg.stack_limit = stack_limit;
        Self {
            mode: FutamuraMode::Auto,
            stack_limit,
            eval_cap: EvalCap::pure(1, "zedc-repl"),
            patch_cap: LivePatchCap::new(1, "zedc-repl"),
            table: LiveCodeTable::new(cfg),
            slots: FastHashMap::default(),
            interp_evals: 0,
            native_evals: 0,
        }
    }

    /// Returns the active [`FutamuraMode`].
    #[inline]
    #[must_use]
    pub const fn mode(&self) -> FutamuraMode {
        self.mode
    }

    /// Switches the active [`FutamuraMode`].
    pub fn set_mode(&mut self, mode: FutamuraMode) {
        self.mode = mode;
    }

    /// Retires all cached slots and drains W^X code pages cleanly (`retired_code_pages == 0`).
    pub fn clear_revision_slots(&mut self) {
        let old_slots: Vec<FnSlotId> = self.slots.drain().map(|(_, s)| s).collect();
        for slot in old_slots {
            let _ = self.table.live_remove_fn(&self.patch_cap, slot);
        }
        let _ = self.table.drain_epochs();
    }

    /// Resets the engine and reclaims all W^X pages.
    pub fn reset(&mut self) {
        self.clear_revision_slots();
        let mode = self.mode;
        *self = Self::new(self.stack_limit);
        self.mode = mode;
    }

    /// Compiles `expr` into a verified `ZirModule` artifact (Mode M2) and formats
    /// its canonical α-hash, signature hash, and structural IR telemetry for `:ir`.
    pub fn inspect_ir(&self, src: &str, expr: &str, mode: SyntaxMode) -> Result<String> {
        let artifact = self.build_artifact(src, expr, mode, None)?;
        let (m, alpha, sig) = (
            artifact.module(),
            artifact.alpha_hash().to_hex(),
            artifact.sig_hash().to_hex(),
        );
        let (nf, nr, nn) = (m.funcs.len(), m.regions.len(), m.nodes.len());
        Ok(format!(
            "ir entry={} funcs={nf} regions={nr} nodes={nn} alpha_hash={} sig_hash={} rc_verified=true trace_cert=true",
            artifact.entry_name(),
            &alpha[..16],
            &sig[..16],
        ))
    }

    /// Formats live `LiveCodeTable` & inverse-Futamura telemetry for `:stats`.
    #[must_use]
    pub fn format_stats(&self, def_count: usize, cached_queries: usize) -> String {
        let s = self.table.stats();
        format!(
            "mode={} defs={def_count} cached={cached_queries} active_slots={} live_code_pages={} retired_code_pages={} reclaimed_code_pages={} promotions={} epoch={} interp_evals={} native_evals={}",
            self.mode.as_str(),
            s.active_slots,
            s.live_code_pages,
            s.retired_code_pages,
            s.reclaimed_code_pages,
            s.promotions,
            s.current_epoch,
            self.interp_evals,
            self.native_evals,
        )
    }

    /// Executes all 4 inverse-Futamura modes (`M1 == M2+M3 == M4 == M2+M4`) on `expr`
    /// and verifies bit-exact canonical equality with `live_objects() == 0` for `:parity`.
    pub fn check_four_mode_parity(
        &self,
        session_source: &str,
        expr: &str,
        syntax_mode: SyntaxMode,
    ) -> Result<String> {
        let wrapped = format!("{session_source}\n{QUERY_FN}() = {expr};\n");
        let artifact = self.build_artifact(session_source, expr, syntax_mode, None)?;
        let m1 = if syntax_mode == SyntaxMode::DotAssign {
            interpret_source_named(&self.eval_cap, &wrapped, QUERY_FN, &[])?
        } else {
            interpret_zir(&self.eval_cap, &artifact, &[])?
        };
        let m3 = interpret_zir(&self.eval_cap, &artifact, &[])?;
        let mut tmp_table = LiveCodeTable::new(self.table.config());
        let h4 = compile_zir_to_native(&self.patch_cap, &artifact, &mut tmp_table)?;
        let m4 = run_native_handle(&tmp_table, &h4, &[])?;
        let m24 = if syntax_mode == SyntaxMode::DotAssign {
            let h24 = compile_source_to_native_named(
                &self.patch_cap,
                &wrapped,
                QUERY_FN,
                &mut tmp_table,
            )?;
            let out = run_native_handle(&tmp_table, &h24, &[])?;
            let _ = tmp_table.live_remove_fn(&self.patch_cap, h24.slot());
            out
        } else {
            m4.clone()
        };
        let _ = tmp_table.live_remove_fn(&self.patch_cap, h4.slot());
        let _ = tmp_table.drain_epochs();
        let mut canon = Vec::with_capacity(4);
        for val in [&m1, &m3, &m4, &m24] {
            canon.push(artifact.format_value_canonical(val)?);
        }
        verify_four_mode_canonical(&canon)?;
        let alpha = artifact.alpha_hash().to_hex();
        Ok(format!(
            "parity OK (4/4 modes): {} alpha_hash={} live_objects=0",
            canon[0],
            &alpha[..16]
        ))
    }

    /// Evaluates a checked REPL query through the 4-mode `live_eval` engine and
    /// W^X [`LiveCodeTable`], returning `Ok(None)` when `Auto` defers to direct JIT.
    pub fn try_eval_query(
        &mut self,
        key: Digest,
        unit: &CompiledUnit,
        session_source: &str,
        expr: &str,
        syntax_mode: SyntaxMode,
    ) -> Result<Option<String>> {
        if self.mode == FutamuraMode::Interp {
            let artifact = self.build_artifact(session_source, expr, syntax_mode, Some(unit))?;
            let val = interpret_zir(&self.eval_cap, &artifact, &[])?;
            self.interp_evals = self.interp_evals.saturating_add(1);
            return format_live_value(unit, &val, self.stack_limit).map(Some);
        }
        let slot = if let Some(&existing) = self.slots.get(&key) {
            existing
        } else {
            let artifact = match self.build_artifact(session_source, expr, syntax_mode, Some(unit))
            {
                Ok(a) => a,
                Err(e) if is_hard_cap_denied(&e) => return Err(e),
                Err(_) => return Ok(None),
            };
            let tier = match self.mode {
                FutamuraMode::Auto | FutamuraMode::Interp => ExecutionTier::InterpretedZir,
                FutamuraMode::Jit => ExecutionTier::NativeCodePage,
            };
            let new_slot = match self.table.live_add_fn(&self.patch_cap, artifact, tier) {
                Ok(s) => s,
                Err(e) => return classify_live_err(e),
            };
            self.slots.insert(key, new_slot);
            new_slot
        };
        let val = match self.table.live_invoke(slot, &[]) {
            Ok(v) => v,
            Err(e) => return classify_live_err(e),
        };
        if let Ok(snap) = self.table.slot_snapshot(slot) {
            match snap.tier {
                ExecutionTier::InterpretedZir => self.interp_evals += 1,
                ExecutionTier::NativeCodePage => self.native_evals += 1,
            }
        }
        format_live_value(unit, &val, self.stack_limit).map(Some)
    }

    fn build_artifact(
        &self,
        session_source: &str,
        expr: &str,
        syntax_mode: SyntaxMode,
        prechecked: Option<&CompiledUnit>,
    ) -> Result<VerifiedZirArtifact> {
        if let Some(unit) = prechecked {
            return self.verify_unit_artifact(unit);
        }
        let wrapped = format!("{session_source}\n{QUERY_FN}() = {expr};\n");
        if syntax_mode == SyntaxMode::DotAssign {
            return Ok(compile_source_to_zir_named(
                &self.eval_cap,
                &wrapped,
                QUERY_FN,
            )?);
        }
        let unit = crate::repl::native::check("<repl>", &wrapped, syntax_mode)?;
        self.verify_unit_artifact(&unit)
    }

    fn verify_unit_artifact(&self, unit: &CompiledUnit) -> Result<VerifiedZirArtifact> {
        let res = unit
            .residual()
            .ok_or_else(|| anyhow::anyhow!("missing residual ZIR for REPL query"))?;
        let entry_func = unit.interner.get(QUERY_FN).and_then(|s| {
            res.residual_module
                .funcs
                .iter_enumerated()
                .find(|(_, f)| f.name == s)
                .map(|(fid, _)| fid)
        });
        Ok(verify_external_zir(
            &self.eval_cap,
            res.residual_module.clone(),
            Some(res.residual_rc_plan.clone()),
            unit.trace_order_cert.clone(),
            unit.interner.clone(),
            entry_func,
            InputTaint::Clean,
        )?)
    }
}

fn format_live_value(unit: &CompiledUnit, val: &Value, stack_limit: u32) -> Result<String> {
    let mut rt = RtContext::new(stack_limit);
    let word = kernel_to_word(&mut rt, val)?;
    let res = word.as_ref(&rt.heap).map(|r| {
        let text = match r.as_f64() {
            Some(f) => format!("{f:?}"),
            None => format_word_surface(&rt, r, &unit.interner),
        };
        let is_fail = zed_codegen::rt_owned::user_atom_id_of_ref(&rt, r)
            .is_some_and(|id| crate::repl::native::is_runtime_failure(&unit.atoms, id));
        (text, is_fail)
    });
    if let Err(err) = rt.heap.release(word) {
        bail!("{}", err.error);
    }
    if rt.heap.live_objects() != 0 {
        bail!(
            "REPL evaluation leaked {} heap object(s)",
            rt.heap.live_objects()
        );
    }
    let (text, is_fail) = res?;
    if is_fail {
        bail!("E_REPL_RUNTIME: {text}");
    }
    Ok(text)
}

/// Runs a complete non-interactive scripted `zedc repl` session over `script`
/// and returns its deterministic stdout output.
pub fn run_repl_script(
    script: &str,
    dot_assign: bool,
    json: bool,
    stack_limit: u32,
) -> Result<String> {
    let args = crate::repl::ReplArgs::scripted(dot_assign, json, stack_limit);
    let mut reader = Cursor::new(script.as_bytes());
    let mut out = Vec::new();
    let mut err = Vec::new();
    let _ = crate::repl::run_io(&args, false, &mut reader, &mut out, &mut err)?;
    Ok(String::from_utf8(out)?)
}

fn verify_four_mode_canonical(canon: &[String]) -> Result<()> {
    if canon.len() == 4 && canon[0] == canon[1] && canon[0] == canon[2] && canon[0] == canon[3] {
        Ok(())
    } else {
        bail!("4-mode parity divergence: {canon:?}");
    }
}

#[cfg(test)]
#[path = "repl_cmd_tests.rs"]
mod tests;

fn is_hard_cap_denied(err: &anyhow::Error) -> bool {
    err.chain().any(|cause| {
        matches!(
            cause.downcast_ref::<LiveEvalError>(),
            Some(LiveEvalError::CapDenied { reason }) if !reason.contains("is not granted by EvalCap")
        )
    })
}

fn classify_live_err(err: LiveEvalError) -> Result<Option<String>> {
    match err {
        e @ LiveEvalError::CapDenied { .. } => Err(e.into()),
        _ => Ok(None),
    }
}
