//! Mandatory pre-splice verification, capability-grant containment, security
//! isolation, and artifact compilation (`design/05-08` Rule 3).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_codegen::AtomTable;
use zed_hash::Digest;
use zed_intern::Interner;
use zed_kernel::BuiltinAtoms;
use zed_stage::extract_staged_bta_seeds;
use zed_stage::rt_compile::InputTaint;
use zed_syntax::SyntaxMode;
use zed_verify::{TraceOrderCert, verify_trace_order_cert};
use zed_zir::{
    DdgEdgeRank, FuncId, ModuleRcPlan, NodeKind, RegionKind, ValueOrigin, ZirModule,
    alpha_hash_module, decode_binary, plan_module_rc, validate_module, verify_rc_balance,
};

use crate::ddg_emit::emit_module_ddg_ranks;
use crate::diag_bridge::DiagFormat;
use crate::live_eval::cap::EvalCap;
use crate::live_eval::sig_hash::compute_entry_sig_hash;
pub(crate) use crate::live_eval::table::SharedUnitRegSpec;
use crate::live_eval::types::{
    LiveEvalError, VerifiedZirArtifact, invalid_zir_err, map_invalid_zir_err as map_invalid_zir,
    unwrap_live_binary_envelope,
};
use crate::pipeline::{CompileConfig, compile_source_with_mode};
use crate::prelude::PRELUDE_MANGLE_PREFIX;

/// Compiles `src` through Zed's single shared front-end (`SyntaxMode::DotAssign`)
/// and produces a verified, capability-checked [`VerifiedZirArtifact`].
pub(crate) fn compile_verified_artifact(
    cap: &EvalCap,
    src: &str,
    entry_name: Option<&str>,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    compile_verified_artifact_with_mode(cap, src, entry_name, SyntaxMode::DotAssign)
}

/// Compiles `src` under explicit [`SyntaxMode`] (`Legacy` or `DotAssign`) into a
/// verified, capability-checked [`VerifiedZirArtifact`].
pub(crate) fn compile_verified_artifact_with_mode(
    cap: &EvalCap,
    src: &str,
    entry_name: Option<&str>,
    mode: SyntaxMode,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    cap.validate(cap.max_limits)?;
    let cfg = CompileConfig {
        stage_limits: cap.max_limits,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode("live_eval.zed", src, cfg, mode).map_err(|e| {
        LiveEvalError::CompileFailed {
            error_count: 1,
            rendered: e.to_string(),
        }
    })?;
    finalize_unit_artifact(cap, &unit, entry_name, None)
}

/// Builds a verified [`VerifiedZirArtifact`] for one entry `FuncId` from an already-compiled
/// error-free [`crate::CompiledUnit`] without re-running the frontend (`O(1)` per changed slot).
pub(crate) fn build_artifact_from_compiled_unit(
    cap: &EvalCap,
    unit: &crate::CompiledUnit,
    entry_func: FuncId,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    cap.validate(cap.max_limits)?;
    finalize_unit_artifact(cap, unit, None, Some(entry_func))
}

fn finalize_unit_artifact(
    cap: &EvalCap,
    unit: &crate::CompiledUnit,
    entry_name: Option<&str>,
    explicit_func: Option<FuncId>,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    if unit.has_errors() {
        return Err(LiveEvalError::CompileFailed {
            error_count: unit.diagnostics.error_count(),
            rendered: unit.render_diagnostics(DiagFormat::Plain),
        });
    }
    let seeds = extract_staged_bta_seeds(&unit.staged, &unit.interner);
    let uses_secret = !seeds.cryptosafe_funcs.is_empty()
        || !seeds.secret_params.is_empty()
        || !seeds.secret_values.is_empty();
    let inferred = if !seeds.untrusted_params.is_empty() || !seeds.untrusted_values.is_empty() {
        InputTaint::Untrusted
    } else {
        InputTaint::Clean
    };
    let effective_taint = cap.source_taint.max(inferred);
    let (mut module, rc_plan, mut cert) =
        select_compiled_zir(unit, entry_name, explicit_func.is_none())?;
    normalize_par_bool_ddg_ranks(&mut module, &mut cert, &unit.interner)?;
    let entry_func = match explicit_func {
        Some(f) if module.funcs.get(f).is_some() => f,
        Some(f) => return Err(invalid_zir_err(format!("entry function {f} out of bounds"))),
        None => select_entry_func(&module, &unit.interner, entry_name)?,
    };
    let mut interner = unit.interner.clone();
    let kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    finalize_verified_artifact(
        cap,
        module,
        rc_plan,
        cert,
        interner,
        unit.atoms,
        kernel_atoms,
        entry_func,
        uses_secret,
        effective_taint,
    )
}

/// Verifies an externally constructed, `mix`-specialized, or runtime-assembled
/// `ZirModule` fail-closed before execution or W^X splicing.
pub(crate) fn build_external_artifact(
    cap: &EvalCap,
    module: ZirModule,
    rc_plan: Option<ModuleRcPlan>,
    cert: Option<TraceOrderCert>,
    interner: Interner,
    entry_func: Option<FuncId>,
    source_taint: InputTaint,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    build_external_artifact_inner(
        cap,
        module,
        rc_plan,
        cert,
        interner,
        entry_func,
        source_taint,
        false,
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal external/binary ZIR verifier preserving envelope security flags"
)]
fn build_external_artifact_inner(
    cap: &EvalCap,
    mut module: ZirModule,
    rc_plan: Option<ModuleRcPlan>,
    cert: Option<TraceOrderCert>,
    mut interner: Interner,
    entry_func: Option<FuncId>,
    source_taint: InputTaint,
    envelope_uses_secret: bool,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    cap.validate(cap.max_limits)?;
    validate_module(&module).map_err(map_invalid_zir)?;
    let plan = match rc_plan {
        Some(p) => p,
        None => plan_module_rc(&module).map_err(map_invalid_zir)?,
    };
    let trace_cert = match cert {
        Some(c) => c,
        None => {
            let mut emitted =
                emit_module_ddg_ranks(&mut module, &interner).map_err(map_invalid_zir)?;
            normalize_par_bool_ddg_ranks(&mut module, &mut emitted, &interner)?;
            emitted
        }
    };
    let atoms = AtomTable::from_interner(&mut interner);
    let kernel_atoms = BuiltinAtoms::from_interner(&mut interner);
    let fid = match entry_func {
        Some(f) if module.funcs.get(f).is_some() => f,
        Some(f) => return Err(invalid_zir_err(format!("entry function {f} out of bounds"))),
        None => select_entry_func(&module, &interner, None)?,
    };
    let uses_secret = envelope_uses_secret || module_has_cryptosafe_marker(&module);
    let effective_taint = cap.source_taint.max(source_taint);
    finalize_verified_artifact(
        cap,
        module,
        plan,
        trace_cert,
        interner,
        atoms,
        kernel_atoms,
        fid,
        uses_secret,
        effective_taint,
    )
}

/// Decodes an authenticated live-eval binary envelope or raw `codec_bin` ZIR
/// payload and verifies it fail-closed.
pub(crate) fn build_binary_artifact(
    cap: &EvalCap,
    bytes: &[u8],
    mut interner: Interner,
    cert: Option<TraceOrderCert>,
    source_taint: InputTaint,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    let (raw_zir, env_uses_secret, env_taint) = unwrap_live_binary_envelope(bytes)?;
    let module = decode_binary(raw_zir, &mut interner)
        .map_err(|e| invalid_zir_err(format!("binary ZIR decode failed: {e}")))?;
    build_external_artifact_inner(
        cap,
        module,
        None,
        cert,
        interner,
        None,
        source_taint.max(env_taint),
        env_uses_secret,
    )
}

/// Re-verifies a [`VerifiedZirArtifact`] against `cap` (`validate_module`,
/// `verify_rc_balance`, `verify_trace_order_cert`, port grant containment, and
/// taint/secret isolation) before interpretation or native W^X splicing.
pub(crate) fn reverify_artifact_for_cap(
    cap: &EvalCap,
    artifact: &VerifiedZirArtifact,
) -> Result<(), LiveEvalError> {
    cap.validate(cap.max_limits)?;
    let (actual_alpha, used_ports) = verify_module_invariants(
        cap,
        &artifact.module,
        &artifact.rc_plan,
        &artifact.trace_order_cert,
        &artifact.interner,
        artifact.uses_secret_or_cryptosafe,
        artifact.source_taint,
    )?;
    if actual_alpha != artifact.alpha_hash {
        return Err(invalid_zir_err(
            "artifact alpha_hash does not match canonical ZIR digest",
        ));
    }
    if used_ports != artifact.used_ports {
        return Err(invalid_zir_err("artifact used_ports mismatch"));
    }
    Ok(())
}

#[expect(
    clippy::too_many_arguments,
    reason = "internal constructor consolidating verified ZIR, RC plan, cert, interner, atoms, and security metadata"
)]
fn finalize_verified_artifact(
    cap: &EvalCap,
    module: ZirModule,
    rc_plan: ModuleRcPlan,
    trace_order_cert: TraceOrderCert,
    interner: Interner,
    atoms: AtomTable,
    kernel_atoms: BuiltinAtoms,
    entry_func: FuncId,
    uses_secret_or_cryptosafe: bool,
    source_taint: InputTaint,
) -> Result<VerifiedZirArtifact, LiveEvalError> {
    let (alpha_hash, used_ports) = verify_module_invariants(
        cap,
        &module,
        &rc_plan,
        &trace_order_cert,
        &interner,
        uses_secret_or_cryptosafe,
        source_taint,
    )?;
    let Some(fdef) = module.funcs.get(entry_func) else {
        return Err(invalid_zir_err(format!(
            "missing entry function {entry_func}"
        )));
    };
    let entry_name = interner.resolve(fdef.name).unwrap_or("<anon>").to_owned();
    let param_count = module.regions.get(fdef.body).map_or(0, |r| r.params.len());
    let sig_hash = compute_entry_sig_hash(
        &module,
        entry_func,
        &used_ports,
        uses_secret_or_cryptosafe,
        &interner,
    );
    Ok(VerifiedZirArtifact {
        module,
        rc_plan,
        trace_order_cert,
        interner,
        atoms,
        kernel_atoms,
        entry_func,
        entry_name,
        param_count,
        sig_hash,
        alpha_hash,
        used_ports,
        uses_secret_or_cryptosafe,
        source_taint,
    })
}

fn verify_module_invariants(
    cap: &EvalCap,
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    cert: &TraceOrderCert,
    interner: &Interner,
    uses_secret: bool,
    artifact_taint: InputTaint,
) -> Result<(Digest, BTreeSet<String>), LiveEvalError> {
    validate_module(module).map_err(|e| invalid_zir_err(format!("validate_module failed: {e}")))?;
    let used_ports = collect_used_ports(module, interner);
    enforce_security_and_grants(cap, &used_ports, uses_secret, artifact_taint)?;
    verify_rc_balance(module, rc_plan).map_err(map_invalid_zir)?;
    let _report = verify_trace_order_cert(module, cert, interner).map_err(map_invalid_zir)?;
    let alpha_hash = alpha_hash_module(module, interner).map_err(map_invalid_zir)?;
    Ok((alpha_hash, used_ports))
}

fn cap_denied(reason: impl Into<String>) -> LiveEvalError {
    LiveEvalError::CapDenied {
        reason: reason.into(),
    }
}

fn enforce_security_and_grants(
    cap: &EvalCap,
    used_ports: &BTreeSet<String>,
    uses_secret: bool,
    artifact_taint: InputTaint,
) -> Result<(), LiveEvalError> {
    let effective_taint = cap.source_taint.max(artifact_taint);
    if effective_taint == InputTaint::Untrusted && uses_secret {
        return Err(cap_denied(
            "#untrusted source/ZIR is forbidden from accessing #secret or @cryptosafe",
        ));
    }
    if uses_secret && !cap.allow_secret_access {
        return Err(cap_denied(
            "EvalCap does not authorize #secret or @cryptosafe execution",
        ));
    }
    if effective_taint == InputTaint::Untrusted && !used_ports.is_empty() {
        return Err(cap_denied(
            "#untrusted source/ZIR is forbidden from performing port I/O",
        ));
    }
    for port in used_ports {
        if !cap.allowed_ports.contains(port) {
            return Err(cap_denied(format!(
                "port `{port}` is not granted by EvalCap"
            )));
        }
    }
    Ok(())
}

fn select_compiled_zir(
    unit: &crate::CompiledUnit,
    entry_name: Option<&str>,
    prefer_residual: bool,
) -> Result<(ZirModule, ModuleRcPlan, TraceOrderCert), LiveEvalError> {
    if prefer_residual
        && let (Some(res), Some(cert)) = (unit.residual(), unit.trace_order_cert.as_ref())
    {
        let has_named = entry_name.is_none_or(|name| {
            res.residual_module
                .funcs
                .iter_enumerated()
                .any(|(_, f)| unit.interner.resolve(f.name) == Some(name))
        });
        if has_named {
            return Ok((
                res.residual_module.clone(),
                res.residual_rc_plan.clone(),
                cert.clone(),
            ));
        }
    }
    let elab = unit
        .elaborated()
        .ok_or_else(|| invalid_zir_err("compiled unit lacked elaborated ZIR"))?;
    let cert = unit
        .pre_spec_trace_order_cert
        .clone()
        .ok_or_else(|| invalid_zir_err("compiled unit lacked TraceOrderCert"))?;
    Ok((elab.module.clone(), elab.rc_plan.clone(), cert))
}

fn select_entry_func(
    module: &ZirModule,
    interner: &Interner,
    entry_name: Option<&str>,
) -> Result<FuncId, LiveEvalError> {
    if let Some(name) = entry_name {
        return module
            .funcs
            .iter_enumerated()
            .find(|(_, f)| interner.resolve(f.name) == Some(name))
            .map(|(fid, _)| fid)
            .ok_or_else(|| {
                invalid_zir_err(format!("entry function `{name}` not found in ZIR module"))
            });
    }
    if let Some(fid) = module.entry
        && module.funcs.get(fid).is_some()
    {
        return Ok(fid);
    }
    if let Some((fid, _)) = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| interner.resolve(f.name) == Some("main"))
    {
        return Ok(fid);
    }
    module
        .funcs
        .iter_enumerated()
        .rev()
        .find(|(_, f)| {
            interner
                .resolve(f.name)
                .is_none_or(|n| !n.starts_with(PRELUDE_MANGLE_PREFIX))
        })
        .map(|(fid, _)| fid)
        .ok_or_else(|| invalid_zir_err("ZIR module contains no callable entry function"))
}

fn collect_used_ports(module: &ZirModule, interner: &Interner) -> BTreeSet<String> {
    let mut ports = BTreeSet::new();
    for (_, node) in module.nodes.iter_enumerated() {
        if let NodeKind::PortCall { port, .. } = node.kind {
            let name = interner
                .resolve(port)
                .map_or_else(|| format!("port#{}", port.0), str::to_owned);
            ports.insert(name);
        }
    }
    ports
}

pub(super) fn module_has_cryptosafe_marker(module: &ZirModule) -> bool {
    module.nodes.iter_enumerated().any(|(_, n)| {
        matches!(
            n.kind,
            NodeKind::ParBool {
                full_scan: true,
                ..
            }
        )
    }) || module.par_fork_plans.iter().any(|p| p.cryptosafe)
        || module
            .theta_plans
            .iter()
            .any(|p| p.key_only_split.cryptosafe_padded_bound.is_some())
}

fn normalize_par_bool_ddg_ranks(
    module: &mut ZirModule,
    cert: &mut TraceOrderCert,
    interner: &Interner,
) -> Result<(), LiveEvalError> {
    let mut changed = false;
    for entry in &mut module.ddg_ranks {
        if entry.edge_rank != DdgEdgeRank::Tier2BranchInduced {
            continue;
        }
        let is_pb = module.values.get(entry.value).is_some_and(|vdef| {
            module
                .regions
                .get(vdef.region)
                .is_some_and(|r| r.kind == RegionKind::ParBoolBranch)
                || matches!(
                    vdef.origin,
                    ValueOrigin::NodeOutput { node, .. }
                        if module.nodes.get(node).is_some_and(|n| matches!(n.kind, NodeKind::ParBool { .. }))
                )
        });
        if is_pb {
            entry.edge_rank = DdgEdgeRank::Tier1Static;
            changed = true;
        }
    }
    if changed {
        let alpha = alpha_hash_module(module, interner).map_err(map_invalid_zir)?;
        *cert = TraceOrderCert::new(
            alpha,
            cert.disjoint_witnesses.clone(),
            cert.hyperplane_witnesses.clone(),
            cert.termination_certs.clone(),
        );
    }
    Ok(())
}
