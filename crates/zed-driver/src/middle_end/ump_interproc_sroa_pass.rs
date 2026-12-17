//! Release middle-end bridge for UMP-3A certified inter-procedural SROA
//! (`zed_opt::interproc_sroa::sroa_interproc_aggregates`) certified fail-closed by
//! `zed_verify::verify_interproc_sroa_cert` (`Grade::Proved`) and
//! `zed_verify::verify_memory_plan_cert`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::interproc_sroa::{
    InterprocSroaConfig, InterprocSroaError, InterprocSroaResult, sroa_interproc_aggregates,
};
use zed_verify::{
    InterprocSroaEntry, InterprocSroaEntryKind, verify_interproc_sroa_cert_with_mode,
};
use zed_zir::{FuncId, ModuleRcPlan, NodeKind, RegionId, ZirModule};

use super::MiddleEndReport;
use super::ump_rc_spec_pass::finalize_rc_spec_candidate;
use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Injectable UMP-3A inter-procedural SROA hook (used by fail-closed tamper tests).
pub type InterprocSroaFn = fn(
    &mut ZirModule,
    &Interner,
    &InterprocSroaConfig,
) -> Result<InterprocSroaResult, InterprocSroaError>;

/// Runs certified inter-procedural SROA (`UMP-3A`) in `MiddleEndLevel::Release`,
/// skipped under `@fuel(n)` (`!allow_rec_transform`) or `@cryptosafe` isolation.
pub(super) fn run_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    run_ump_interproc_sroa_pass(opt, rc, interner, allow_rec_transform, report)
}

pub(super) fn run_ump_interproc_sroa_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    run_ump_interproc_sroa_pass_with(
        opt,
        rc,
        interner,
        allow_rec_transform,
        report,
        sroa_interproc_aggregates,
    )
}

/// Runs UMP-3A inter-procedural SROA with an injectable `sroa_fn`; every tiny-TCB
/// `zed-verify` check runs unconditionally so tampered rewrites fail closed.
pub fn run_ump_interproc_sroa_pass_with(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
    sroa_fn: InterprocSroaFn,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    let mut candidate = opt.clone();
    // Cap scalarized aggregate width at 3 fields so widened multi-return
    // `CallConv::Tail` signatures stay within Cranelift's register-return ABI.
    let cfg = InterprocSroaConfig {
        max_fields: 3,
        closed_world: opt.entry.is_some(),
        ..InterprocSroaConfig::release()
    };
    let out = match sroa_fn(&mut candidate, interner, &cfg) {
        Ok(v) => v,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump interproc_sroa failed: {e}"
            )));
        }
    };
    if !out.stats.changed() {
        return Ok(false);
    }
    let Some(cert) = out.cert.as_ref() else {
        return Err(DriverError::Runtime(
            "ump interproc_sroa_cert missing for changed module".to_owned(),
        ));
    };
    let cert_report = match verify_interproc_sroa_cert_with_mode(
        opt,
        &candidate,
        interner,
        cert,
        cfg.closed_world,
    ) {
        Ok(r) => r,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump interproc_sroa_cert rejected: {e}"
            )));
        }
    };
    ensure_proved_grade(cert_report.grade)?;
    if has_incompatible_return_abi(&candidate, &cert.entries) {
        return Ok(false);
    }
    let had_ddg = !opt.ddg_ranks.is_empty();
    let (final_mod, new_rc) = finalize_rc_spec_candidate(candidate, interner, had_ddg)?;
    report.ump_sroa_funcs_rewritten += count_distinct_funcs(&cert.entries);
    report.ump_sroa_aggregates_eliminated += out.stats.allocations_eliminated;
    *opt = final_mod;
    *rc = new_rc;
    Ok(true)
}

fn count_distinct_funcs(entries: &[InterprocSroaEntry]) -> usize {
    let mut count = 0usize;
    let mut prev = None;
    for entry in entries {
        if prev != Some(entry.func) {
            count += 1;
            prev = Some(entry.func);
        }
    }
    count
}

fn has_incompatible_return_abi(module: &ZirModule, entries: &[InterprocSroaEntry]) -> bool {
    const MAX_TAIL_RETURN_REGS: usize = 3;
    entries.iter().any(|entry| {
        matches!(entry.kind, InterprocSroaEntryKind::Return { .. })
            && !is_leaf_multi_return_safe(module, entry.func, MAX_TAIL_RETURN_REGS)
    })
}

fn is_leaf_multi_return_safe(module: &ZirModule, fid: FuncId, max_regs: usize) -> bool {
    module.funcs.get(fid).is_some_and(|func| {
        module.regions.get(func.body).is_some_and(|body| {
            body.results.len() <= max_regs && !region_contains_apply(module, func.body)
        })
    })
}

fn region_contains_apply(module: &ZirModule, root: RegionId) -> bool {
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        for reg in module.regions.get(rid).as_slice() {
            for &nid in &reg.nodes {
                for node in module.nodes.get(nid).as_slice() {
                    match node.kind {
                        NodeKind::Apply { .. } => return true,
                        NodeKind::ElseHandle {
                            body,
                            arms,
                            default_arm,
                        } => {
                            stack.push(body);
                            for arm in module.else_arms(arms).unwrap_or(&[]) {
                                stack.push(arm.handler);
                            }
                            if let Some(def) = default_arm {
                                stack.push(def);
                            }
                        }
                        NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => {
                            stack.push(body);
                        }
                        NodeKind::Gamma { branches }
                        | NodeKind::ParBool { branches, .. }
                        | NodeKind::ParFork { branches, .. }
                        | NodeKind::DagSchedule {
                            chunks: branches, ..
                        } => {
                            stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]))
                        }
                        _ => {}
                    }
                }
            }
        }
    }
    false
}
