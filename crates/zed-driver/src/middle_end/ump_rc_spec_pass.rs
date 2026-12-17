//! Release middle-end bridge for UMP-2 polyvariant Perceus ownership specialization
//! (`zed_opt::rc_specialize::specialize_rc_ownership`) certified fail-closed by
//! `zed_verify::verify_rc_spec_cert` (`Grade::Proved`) and `zed_verify::verify_memory_plan_cert`.

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::rc_specialize::{RcSpecConfig, RcSpecError, RcSpecResult, specialize_rc_ownership};
use zed_verify::{
    build_memory_plan_cert, find_multi_use_unique_values, verify_memory_plan_cert,
    verify_rc_spec_cert,
};
use zed_zir::{AliasClass, ModuleRcPlan, ZirModule, plan_static_memory};

use super::{MiddleEndReport, validate_and_plan_rc};
use crate::DriverError;
use crate::oracle_opt::ensure_proved_grade;

/// Injectable UMP-2 specialization hook (used by fail-closed tamper tests).
pub type RcSpecFn = fn(&ZirModule, &Interner, &RcSpecConfig) -> Result<RcSpecResult, RcSpecError>;

/// Runs certified polyvariant Perceus RC ownership specialization (`UMP-2`) in
/// `MiddleEndLevel::Release`, skipped under `@fuel(n)` (`!allow_rec_transform`)
/// or `@cryptosafe` isolation.
pub(super) fn run_ump_rc_spec_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    run_ump_rc_spec_pass_with(
        opt,
        rc,
        interner,
        allow_rec_transform,
        report,
        specialize_rc_ownership,
    )
}

/// Runs UMP-2 RC specialization with an injectable `spec_fn`; every tiny-TCB
/// `zed-verify` check runs unconditionally so tampered clones fail closed.
pub fn run_ump_rc_spec_pass_with(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
    spec_fn: RcSpecFn,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    downgrade_conflicting_unique_in_place(opt);
    let out = match spec_fn(opt, interner, &RcSpecConfig::release()) {
        Ok(v) => v,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump rc_specialize failed: {e}"
            )));
        }
    };
    if out.stats.functions_specialized == 0 {
        return Ok(false);
    }
    let cert_report = match verify_rc_spec_cert(opt, &out.module, interner, &out.cert) {
        Ok(r) => r,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump rc_spec_cert rejected: {e}"
            )));
        }
    };
    ensure_proved_grade(cert_report.grade)?;
    let had_ddg = !opt.ddg_ranks.is_empty();
    let (candidate, new_rc) = finalize_rc_spec_candidate(out.module, interner, had_ddg)?;
    report.ump_rc_clones_emitted += out.stats.functions_specialized;
    *opt = candidate;
    *rc = new_rc;
    Ok(true)
}

/// Re-emits DDG ranks (when present), validates ZIR + Perceus RC, and certifies
/// the resulting [`zed_zir::StaticMemoryPlan`] (`Grade::Proved`), failing closed
/// on any structural or certificate error.
pub fn finalize_rc_spec_candidate(
    mut candidate: ZirModule,
    interner: &Interner,
    had_ddg: bool,
) -> Result<(ZirModule, ModuleRcPlan), DriverError> {
    if had_ddg {
        crate::ddg_emit::emit_module_ddg_ranks(&mut candidate, interner)?;
    }
    let new_rc = validate_and_plan_rc(&mut candidate)?;
    downgrade_conflicting_unique_in_place(&mut candidate);
    certify_ump_memory_plan(&candidate, interner, &new_rc)?;
    Ok((candidate, new_rc))
}

/// Builds and independently verifies a [`zed_zir::StaticMemoryPlan`] certificate
/// (`Grade::Proved`) for `candidate` against `rc`, failing closed on any mismatch.
pub fn certify_ump_memory_plan(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
) -> Result<(), DriverError> {
    let (mem_plan, mp_cert) = match build_plan_and_cert(candidate, interner, rc) {
        Ok(pair) => pair,
        Err(e) => return Err(DriverError::Runtime(format!("ump memory_plan failed: {e}"))),
    };
    verify_ump_memory_plan_cert(candidate, interner, rc, &mem_plan, &mp_cert)
}

fn build_plan_and_cert(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
) -> Result<(zed_zir::StaticMemoryPlan, zed_verify::MemoryPlanCert), Box<dyn std::error::Error>> {
    let mem_plan = plan_static_memory(candidate, rc)?;
    let mp_cert = build_memory_plan_cert(candidate, interner, &mem_plan)?;
    Ok((mem_plan, mp_cert))
}

/// Independently verifies `mp_cert` against `candidate`, `rc`, and `mem_plan`
/// and requires `Grade::Proved`.
pub fn verify_ump_memory_plan_cert(
    candidate: &ZirModule,
    interner: &Interner,
    rc: &ModuleRcPlan,
    mem_plan: &zed_zir::StaticMemoryPlan,
    mp_cert: &zed_verify::MemoryPlanCert,
) -> Result<(), DriverError> {
    let mp_report = match verify_memory_plan_cert(candidate, interner, rc, mem_plan, mp_cert) {
        Ok(r) => r,
        Err(e) => {
            return Err(DriverError::Runtime(format!(
                "ump memory_plan_cert rejected: {e}"
            )));
        }
    };
    ensure_proved_grade(mp_report.grade)
}

/// Conservatively widens any `AliasClass::Unique` edge flagged as multi-use
/// (e.g. atom-passthrough reads after `apply_alias_facts`) to `AliasClass::Shared`.
fn downgrade_conflicting_unique_in_place(module: &mut ZirModule) {
    for vid in find_multi_use_unique_values(module) {
        let _ = module
            .edge_facts
            .get_mut(vid.0 as usize)
            .map(|ef| ef.alias = AliasClass::Shared);
    }
}
