//! Release middle-end bridge for [`zed_opt::fuse_cross_function_collections`]
//! (`Wave O24`: inter-procedural producer-consumer collection deforestation).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{CrossFnFuseConfig, fuse_cross_function_collections};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::{MiddleEndReport, validate_and_plan_rc};
use crate::DriverError;

/// Runs inter-procedural producer-consumer collection deforestation over `opt`
/// in `MiddleEndLevel::Release` (skipped when `!allow_rec_transform`, e.g.,
/// fuel-bounded `@fuel(n)` verification units), refreshing DDG edge ranks and
/// `rc` when at least one cross-function collection cluster fuses.
pub(super) fn run_cross_fn_fuse_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
    report: &mut MiddleEndReport,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    fuse_cross_function_collections(opt, interner, &CrossFnFuseConfig::release())
        .map_err(DriverError::from)
        .and_then(|out| {
            report.cross_fn_collections_fused += out.stats.cross_fn_collections_fused;
            report.cross_fn_intermediate_arrays_eliminated +=
                out.stats.cross_fn_intermediate_arrays_eliminated;
            if out.stats.cross_fn_collections_fused == 0 {
                return Ok(false);
            }
            let had_ddg = !opt.ddg_ranks.is_empty();
            *opt = out.module;
            let ddg_res = if had_ddg {
                crate::ddg_emit::emit_module_ddg_ranks(opt, interner).map(|_| ())
            } else {
                Ok(())
            };
            ddg_res
                .and_then(|()| validate_and_plan_rc(opt))
                .map(|new_rc| {
                    *rc = new_rc;
                    true
                })
        })
}
