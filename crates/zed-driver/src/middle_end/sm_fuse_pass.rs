//! Release middle-end bridge for [`zed_opt::fuse_state_machines`]
//! (Unified Memory Plan Phase UMP-5: Law M4 producer-consumer state-machine
//! product co-specialization).

#![forbid(unsafe_code)]

use zed_intern::Interner;
use zed_opt::{SmFuseConfig, fuse_state_machines};
use zed_zir::{ModuleRcPlan, ZirModule};

use super::validate_and_plan_rc;
use crate::DriverError;

/// Runs Law M4 producer-consumer state-machine product co-specialization over
/// `opt` in `MiddleEndLevel::Release` (skipped when `!allow_rec_transform`),
/// refreshing DDG edge ranks and `rc` when at least one pair fuses.
pub(super) fn run_sm_fuse_pass(
    opt: &mut ZirModule,
    rc: &mut ModuleRcPlan,
    interner: &Interner,
    allow_rec_transform: bool,
) -> Result<bool, DriverError> {
    if !allow_rec_transform || !opt.cryptosafe_funcs.is_empty() {
        return Ok(false);
    }
    let res = fuse_state_machines(opt, interner, &SmFuseConfig::release());
    if res.stats.total_fusions() == 0 {
        return Ok(false);
    }
    validate_and_plan_rc(opt).map(|new_rc| {
        *rc = new_rc;
        true
    })
}
