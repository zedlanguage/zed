//! Unit tests verifying `rollback_last_replace` restores `entry.limits`.

#![forbid(unsafe_code)]

use zed_stage::StageLimits;

use crate::live_eval::cap::{EvalCap, ExecutionTier, LivePatchCap, LiveTableConfig};
use crate::live_eval::compile_source_to_zir;
use crate::live_eval::table::LiveCodeTable;

#[test]
fn rollback_last_replace_restores_previous_stage_limits() -> Result<(), Box<dyn std::error::Error>>
{
    let tight = StageLimits {
        work_limit: 500,
        ..StageLimits::default()
    };
    let loose = StageLimits {
        work_limit: 50_000,
        ..StageLimits::default()
    };
    let cfg = LiveTableConfig {
        eval_limits: loose,
        ..LiveTableConfig::default()
    };
    let mut table = LiveCodeTable::new(cfg);

    let cap_tight = LivePatchCap::new(1, "tight")
        .with_eval_cap(EvalCap::pure(10, "tight_eval").with_limits(tight))
        .with_table_mutation(true);
    let cap_loose = LivePatchCap::new(2, "loose")
        .with_eval_cap(EvalCap::pure(20, "loose_eval").with_limits(loose))
        .with_table_mutation(true);

    let art1 = compile_source_to_zir(cap_tight.eval_cap(), "f(x: int) -> int = x + 1;\n")?;
    let art2 = compile_source_to_zir(cap_loose.eval_cap(), "f(x: int) -> int = x + 2;\n")?;

    let slot = table.live_add_fn(&cap_tight, art1, ExecutionTier::InterpretedZir)?;
    assert_eq!(table.slots[slot.0 as usize].limits.work_limit, 500);

    let prev_table_epoch = table.current_epoch;
    let prev_slot_epoch = table.slots[slot.0 as usize].epoch;
    table.live_replace_fn(&cap_loose, slot, art2, Some(ExecutionTier::InterpretedZir))?;
    assert_eq!(table.slots[slot.0 as usize].limits.work_limit, 50_000);

    table.rollback_last_replace(slot, prev_table_epoch, prev_slot_epoch);
    assert_eq!(
        table.slots[slot.0 as usize].limits.work_limit, 500,
        "rollback_last_replace must restore previous StageLimits"
    );
    Ok(())
}
