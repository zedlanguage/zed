//! Pure `DbspVal` evaluators for simultaneous seed + edge `nested_fix` waves
//! (`ZedPL/zedc#8`) and long-lived multi-output plans stepped once per call
//! (`ZedPL/zedc#7`), shared by `zed_rt_dbsp_apply` (JIT/AOT) and `zed-kernel`.

#![forbid(unsafe_code)]

use crate::abi_dbsp_state::NestedReachHandle;
use crate::abi_dbsp_word::{
    DbspFail, DbspVal, as_int, as_seq, batch_to_val, val_to_batch, val_to_wave_batches,
};
use crate::dbsp::{PLAN_SPEC_RECORD_WIDTH, decode_plan_spec};
use crate::zset::ZBatch;

/// Returns `true` iff `v` is a non-empty sequence of per-wave `ZSet`s rather than one static
/// `ZSet`. The test is shape-based because the JIT/AOT word bridge decodes arrays as
/// [`DbspVal::List`] while the `zed-kernel` bridge decodes them as [`DbspVal::Tuple`]: a static
/// `ZSet` entry is an `(k, v, w)` triple of scalars, whereas every wave is a (possibly empty)
/// sequence whose items are themselves sequences.
fn is_wave_list(v: &DbspVal) -> Result<bool, DbspFail> {
    let xs = as_seq(v)?;
    let is_wave = |x: &DbspVal| match x {
        DbspVal::List(items) | DbspVal::Tuple(items) => items
            .iter()
            .all(|it| matches!(it, DbspVal::List(_) | DbspVal::Tuple(_))),
        DbspVal::Unit | DbspVal::Bool(_) | DbspVal::Int(_) => false,
    };
    Ok(!xs.is_empty() && xs.iter().all(is_wave))
}

/// `nested_fix(edges, seed_waves, max_steps)`: `edges` is one static `ZSet` or a list of
/// per-wave signed edge deltas; each epoch applies its seed and edge deltas together.
pub(crate) fn eval_stream_nested_fix(
    edges_v: &DbspVal,
    seed_waves_v: &DbspVal,
    max_steps_v: &DbspVal,
) -> Result<DbspVal, DbspFail> {
    let max_steps = usize::try_from(as_int(max_steps_v)?).map_err(|_| DbspFail::Invalid)?;
    let seeds = val_to_wave_batches(seed_waves_v)?;
    let (initial, edge_waves) = if is_wave_list(edges_v)? {
        (ZBatch::empty(), val_to_wave_batches(edges_v)?)
    } else {
        (val_to_batch(edges_v)?, Vec::new())
    };
    let mut handle = NestedReachHandle::new(&initial, max_steps)?;
    let epochs = seeds.len().max(edge_waves.len());
    let empty = ZBatch::empty();
    let mut out = Vec::with_capacity(epochs);
    for epoch in 0..epochs {
        let seed = seeds.get(epoch).unwrap_or(&empty);
        let edge = edge_waves.get(epoch).unwrap_or(&empty);
        let (delta_out, _iters) = handle.step_with_edges(epoch as u64, seed, edge)?;
        out.push(batch_to_val(&delta_out));
    }
    Ok(DbspVal::List(out))
}

/// Flattens a plan spec given as flat `int`s and/or records of `<= 7` ints (zero-padded).
fn flatten_spec(v: &DbspVal) -> Result<Vec<i64>, DbspFail> {
    let mut words = Vec::new();
    for item in as_seq(v)? {
        match item {
            DbspVal::Int(n) => words.push(*n),
            DbspVal::List(xs) | DbspVal::Tuple(xs) => {
                if xs.len() > PLAN_SPEC_RECORD_WIDTH {
                    return Err(DbspFail::Invalid);
                }
                for x in xs {
                    words.push(as_int(x)?);
                }
                words.resize(words.len() + PLAN_SPEC_RECORD_WIDTH - xs.len(), 0);
            }
            DbspVal::Unit | DbspVal::Bool(_) => return Err(DbspFail::Invalid),
        }
    }
    Ok(words)
}

/// `dbsp_plan(spec, calls)`: instantiates the plan once and steps it once per call (each
/// call lists one `ZSet` delta per input port), returning one list of per-output deltas
/// per call (empty deltas included).
pub(crate) fn eval_dbsp_plan(spec_v: &DbspVal, calls_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let plan = decode_plan_spec(&flatten_spec(spec_v)?)?;
    let mut handle = plan.instantiate()?;
    let calls = as_seq(calls_v)?;
    let mut out = Vec::with_capacity(calls.len());
    for call in calls {
        let inputs = val_to_wave_batches(call)?;
        let outputs = handle.step(&inputs)?;
        out.push(DbspVal::List(outputs.iter().map(batch_to_val).collect()));
    }
    Ok(DbspVal::List(out))
}
