//! Shared pure DBSP value evaluator (`eval_dbsp_value`) and
//! `RtHeap` `Word` bridge backing both `zed_rt_dbsp_apply` (JIT/AOT) and
//! `zed-kernel` differential evaluation (`R5-02a`, `R5-03`).

#![forbid(unsafe_code)]

use crate::abi_dbsp_ops::{eval_zset_filter, eval_zset_map};
use crate::abi_dbsp_state::{SlidingWindowState, validate_scoped_graph_edges};
use crate::abi_dbsp_word_plan::{eval_dbsp_plan, eval_stream_nested_fix};
use crate::dbsp::{
    ClosedWindow, DbspDistinctPipeline, DbspError, LatePolicy, TumblingWindow, WaveStamp, ZDelay,
    ZDifferentiator, ZIntegrator,
};
use crate::zset::{AltNeu, ZBatch, ZEntry, ZSetError, altneu_join2_delta};

/// Canonical opcodes shared by `zed-check`, `zed-codegen`, `zed-rt`, and `zed-driver`.
pub mod dbsp_op {
    /// Consolidate `[(k, v, w)]` into a canonical sorted `ZSet`.
    pub const ZSET_NEW: i64 = 1;
    /// Insert single `(k, v, w)` delta into a `ZSet` (zero cancellation drops entry).
    pub const ZSET_INSERT: i64 = 2;
    /// Signed Abelian group addition `z1 + z2`.
    pub const ZSET_ADD: i64 = 3;
    /// Signed Abelian group negation `-z`.
    pub const ZSET_NEGATE: i64 = 4;
    /// Linear predicate filter `(z, pred_tag, param)`.
    pub const ZSET_FILTER: i64 = 5;
    /// Linear key/value map `(z, map_tag, param)`.
    pub const ZSET_MAP: i64 = 6;
    /// Bilinear equijoin `z1 ⋈ z2 -> [(k, (v1, v2), w1 * w2)]`.
    pub const ZSET_JOIN: i64 = 7;
    /// Exact set projection `distinct(z)` (`w > 0 -> +1`, `w <= 0 -> 0`).
    pub const ZSET_DISTINCT: i64 = 8;
    /// Checked total signed multiplicity `Σ weight`.
    pub const ZSET_COUNT: i64 = 9;
    /// Bounded DBSP `Z^{-depth}` delay over a wave stream (`depth >= 1`).
    pub const STREAM_DELAY: i64 = 10;
    /// DBSP temporal integration `I(Δs)` over a wave stream.
    pub const STREAM_INTEGRATE: i64 = 11;
    /// DBSP temporal differentiation `D(s)` over a wave stream.
    pub const STREAM_DIFFERENTIATE: i64 = 12;
    /// Bounded event-time tumbling `.window(width, allowed_lateness)`.
    pub const STREAM_WINDOW: i64 = 13;
    /// Bounded event-time sliding `.sliding_window(width, slide)`.
    pub const STREAM_SLIDING_WINDOW: i64 = 14;
    /// Incremental 2-way `AltNeu` stream join `[Δ(A ⋈ B)_t]`.
    pub const STREAM_JOIN: i64 = 15;
    /// Incremental single-arrangement `diff_distinct` over a delta wave stream.
    pub const STREAM_DISTINCT: i64 = 16;
    /// Scoped 2D DBSP nested fixpoint reachability (`NestedFixRunner`, `Delta(C) > 0`);
    /// edges are either one static `ZSet` or a list of per-wave signed edge deltas.
    pub const STREAM_NESTED_FIX: i64 = 17;
    /// Hierarchical `WaveStamp` `EnterScope` / `LeaveScope` / `Advance`.
    pub const WAVE_ADVANCE: i64 = 18;
    /// Scoped streaming graph `Delta(C) > 0` cycle validator (`ScopedPathGraph`).
    pub const WAVE_VALIDATE_GRAPH: i64 = 19;
    /// Long-lived multi-output DBSP plan stepped once per call (`DbspPlanHandle`).
    pub const DBSP_PLAN: i64 = 20;
}

/// Pure carrier tree exchanged between `Word`/`Value` codecs and [`eval_dbsp_value`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DbspVal {
    /// Unit sentinel `()`.
    Unit,
    /// Boolean result.
    Bool(bool),
    /// Signed 64-bit integer scalar.
    Int(i64),
    /// Fixed-arity tuple `(a, b, ...)`.
    Tuple(Vec<DbspVal>),
    /// Sequence/array `[e0, e1, ...]`.
    List(Vec<DbspVal>),
}

/// Deterministic failure category emitted by [`eval_dbsp_value`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DbspFail {
    /// Malformed input, negative/zero window or delay, or zero-delay cycle (`#invalid`).
    Invalid,
    /// Checked `i64` weight or arithmetic overflow (`#intOverflow`).
    Overflow,
    /// Nested fixpoint exceeded explicit `@fuel(max_steps)` (`#fuelExhausted`).
    FuelExhausted,
}

impl From<ZSetError> for DbspFail {
    #[inline]
    fn from(err: ZSetError) -> Self {
        match err {
            ZSetError::WeightOverflow => Self::Overflow,
            ZSetError::Pam(_)
            | ZSetError::InvalidFloatDelta { .. }
            | ZSetError::InvalidCanonicalBatch { .. } => Self::Invalid,
        }
    }
}

impl From<DbspError> for DbspFail {
    #[inline]
    fn from(err: DbspError) -> Self {
        match err {
            DbspError::ZSet(z) => z.into(),
            DbspError::WindowTimeOverflow => Self::Overflow,
            DbspError::FixFuelExhausted { .. } => Self::FuelExhausted,
            DbspError::InvalidDelayDepth { .. }
            | DbspError::InvalidWindowConfig { .. }
            | DbspError::InvalidWaveOrder { .. }
            | DbspError::LateRejected { .. }
            | DbspError::InvalidPlan { .. }
            | DbspError::PlanPhase { .. }
            | DbspError::StepAborted { .. } => Self::Invalid,
        }
    }
}

/// Evaluates one DBSP surface operation deterministically over pure [`DbspVal`]s.
pub fn eval_dbsp_value(
    op: i64,
    a: &DbspVal,
    b: &DbspVal,
    c: &DbspVal,
) -> Result<DbspVal, DbspFail> {
    match op {
        dbsp_op::ZSET_NEW => Ok(batch_to_val(&val_to_batch(a)?)),
        dbsp_op::ZSET_INSERT => eval_zset_insert_val(a, b),
        dbsp_op::ZSET_ADD => Ok(batch_to_val(&val_to_batch(a)?.add(&val_to_batch(b)?)?)),
        dbsp_op::ZSET_NEGATE => Ok(batch_to_val(&val_to_batch(a)?.negate()?)),
        dbsp_op::ZSET_FILTER => {
            let tag = u32::try_from(as_int(b)?).map_err(|_| DbspFail::Invalid)?;
            Ok(batch_to_val(&eval_zset_filter(
                &val_to_batch(a)?,
                tag,
                as_int(c)?,
            )?))
        }
        dbsp_op::ZSET_MAP => {
            let tag = u32::try_from(as_int(b)?).map_err(|_| DbspFail::Invalid)?;
            Ok(batch_to_val(&eval_zset_map(
                &val_to_batch(a)?,
                tag,
                as_int(c)?,
            )?))
        }
        dbsp_op::ZSET_JOIN => {
            let joined = val_to_batch(a)?.bilinear_join(&val_to_batch(b)?)?;
            Ok(pair_batch_to_val(&joined))
        }
        dbsp_op::ZSET_DISTINCT => Ok(batch_to_val(&val_to_batch(a)?.distinct_batch())),
        dbsp_op::ZSET_COUNT => Ok(DbspVal::Int(val_to_batch(a)?.total_weight()?)),
        dbsp_op::STREAM_DELAY => eval_stream_delay(a, b),
        dbsp_op::STREAM_INTEGRATE => eval_stream_integrate(a),
        dbsp_op::STREAM_DIFFERENTIATE => eval_stream_differentiate(a),
        dbsp_op::STREAM_WINDOW => eval_stream_tumbling_window(a, b, c),
        dbsp_op::STREAM_SLIDING_WINDOW => eval_stream_sliding_window(a, b, c),
        dbsp_op::STREAM_JOIN => eval_stream_join(a, b),
        dbsp_op::STREAM_DISTINCT => eval_stream_distinct(a),
        dbsp_op::STREAM_NESTED_FIX => eval_stream_nested_fix(a, b, c),
        dbsp_op::WAVE_ADVANCE => eval_wave_advance(a, b, c),
        dbsp_op::WAVE_VALIDATE_GRAPH => eval_wave_validate_graph(a, b),
        dbsp_op::DBSP_PLAN => eval_dbsp_plan(a, b),
        _ => Err(DbspFail::Invalid),
    }
}

fn eval_zset_insert_val(a: &DbspVal, b: &DbspVal) -> Result<DbspVal, DbspFail> {
    let base = val_to_batch(a)?;
    let (k, v, w) = as_triple(b)?;
    if w == 0 {
        return Ok(batch_to_val(&base));
    }
    let delta = ZBatch::singleton(k, v, w);
    Ok(batch_to_val(&base.add(&delta)?))
}

fn eval_stream_delay(waves_v: &DbspVal, depth_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let depth = usize::try_from(as_int(depth_v)?).map_err(|_| DbspFail::Invalid)?;
    if depth == 0 || depth > crate::dbsp_delay::MAX_DELAY_DEPTH {
        return Err(DbspFail::Invalid);
    }
    let waves = val_to_wave_batches(waves_v)?;
    if waves.len() <= depth {
        let empty = batch_to_val(&ZBatch::empty());
        return Ok(DbspVal::List(vec![empty; waves.len()]));
    }
    let mut delay: ZDelay<i64, i64> = ZDelay::new(depth)?;
    let mut out = Vec::with_capacity(waves.len());
    for w in waves {
        out.push(batch_to_val(&delay.step(w)));
    }
    Ok(DbspVal::List(out))
}

fn eval_stream_integrate(waves_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let mut integ: ZIntegrator<i64, i64> = ZIntegrator::new();
    let waves = val_to_wave_batches(waves_v)?;
    let mut out = Vec::with_capacity(waves.len());
    for delta in waves {
        if !delta.is_empty() {
            integ.step(&delta)?;
        }
        out.push(batch_to_val(&integ.to_batch()));
    }
    Ok(DbspVal::List(out))
}

fn eval_stream_differentiate(waves_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let mut diff: ZDifferentiator<i64, i64> = ZDifferentiator::new();
    let waves = val_to_wave_batches(waves_v)?;
    let mut out = Vec::with_capacity(waves.len());
    for snap in waves {
        out.push(batch_to_val(&diff.step(snap)?));
    }
    Ok(DbspVal::List(out))
}

fn eval_stream_tumbling_window(
    events_v: &DbspVal,
    width_v: &DbspVal,
    lateness_v: &DbspVal,
) -> Result<DbspVal, DbspFail> {
    let width = as_int(width_v)?;
    let lateness = as_int(lateness_v)?;
    let mut win: TumblingWindow<i64, i64> =
        TumblingWindow::new(width, lateness, LatePolicy::Reject)?;
    let mut closed = Vec::new();
    for ev in as_seq(events_v)? {
        let (t, k, v, w) = as_event(ev)?;
        let out = win.push(t, k, v, w)?;
        closed.extend(out.closed);
    }
    closed.extend(win.finish());
    Ok(closed_windows_to_val(&closed))
}

fn eval_stream_sliding_window(
    events_v: &DbspVal,
    width_v: &DbspVal,
    slide_v: &DbspVal,
) -> Result<DbspVal, DbspFail> {
    let mut win = SlidingWindowState::new(as_int(width_v)?, as_int(slide_v)?)?;
    let mut closed = Vec::new();
    for ev in as_seq(events_v)? {
        let (t, k, v, w) = as_event(ev)?;
        closed.extend(win.push(t, k, v, w)?);
    }
    closed.extend(win.finish());
    Ok(closed_windows_to_val(&closed))
}

fn eval_stream_join(waves_a: &DbspVal, waves_b: &DbspVal) -> Result<DbspVal, DbspFail> {
    let (Some(av), Some(bv)) = (as_seq(waves_a).ok(), as_seq(waves_b).ok()) else {
        return Err(DbspFail::Invalid);
    };
    if av.len() != bv.len() {
        return Err(DbspFail::Invalid);
    }
    let mut alt_a: AltNeu<i64, i64> = AltNeu::new();
    let mut alt_b: AltNeu<i64, i64> = AltNeu::new();
    let mut out = Vec::with_capacity(av.len());
    for (raw_a, raw_b) in av.iter().zip(bv.iter()) {
        let (da, db) = (val_to_batch(raw_a)?, val_to_batch(raw_b)?);
        if !da.is_empty() {
            alt_a.stage_delta(&da)?;
        }
        if !db.is_empty() {
            alt_b.stage_delta(&db)?;
        }
        let d_out = altneu_join2_delta(&alt_a, &da, &alt_b, &db)?;
        alt_a.commit()?;
        alt_b.commit()?;
        out.push(pair_batch_to_val(&d_out));
    }
    Ok(DbspVal::List(out))
}

fn eval_stream_distinct(waves_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let mut pipe: DbspDistinctPipeline<i64, i64> = DbspDistinctPipeline::new();
    let waves = val_to_wave_batches(waves_v)?;
    let mut out = Vec::with_capacity(waves.len());
    for d in waves {
        let d_out = if d.is_empty() {
            ZBatch::empty()
        } else {
            pipe.step_delta(&d)?
        };
        out.push(batch_to_val(&d_out));
    }
    Ok(DbspVal::List(out))
}

fn eval_wave_advance(
    stamp_v: &DbspVal,
    op_tag_v: &DbspVal,
    arg_v: &DbspVal,
) -> Result<DbspVal, DbspFail> {
    let items = as_seq(stamp_v)?;
    let (first, rest) = items.split_first().ok_or(DbspFail::Invalid)?;
    let epoch = u64::try_from(as_int(first)?).map_err(|_| DbspFail::Invalid)?;
    let mut coords = Vec::with_capacity(rest.len());
    for x in rest {
        coords.push(u64::try_from(as_int(x)?).map_err(|_| DbspFail::Invalid)?);
    }
    let stamp = WaveStamp::new(epoch, coords);
    let next = match as_int(op_tag_v)? {
        0 => stamp.enter_scope(u64::try_from(as_int(arg_v)?).map_err(|_| DbspFail::Invalid)?),
        1 => stamp.leave_scope().ok_or(DbspFail::Invalid)?,
        2 => stamp.advance_inner(u64::try_from(as_int(arg_v)?).map_err(|_| DbspFail::Invalid)?)?,
        _ => return Err(DbspFail::Invalid),
    };
    let mut out = Vec::with_capacity(next.depth());
    out.push(DbspVal::Int(
        i64::try_from(next.epoch).map_err(|_| DbspFail::Overflow)?,
    ));
    for c in next.coords {
        out.push(DbspVal::Int(
            i64::try_from(c).map_err(|_| DbspFail::Overflow)?,
        ));
    }
    Ok(DbspVal::List(out))
}

fn eval_wave_validate_graph(depths_v: &DbspVal, edges_v: &DbspVal) -> Result<DbspVal, DbspFail> {
    let mut depths = Vec::new();
    for d in as_seq(depths_v)? {
        depths.push(usize::try_from(as_int(d)?).map_err(|_| DbspFail::Invalid)?);
    }
    let raw_edges = as_seq(edges_v)?;
    let mut froms = Vec::with_capacity(raw_edges.len());
    let mut tos = Vec::with_capacity(raw_edges.len());
    let mut kinds = Vec::with_capacity(raw_edges.len());
    let mut levels = Vec::with_capacity(raw_edges.len());
    let mut deltas = Vec::with_capacity(raw_edges.len());
    for e in raw_edges {
        let cols = as_seq(e)?;
        if cols.len() != 5 {
            return Err(DbspFail::Invalid);
        }
        froms.push(usize::try_from(as_int(&cols[0])?).map_err(|_| DbspFail::Invalid)?);
        tos.push(usize::try_from(as_int(&cols[1])?).map_err(|_| DbspFail::Invalid)?);
        kinds.push(u8::try_from(as_int(&cols[2])?).map_err(|_| DbspFail::Invalid)?);
        levels.push(usize::try_from(as_int(&cols[3])?).map_err(|_| DbspFail::Invalid)?);
        deltas.push(u64::try_from(as_int(&cols[4])?).map_err(|_| DbspFail::Invalid)?);
    }
    validate_scoped_graph_edges(&depths, &froms, &tos, &kinds, &levels, &deltas)?;
    Ok(DbspVal::Bool(true))
}

pub(crate) fn as_int(v: &DbspVal) -> Result<i64, DbspFail> {
    match *v {
        DbspVal::Int(n) => Ok(n),
        _ => Err(DbspFail::Invalid),
    }
}

pub(crate) fn as_seq(v: &DbspVal) -> Result<&[DbspVal], DbspFail> {
    match v {
        DbspVal::List(xs) | DbspVal::Tuple(xs) => Ok(xs),
        _ => Err(DbspFail::Invalid),
    }
}

fn as_triple(v: &DbspVal) -> Result<(i64, i64, i64), DbspFail> {
    let xs = as_seq(v)?;
    if xs.len() != 3 {
        return Err(DbspFail::Invalid);
    }
    Ok((as_int(&xs[0])?, as_int(&xs[1])?, as_int(&xs[2])?))
}

fn as_event(v: &DbspVal) -> Result<(i64, i64, i64, i64), DbspFail> {
    let xs = as_seq(v)?;
    match xs.len() {
        3 => Ok((as_int(&xs[0])?, as_int(&xs[1])?, as_int(&xs[2])?, 1)),
        4 => Ok((
            as_int(&xs[0])?,
            as_int(&xs[1])?,
            as_int(&xs[2])?,
            as_int(&xs[3])?,
        )),
        _ => Err(DbspFail::Invalid),
    }
}

pub(crate) fn val_to_batch(v: &DbspVal) -> Result<ZBatch<i64, i64>, DbspFail> {
    let xs = as_seq(v)?;
    if xs.is_empty() {
        return Ok(ZBatch::empty());
    }
    let mut raw = Vec::with_capacity(xs.len());
    for item in xs {
        let (k, val, w) = as_triple(item)?;
        raw.push(ZEntry::new(k, val, w));
    }
    Ok(ZBatch::from_unsorted(raw)?)
}

pub(crate) fn val_to_wave_batches(v: &DbspVal) -> Result<Vec<ZBatch<i64, i64>>, DbspFail> {
    let waves = as_seq(v)?;
    let mut out = Vec::with_capacity(waves.len());
    for w in waves {
        out.push(val_to_batch(w)?);
    }
    Ok(out)
}

pub(crate) fn batch_to_val(batch: &ZBatch<i64, i64>) -> DbspVal {
    DbspVal::List(
        batch
            .entries()
            .iter()
            .map(|e| {
                DbspVal::Tuple(vec![
                    DbspVal::Int(e.key),
                    DbspVal::Int(e.val),
                    DbspVal::Int(e.weight),
                ])
            })
            .collect(),
    )
}

fn pair_batch_to_val(batch: &ZBatch<i64, (i64, i64)>) -> DbspVal {
    DbspVal::List(
        batch
            .entries()
            .iter()
            .map(|e| {
                DbspVal::Tuple(vec![
                    DbspVal::Int(e.key),
                    DbspVal::Tuple(vec![DbspVal::Int(e.val.0), DbspVal::Int(e.val.1)]),
                    DbspVal::Int(e.weight),
                ])
            })
            .collect(),
    )
}

fn closed_windows_to_val(closed: &[ClosedWindow<i64, i64>]) -> DbspVal {
    DbspVal::List(
        closed
            .iter()
            .map(|w| {
                DbspVal::Tuple(vec![
                    DbspVal::Int(w.start),
                    DbspVal::Int(w.end),
                    batch_to_val(&w.entries),
                ])
            })
            .collect(),
    )
}
