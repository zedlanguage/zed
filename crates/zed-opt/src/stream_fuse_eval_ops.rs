//! Per-operator deterministic evaluation kernels for [`super::eval::StreamPlanExecutor`]
//! (`R5-02a/stream-fuse`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, VecDeque};

use zed_zir::{
    FusedChainStep, KeyExtractorOp, StreamEffect, StreamFoldOp, StreamMapOp, StreamPredOp,
};

use super::eval::{
    DEFAULT_OVERFLOW_ATOM, StreamEvalError, StreamEvalOutcome, StreamRow, StreamValue,
    canonicalize_rows_in_place,
};

pub(super) fn failure_tag_of(effect: StreamEffect) -> u32 {
    match effect {
        StreamEffect::MayFailPure { failure_tag } => failure_tag,
        StreamEffect::Pure | StreamEffect::Impure { .. } => DEFAULT_OVERFLOW_ATOM,
    }
}

pub(super) fn expect_batch(
    values: &[StreamEvalOutcome],
    idx: usize,
    consumer_stage: u32,
) -> Result<Option<&[StreamRow]>, StreamEvalError> {
    match &values[idx] {
        StreamEvalOutcome::Value(StreamValue::Batch(rows)) => Ok(Some(rows.as_slice())),
        StreamEvalOutcome::Value(StreamValue::Scalar(_)) => {
            Err(StreamEvalError::ExpectedBatchInput {
                stage: consumer_stage,
            })
        }
        StreamEvalOutcome::FailureAtom(_) => Ok(None),
    }
}

pub(super) fn apply_map_row(
    row: StreamRow,
    op: StreamMapOp,
    effect: StreamEffect,
) -> Result<StreamRow, u32> {
    let tag = failure_tag_of(effect);
    match op {
        StreamMapOp::Identity => Ok(row),
        StreamMapOp::AddConst(c) => {
            let val = row.val.checked_add(c).ok_or(tag)?;
            Ok(StreamRow::new(row.key, val, row.weight))
        }
        StreamMapOp::MulConst(c) => {
            let val = row.val.checked_mul(c).ok_or(tag)?;
            Ok(StreamRow::new(row.key, val, row.weight))
        }
        StreamMapOp::CheckedDivConst(d) => {
            if d == 0 {
                return Err(tag);
            }
            let val = row.val.checked_div(d).ok_or(tag)?;
            Ok(StreamRow::new(row.key, val, row.weight))
        }
        StreamMapOp::KeyAffine { slope, offset } => {
            let key = row
                .key
                .checked_mul(slope)
                .and_then(|x| x.checked_add(offset))
                .ok_or(tag)?;
            Ok(StreamRow::new(key, row.val, row.weight))
        }
        StreamMapOp::KeyMod { modulus } => {
            if modulus == 0 || (row.key == i64::MIN && modulus == -1) {
                return Err(tag);
            }
            let key = row.key.rem_euclid(modulus);
            Ok(StreamRow::new(key, row.val, row.weight))
        }
        StreamMapOp::TagValue(mix) => Ok(StreamRow::new(
            row.key,
            row.val ^ i64::from(mix),
            row.weight,
        )),
        StreamMapOp::ExternalPort { port_id } => {
            let val = row.val.checked_add(i64::from(port_id)).ok_or(tag)?;
            Ok(StreamRow::new(row.key, val, row.weight))
        }
    }
}

pub(super) fn eval_pred_row(
    row: StreamRow,
    pred: StreamPredOp,
    effect: StreamEffect,
) -> Result<bool, u32> {
    let tag = failure_tag_of(effect);
    match pred {
        StreamPredOp::AlwaysTrue => Ok(true),
        StreamPredOp::ValueGt(t) => Ok(row.val > t),
        StreamPredOp::ValueLt(t) => Ok(row.val < t),
        StreamPredOp::ValueModEq { modulus, rem } => {
            if modulus == 0 || (row.val == i64::MIN && modulus == -1) {
                return Err(tag);
            }
            Ok(row.val.rem_euclid(modulus) == rem)
        }
        StreamPredOp::KeyGe(t) => Ok(row.key >= t),
        StreamPredOp::KeyLt(t) => Ok(row.key < t),
    }
}

pub(super) fn eval_map_batch(
    rows: &[StreamRow],
    op: StreamMapOp,
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let mut out = Vec::with_capacity(rows.len());
    for &row in rows {
        match apply_map_row(row, op, effect) {
            Ok(mapped) => out.push(mapped),
            Err(atom) => return Ok(StreamEvalOutcome::FailureAtom(atom)),
        }
    }
    match canonicalize_rows_in_place(&mut out, failure_tag_of(effect)) {
        Ok(()) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(out))),
        Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
    }
}

pub(super) fn eval_where_batch(
    rows: &[StreamRow],
    pred: StreamPredOp,
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let mut out = Vec::with_capacity(rows.len());
    for &row in rows {
        match eval_pred_row(row, pred, effect) {
            Ok(true) => out.push(row),
            Ok(false) => {}
            Err(atom) => return Ok(StreamEvalOutcome::FailureAtom(atom)),
        }
    }
    Ok(StreamEvalOutcome::Value(StreamValue::Batch(out)))
}

pub(super) fn eval_flatmap_batch(
    rows: &[StreamRow],
    fanout: u32,
    op: StreamMapOp,
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let tag = failure_tag_of(effect);
    let mut out = Vec::with_capacity(rows.len().saturating_mul(fanout as usize));
    for &row in rows {
        let base = match apply_map_row(row, op, effect) {
            Ok(mapped) => mapped,
            Err(atom) => return Ok(StreamEvalOutcome::FailureAtom(atom)),
        };
        for rep in 0..i64::from(fanout) {
            let Some(val) = base.val.checked_add(rep) else {
                return Ok(StreamEvalOutcome::FailureAtom(tag));
            };
            out.push(StreamRow::new(base.key, val, base.weight));
        }
    }
    match canonicalize_rows_in_place(&mut out, tag) {
        Ok(()) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(out))),
        Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
    }
}

pub(super) fn eval_fused_batch(
    rows: &[StreamRow],
    steps: &[FusedChainStep],
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let mut out = Vec::with_capacity(rows.len());
    'rows: for &row in rows {
        let mut cur = row;
        for step in steps {
            match *step {
                FusedChainStep::Map { op, effect: e } => match apply_map_row(cur, op, e) {
                    Ok(m) => cur = m,
                    Err(atom) => return Ok(StreamEvalOutcome::FailureAtom(atom)),
                },
                FusedChainStep::Where { pred, effect: e } => match eval_pred_row(cur, pred, e) {
                    Ok(true) => {}
                    Ok(false) => continue 'rows,
                    Err(atom) => return Ok(StreamEvalOutcome::FailureAtom(atom)),
                },
            }
        }
        out.push(cur);
    }
    let collapse_effect = steps.last().copied().map_or(effect, FusedChainStep::effect);
    match canonicalize_rows_in_place(&mut out, failure_tag_of(collapse_effect)) {
        Ok(()) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(out))),
        Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
    }
}

pub(super) fn eval_distinct_trace(
    trace: &mut BTreeMap<(i64, i64), i64>,
    delta: &[StreamRow],
    effect: StreamEffect,
) -> StreamEvalOutcome {
    let tag = failure_tag_of(effect);
    let mut out = Vec::new();
    for row in delta {
        let old = trace.get(&(row.key, row.val)).copied().unwrap_or(0);
        let Some(new) = old.checked_add(row.weight) else {
            return StreamEvalOutcome::FailureAtom(tag);
        };
        if new == 0 {
            let _ = trace.remove(&(row.key, row.val));
        } else {
            let _ = trace.insert((row.key, row.val), new);
        }
        let d = i64::from(new > 0) - i64::from(old > 0);
        if d != 0 {
            out.push(StreamRow::new(row.key, row.val, d));
        }
    }
    StreamEvalOutcome::Value(StreamValue::Batch(out))
}

pub(super) fn eval_delay_ring(
    ring: &mut VecDeque<StreamEvalOutcome>,
    rows: &[StreamRow],
) -> StreamEvalOutcome {
    let emitted = ring
        .pop_front()
        .unwrap_or_else(super::eval::empty_batch_outcome);
    ring.push_back(StreamEvalOutcome::Value(StreamValue::Batch(rows.to_vec())));
    emitted
}

pub(super) fn eval_integrate_trace(
    trace: &mut BTreeMap<(i64, i64), i64>,
    delta: &[StreamRow],
    effect: StreamEffect,
) -> StreamEvalOutcome {
    let tag = failure_tag_of(effect);
    for row in delta {
        let old = trace.get(&(row.key, row.val)).copied().unwrap_or(0);
        let Some(new) = old.checked_add(row.weight) else {
            return StreamEvalOutcome::FailureAtom(tag);
        };
        if new == 0 {
            let _ = trace.remove(&(row.key, row.val));
        } else {
            let _ = trace.insert((row.key, row.val), new);
        }
    }
    let snap = trace
        .iter()
        .map(|(&(k, v), &w)| StreamRow::new(k, v, w))
        .collect();
    StreamEvalOutcome::Value(StreamValue::Batch(snap))
}

pub(super) fn eval_differentiate(
    prev: &mut Vec<StreamRow>,
    snapshot: &[StreamRow],
    effect: StreamEffect,
) -> StreamEvalOutcome {
    let tag = failure_tag_of(effect);
    let mut combined = Vec::with_capacity(snapshot.len() + prev.len());
    combined.extend_from_slice(snapshot);
    for row in prev.iter() {
        let Some(neg) = row.weight.checked_neg() else {
            return StreamEvalOutcome::FailureAtom(tag);
        };
        combined.push(StreamRow::new(row.key, row.val, neg));
    }
    match canonicalize_rows_in_place(&mut combined, tag) {
        Ok(()) => {
            *prev = snapshot.to_vec();
            StreamEvalOutcome::Value(StreamValue::Batch(combined))
        }
        Err(atom) => StreamEvalOutcome::FailureAtom(atom),
    }
}

pub(super) fn eval_arrangement(
    rows: &[StreamRow],
    extractor: KeyExtractorOp,
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let tag = failure_tag_of(effect);
    let mut out = Vec::with_capacity(rows.len());
    for &row in rows {
        let new_key = match extractor {
            KeyExtractorOp::IdentityKey | KeyExtractorOp::CustomKey { .. } => row.key,
            KeyExtractorOp::AffineKey { slope, offset } => {
                match row
                    .key
                    .checked_mul(slope)
                    .and_then(|x| x.checked_add(offset))
                {
                    Some(k) => k,
                    None => return Ok(StreamEvalOutcome::FailureAtom(tag)),
                }
            }
            KeyExtractorOp::ModBucket { modulus } => row.key.rem_euclid(modulus),
            KeyExtractorOp::ValueAsKey => row.val,
        };
        out.push(StreamRow::new(new_key, row.val, row.weight));
    }
    match canonicalize_rows_in_place(&mut out, tag) {
        Ok(()) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(out))),
        Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
    }
}

pub(super) fn eval_join_stage(
    values: &[StreamEvalOutcome],
    left_idx: usize,
    right_idx: usize,
    sid: u32,
    is_semijoin: bool,
    effect: StreamEffect,
) -> Result<StreamEvalOutcome, StreamEvalError> {
    let Some(left) = expect_batch(values, left_idx, sid)? else {
        return Ok(values[left_idx].clone());
    };
    let Some(right) = expect_batch(values, right_idx, sid)? else {
        return Ok(values[right_idx].clone());
    };
    let tag = failure_tag_of(effect);
    let mut right_by_key: BTreeMap<i64, Vec<(i64, i64)>> = BTreeMap::new();
    for r in right {
        right_by_key
            .entry(r.key)
            .or_default()
            .push((r.val, r.weight));
    }
    let mut out = Vec::new();
    for l in left {
        let Some(matches) = right_by_key.get(&l.key) else {
            continue;
        };
        if is_semijoin {
            if matches.iter().any(|&(_, w)| w > 0) {
                out.push(*l);
            }
        } else {
            for &(rv, rw) in matches {
                let Some(w) = l.weight.checked_mul(rw) else {
                    return Ok(StreamEvalOutcome::FailureAtom(tag));
                };
                let Some(val) = l.val.checked_add(rv) else {
                    return Ok(StreamEvalOutcome::FailureAtom(tag));
                };
                out.push(StreamRow::new(l.key, val, w));
            }
        }
    }
    match canonicalize_rows_in_place(&mut out, tag) {
        Ok(()) => Ok(StreamEvalOutcome::Value(StreamValue::Batch(out))),
        Err(atom) => Ok(StreamEvalOutcome::FailureAtom(atom)),
    }
}

pub(super) fn eval_tumbling_window(
    max_time: &mut Option<i64>,
    buckets: &mut BTreeMap<i64, Vec<StreamRow>>,
    rows: &[StreamRow],
    width: i64,
    allowed_lateness: i64,
    effect: StreamEffect,
) -> StreamEvalOutcome {
    let tag = failure_tag_of(effect);
    for &row in rows {
        let t = row.key;
        let next_max = max_time.map_or(t, |m| m.max(t));
        *max_time = Some(next_max);
        let win_start = t.div_euclid(width).saturating_mul(width);
        buckets.entry(win_start).or_default().push(row);
    }
    let Some(mt) = *max_time else {
        return StreamEvalOutcome::Value(StreamValue::Batch(Vec::new()));
    };
    let watermark = mt.saturating_sub(allowed_lateness);
    let mut closed = Vec::new();
    let ready_starts: Vec<i64> = buckets
        .keys()
        .copied()
        .take_while(|&s| s.saturating_add(width) <= watermark)
        .collect();
    for s in ready_starts {
        if let Some(items) = buckets.remove(&s) {
            closed.extend(items);
        }
    }
    match canonicalize_rows_in_place(&mut closed, tag) {
        Ok(()) => StreamEvalOutcome::Value(StreamValue::Batch(closed)),
        Err(atom) => StreamEvalOutcome::FailureAtom(atom),
    }
}

pub(super) fn eval_fold_batch(
    rows: &[StreamRow],
    op: StreamFoldOp,
    effect: StreamEffect,
) -> StreamEvalOutcome {
    let mut acc = FoldAcc::new(op);
    for &row in rows {
        acc.push(row);
    }
    match acc.finish(effect) {
        Ok(val) => StreamEvalOutcome::Value(StreamValue::Scalar(val)),
        Err(atom) => StreamEvalOutcome::FailureAtom(atom),
    }
}

pub(super) struct FoldAcc {
    op: StreamFoldOp,
    sum_lo: u128,
    sum_hi: i128,
    min_max: i64,
    seen: bool,
}

impl FoldAcc {
    pub(super) const fn new(op: StreamFoldOp) -> Self {
        Self {
            op,
            sum_lo: 0,
            sum_hi: 0,
            min_max: 0,
            seen: false,
        }
    }

    #[inline]
    fn add_exact(&mut self, delta: i128) {
        let d_lo = delta as u128;
        let d_hi = if delta < 0 { -1i128 } else { 0i128 };
        let (new_lo, carry) = self.sum_lo.overflowing_add(d_lo);
        self.sum_lo = new_lo;
        self.sum_hi = self
            .sum_hi
            .wrapping_add(d_hi)
            .wrapping_add(i128::from(carry));
    }

    #[inline]
    pub(super) fn push(&mut self, row: StreamRow) {
        match self.op {
            StreamFoldOp::SumWeighted => {
                self.add_exact(i128::from(row.val) * i128::from(row.weight));
            }
            StreamFoldOp::CountWeighted => {
                self.add_exact(i128::from(row.weight));
            }
            StreamFoldOp::MinValue if row.weight > 0 => {
                self.min_max = if self.seen {
                    self.min_max.min(row.val)
                } else {
                    row.val
                };
                self.seen = true;
            }
            StreamFoldOp::MaxValue if row.weight > 0 => {
                self.min_max = if self.seen {
                    self.min_max.max(row.val)
                } else {
                    row.val
                };
                self.seen = true;
            }
            StreamFoldOp::MinValue | StreamFoldOp::MaxValue => {}
        }
    }

    pub(super) fn finish(&self, effect: StreamEffect) -> Result<i64, u32> {
        let tag = failure_tag_of(effect);
        match self.op {
            StreamFoldOp::SumWeighted | StreamFoldOp::CountWeighted => {
                if self.sum_hi == 0 {
                    i64::try_from(self.sum_lo).map_err(|_| tag)
                } else if self.sum_hi == -1 && (self.sum_lo as i128) < 0 {
                    i64::try_from(self.sum_lo as i128).map_err(|_| tag)
                } else {
                    Err(tag)
                }
            }
            StreamFoldOp::MinValue | StreamFoldOp::MaxValue => Ok(self.min_max),
        }
    }
}
