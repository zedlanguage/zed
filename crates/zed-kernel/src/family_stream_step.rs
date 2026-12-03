//! Iterative cursor advancement and streaming `Map`/`Discard` provenance hooks
//! for [`crate::family_stream`].

use std::collections::BTreeMap;
use std::ops::Bound;

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode};
use crate::family_stream::{BTreeCursorState, CursorId, CursorNode, StreamCursor};
use crate::keypath::{KeyPath, OriginKind};
use crate::port::PureRegionKind;
use crate::term::Prim;
use crate::value::{FamilyId, Value};

enum StepFrame {
    Advance(CursorId),
    FinishFam(FamilyId),
    FinishMap(FamilyId),
    FinishDiscard {
        disc_id: FamilyId,
        source: CursorId,
    },
    FinishTake(CursorId),
    FinishDropSkip {
        cur_id: CursorId,
        source: CursorId,
        left: usize,
    },
    FinishSliceSkip {
        cur_id: CursorId,
        source: CursorId,
        left: usize,
    },
    FinishSliceYield(CursorId),
    FinishActiveFix(FamilyId),
}

impl EvalSession<'_, '_> {
    pub(crate) fn next_cursor_item(
        &mut self,
        cursor: &mut StreamCursor,
    ) -> Result<Option<(Value, Value)>, EvalBreak> {
        let mut stack = vec![StepFrame::Advance(cursor.root)];
        let mut yielded: Option<(Value, Value)> = None;
        while let Some(frame) = stack.pop() {
            match frame {
                StepFrame::Advance(cid) => {
                    if let Some(item) = self.step_cursor_advance(cursor, cid, &mut stack)? {
                        yielded = item;
                    }
                }
                other => {
                    yielded = self.step_cursor_finish(cursor, other, yielded, &mut stack)?;
                }
            }
        }
        Ok(yielded)
    }

    fn step_cursor_advance(
        &mut self,
        cursor: &mut StreamCursor,
        cid: CursorId,
        stack: &mut Vec<StepFrame>,
    ) -> Result<Option<Option<(Value, Value)>>, EvalBreak> {
        let Some(node) = cursor.nodes.get_mut(cid.0) else {
            return Ok(Some(None));
        };
        match node {
            CursorNode::Concrete(st) => {
                if let Some(pair) = st.chunk.pop() {
                    return Ok(Some(Some(pair)));
                }
                let fid = st.fid;
                let item = match self.families.get(fid) {
                    Some(LazyFamilyNode::Concrete { entries, .. }) => next_btree_entry(entries, st),
                    _ => None,
                };
                Ok(Some(item))
            }
            CursorNode::ReindexCached(st) => {
                if let Some(pair) = st.chunk.pop() {
                    return Ok(Some(Some(pair)));
                }
                let fid = st.fid;
                let item = match self.families.get(fid) {
                    Some(LazyFamilyNode::Reindex {
                        materialized: Some(entries),
                        ..
                    }) => next_btree_entry(entries, st),
                    _ => None,
                };
                Ok(Some(item))
            }
            CursorNode::OwnedMap { entries, pos } => {
                if *pos >= entries.len() {
                    return Ok(Some(None));
                }
                let pair = entries[*pos].clone();
                *pos += 1;
                Ok(Some(Some(pair)))
            }
            CursorNode::Range { range, offset } => {
                let Some(val) = range.nth(*offset) else {
                    return Ok(Some(None));
                };
                *offset += 1;
                let k = Value::Int(val);
                Ok(Some(Some((k.clone(), k))))
            }
            CursorNode::Gen { gen_id, next_idx } => {
                let (gen_id, idx) = (*gen_id, *next_idx);
                let Some(val) = self.ensure_gen_frame(gen_id, idx)? else {
                    return Ok(Some(None));
                };
                if let Some(CursorNode::Gen { next_idx, .. }) = cursor.nodes.get_mut(cid.0) {
                    *next_idx += 1;
                }
                let gen_key = Value::Int(Int::from(i64::try_from(idx).unwrap_or(0) - 1));
                Ok(Some(Some((gen_key, val))))
            }
            _ => Ok(step_cursor_advance_wrap(cursor, cid, stack)),
        }
    }

    fn step_cursor_finish(
        &mut self,
        cursor: &mut StreamCursor,
        frame: StepFrame,
        yielded: Option<(Value, Value)>,
        stack: &mut Vec<StepFrame>,
    ) -> Result<Option<(Value, Value)>, EvalBreak> {
        match frame {
            StepFrame::Advance(_) => Ok(yielded),
            StepFrame::FinishFam(fam_id) => {
                let Some((k, _)) = yielded else {
                    return Ok(None);
                };
                let v = self.demand_lookup(fam_id, &k)?;
                Ok(Some((k, v)))
            }
            StepFrame::FinishMap(map_id) => {
                let Some((k, src_v)) = yielded else {
                    return Ok(None);
                };
                let v = self.eval_map_cursor_entry(map_id, &k, src_v)?;
                Ok(Some((k, v)))
            }
            StepFrame::FinishDiscard { disc_id, source } => {
                let Some((k, src_v)) = yielded else {
                    return Ok(None);
                };
                if let Some(kept) = self.eval_discard_cursor_entry(disc_id, &k, &src_v)? {
                    Ok(Some((k, kept)))
                } else {
                    stack.push(StepFrame::FinishDiscard { disc_id, source });
                    stack.push(StepFrame::Advance(source));
                    Ok(None)
                }
            }
            StepFrame::FinishActiveFix(fix_id) => {
                let Some((k, _)) = yielded else {
                    return Ok(None);
                };
                let v = self.demand_lookup(fix_id, &k)?;
                Ok(Some((k, v)))
            }
            other => Ok(step_cursor_finish_window(cursor, other, yielded, stack)),
        }
    }

    fn eval_map_cursor_entry(
        &mut self,
        map_id: FamilyId,
        key: &Value,
        src_val: Value,
    ) -> Result<Value, EvalBreak> {
        let (source, key_var, val_var, new_val) = match self.families.get(map_id) {
            Some(LazyFamilyNode::Map {
                source,
                key_var,
                val_var,
                new_val,
                cache,
                ..
            }) => {
                if let Some(v) = cache.get(key) {
                    return Ok(v.clone());
                }
                (*source, *key_var, *val_var, *new_val)
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let mut binds = vec![(key_var, key.clone())];
        if let Some(vv) = val_var {
            binds.push((vv, src_val));
        }
        let val = self.eval_entry_body(PureRegionKind::Reindex, map_id, key, &binds, new_val)?;
        if self.provenance.is_some() && !self.in_fix_discovery() {
            let kp = KeyPath::from_value(key);
            self.record_entry_provenance_from(
                new_val,
                Some(source),
                kp.clone(),
                vec![kp],
                OriginKind::MapEntry,
                &val,
            );
        }
        self.cache_map_entry(map_id, key.clone(), val.clone());
        Ok(val)
    }

    fn eval_discard_cursor_entry(
        &mut self,
        disc_id: FamilyId,
        key: &Value,
        src_val: &Value,
    ) -> Result<Option<Value>, EvalBreak> {
        let (source, key_var, val_var, pred, mode) = match self.families.get(disc_id) {
            Some(LazyFamilyNode::Discard {
                source,
                key_var,
                val_var,
                pred,
                mode,
                decided,
                ..
            }) => {
                if let Some(dec) = decided.get(key) {
                    return Ok(match dec {
                        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => Some(v.clone()),
                        DiscardDecision::Drop => None,
                    });
                }
                (*source, *key_var, *val_var, *pred, *mode)
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let dec = self.eval_discard_entry(disc_id, key, src_val, key_var, val_var, pred, mode)?;
        let out = match &dec {
            DiscardDecision::Drop => None,
            DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => Some(v.clone()),
        };
        if self.provenance.is_some()
            && !self.in_fix_discovery()
            && let Some(ref kept) = out
        {
            self.record_discard_provenance(Some(source), pred, key, kept, &dec);
        }
        self.cache_discard_entry(disc_id, key.clone(), dec);
        Ok(out)
    }
}

fn step_cursor_advance_wrap(
    cursor: &mut StreamCursor,
    cid: CursorId,
    stack: &mut Vec<StepFrame>,
) -> Option<Option<(Value, Value)>> {
    let node = cursor.nodes.get_mut(cid.0)?;
    match node {
        CursorNode::Fam { fam_id, domain } => {
            stack.push(StepFrame::FinishFam(*fam_id));
            stack.push(StepFrame::Advance(*domain));
        }
        CursorNode::Map { map_id, source } => {
            stack.push(StepFrame::FinishMap(*map_id));
            stack.push(StepFrame::Advance(*source));
        }
        CursorNode::Discard { disc_id, source } => {
            stack.push(StepFrame::FinishDiscard {
                disc_id: *disc_id,
                source: *source,
            });
            stack.push(StepFrame::Advance(*source));
        }
        CursorNode::Take { source, remaining } => {
            if *remaining == 0 {
                return Some(None);
            }
            stack.push(StepFrame::FinishTake(cid));
            stack.push(StepFrame::Advance(*source));
        }
        CursorNode::Drop {
            source,
            skipped,
            skip,
        } => {
            let (source, already, skip_n) = (*source, *skipped, *skip);
            if already || skip_n == 0 {
                *skipped = true;
            } else {
                stack.push(StepFrame::FinishDropSkip {
                    cur_id: cid,
                    source,
                    left: skip_n,
                });
            }
            stack.push(StepFrame::Advance(source));
        }
        CursorNode::Slice {
            source,
            started,
            start,
            remaining,
        } => {
            if *remaining == 0 {
                return Some(None);
            }
            let (source, already, start_n) = (*source, *started, *start);
            if already || start_n == 0 {
                *started = true;
                stack.push(StepFrame::FinishSliceYield(cid));
            } else {
                stack.push(StepFrame::FinishSliceSkip {
                    cur_id: cid,
                    source,
                    left: start_n,
                });
            }
            stack.push(StepFrame::Advance(source));
        }
        CursorNode::ActiveFix { fix_id, domain } => {
            stack.push(StepFrame::FinishActiveFix(*fix_id));
            stack.push(StepFrame::Advance(*domain));
        }
        _ => return Some(None),
    }
    None
}

fn step_cursor_finish_window(
    cursor: &mut StreamCursor,
    frame: StepFrame,
    yielded: Option<(Value, Value)>,
    stack: &mut Vec<StepFrame>,
) -> Option<(Value, Value)> {
    let cid = match &frame {
        StepFrame::FinishTake(c) | StepFrame::FinishSliceYield(c) => *c,
        StepFrame::FinishDropSkip { cur_id, .. } | StepFrame::FinishSliceSkip { cur_id, .. } => {
            *cur_id
        }
        _ => return yielded,
    };
    let Some(node) = cursor.nodes.get_mut(cid.0) else {
        return yielded;
    };
    match (frame, node) {
        (StepFrame::FinishTake(_), CursorNode::Take { remaining, .. })
        | (StepFrame::FinishSliceYield(_), CursorNode::Slice { remaining, .. }) => {
            let pair = yielded?;
            *remaining = remaining.saturating_sub(1);
            Some(pair)
        }
        (
            StepFrame::FinishDropSkip {
                cur_id,
                source,
                left,
            },
            CursorNode::Drop { skipped, .. },
        ) => {
            if yielded.is_none() {
                *skipped = true;
                return None;
            }
            if left > 1 {
                stack.push(StepFrame::FinishDropSkip {
                    cur_id,
                    source,
                    left: left - 1,
                });
            } else {
                *skipped = true;
            }
            stack.push(StepFrame::Advance(source));
            None
        }
        (
            StepFrame::FinishSliceSkip {
                cur_id,
                source,
                left,
            },
            CursorNode::Slice { started, .. },
        ) => {
            if yielded.is_none() {
                *started = true;
                return None;
            }
            if left > 1 {
                stack.push(StepFrame::FinishSliceSkip {
                    cur_id,
                    source,
                    left: left - 1,
                });
            } else {
                *started = true;
                stack.push(StepFrame::FinishSliceYield(cur_id));
            }
            stack.push(StepFrame::Advance(source));
            None
        }
        _ => yielded,
    }
}

fn next_btree_entry(
    entries: &BTreeMap<Value, Value>,
    st: &mut BTreeCursorState,
) -> Option<(Value, Value)> {
    if st.exhausted {
        return None;
    }
    let cap = st.batch_cap;
    let iter = match &st.last_key {
        None => entries.range::<Value, _>(..),
        Some(prev) => entries.range::<Value, _>((Bound::Excluded(prev), Bound::Unbounded)),
    };
    st.chunk.reserve(cap.min(entries.len()));
    for (k, v) in iter.take(cap) {
        st.chunk.push((k.clone(), v.clone()));
    }
    if st.chunk.len() < cap {
        st.exhausted = true;
    } else if let Some((last_k, _)) = st.chunk.last() {
        st.last_key = Some(last_k.clone());
        st.batch_cap = cap.saturating_mul(2);
    }
    st.chunk.reverse();
    st.chunk.pop()
}
