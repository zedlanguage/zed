//! Zero-clone lazy stream cursors and finite family materialization.

use std::collections::BTreeMap;
use std::ops::Bound;

use zed_num::Int;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::{DiscardDecision, LazyFamilyNode, is_contiguous_int_interval};
use crate::port::PureRegionKind;
use crate::term::Prim;
use crate::value::{FamilyId, IntRange, Value};

/// Demand-driven cursor yielding `(key, value)` entries in canonical key order
/// without cloning concrete maps or caches.
pub(crate) enum StreamCursor {
    Concrete {
        fid: FamilyId,
        last_key: Option<Value>,
    },
    ReindexCached {
        fid: FamilyId,
        last_key: Option<Value>,
    },
    OwnedMap {
        entries: Vec<(Value, Value)>,
        pos: usize,
    },
    Range {
        range: IntRange,
        offset: usize,
    },
    Fam {
        fam_id: FamilyId,
        domain: Box<StreamCursor>,
    },
    Map {
        map_id: FamilyId,
        source: Box<StreamCursor>,
    },
    Discard {
        disc_id: FamilyId,
        source: Box<StreamCursor>,
    },
    Take {
        source: Box<StreamCursor>,
        remaining: usize,
    },
    Drop {
        source: Box<StreamCursor>,
        skipped: bool,
        skip: usize,
    },
    Slice {
        source: Box<StreamCursor>,
        started: bool,
        start: usize,
        remaining: usize,
    },
    Gen {
        gen_id: FamilyId,
        next_idx: usize,
    },
}

impl EvalSession<'_, '_> {
    pub(crate) fn open_cursor(&mut self, fid: FamilyId) -> Result<StreamCursor, EvalBreak> {
        let Some(kind) = self.classify_cursor_open(fid) else {
            return Ok(StreamCursor::OwnedMap {
                entries: Vec::new(),
                pos: 0,
            });
        };
        match kind {
            CursorOpen::Ready(cursor) => Ok(cursor),
            CursorOpen::Fam(domain) => Ok(StreamCursor::Fam {
                fam_id: fid,
                domain: Box::new(self.open_cursor(domain)?),
            }),
            CursorOpen::Map(source) => Ok(StreamCursor::Map {
                map_id: fid,
                source: Box::new(self.open_cursor(source)?),
            }),
            CursorOpen::Discard(source) => Ok(StreamCursor::Discard {
                disc_id: fid,
                source: Box::new(self.open_cursor(source)?),
            }),
            CursorOpen::Take(source, limit) => Ok(StreamCursor::Take {
                source: Box::new(self.open_cursor(source)?),
                remaining: limit,
            }),
            CursorOpen::Drop(source, skip) => Ok(StreamCursor::Drop {
                source: Box::new(self.open_cursor(source)?),
                skipped: false,
                skip,
            }),
            CursorOpen::Slice(source, start, end) => Ok(StreamCursor::Slice {
                source: Box::new(self.open_cursor(source)?),
                started: false,
                start,
                remaining: end.saturating_sub(start),
            }),
            CursorOpen::Reindex => {
                self.ensure_reindex_materialized(fid)?;
                Ok(StreamCursor::ReindexCached {
                    fid,
                    last_key: None,
                })
            }
            CursorOpen::Fix => {
                let map = self.materialize_definedness_fix(fid)?;
                Ok(StreamCursor::OwnedMap {
                    entries: map.into_iter().collect(),
                    pos: 0,
                })
            }
        }
    }

    fn classify_cursor_open(&self, fid: FamilyId) -> Option<CursorOpen> {
        Some(match self.families.get(fid)? {
            LazyFamilyNode::Concrete { .. } => CursorOpen::Ready(StreamCursor::Concrete {
                fid,
                last_key: None,
            }),
            LazyFamilyNode::Range(r) => CursorOpen::Ready(StreamCursor::Range {
                range: r.clone(),
                offset: 0,
            }),
            LazyFamilyNode::Fam { domain, .. } => CursorOpen::Fam(*domain),
            LazyFamilyNode::Map { source, .. } => CursorOpen::Map(*source),
            LazyFamilyNode::Discard { source, .. } => CursorOpen::Discard(*source),
            LazyFamilyNode::Take { source, limit } => CursorOpen::Take(*source, *limit),
            LazyFamilyNode::Drop { source, skip } => CursorOpen::Drop(*source, *skip),
            LazyFamilyNode::Slice { source, start, end } => {
                CursorOpen::Slice(*source, *start, *end)
            }
            LazyFamilyNode::Gen { .. } => CursorOpen::Ready(StreamCursor::Gen {
                gen_id: fid,
                next_idx: 0,
            }),
            LazyFamilyNode::Reindex { .. } => CursorOpen::Reindex,
            LazyFamilyNode::DefinednessFix { .. } => CursorOpen::Fix,
        })
    }

    pub(crate) fn next_cursor_item(
        &mut self,
        cursor: &mut StreamCursor,
    ) -> Result<Option<(Value, Value)>, EvalBreak> {
        match cursor {
            StreamCursor::Concrete { fid, last_key } => {
                let Some(LazyFamilyNode::Concrete { entries, .. }) = self.families.get(*fid) else {
                    return Ok(None);
                };
                Ok(next_btree_entry(entries, last_key))
            }
            StreamCursor::ReindexCached { fid, last_key } => {
                let Some(LazyFamilyNode::Reindex {
                    materialized: Some(entries),
                    ..
                }) = self.families.get(*fid)
                else {
                    return Ok(None);
                };
                Ok(next_btree_entry(entries, last_key))
            }
            StreamCursor::OwnedMap { entries, pos } => {
                if *pos >= entries.len() {
                    return Ok(None);
                }
                let (k, v) = entries[*pos].clone();
                *pos += 1;
                Ok(Some((k, v)))
            }
            StreamCursor::Range { range, offset } => {
                let Some(val) = range.nth(*offset) else {
                    return Ok(None);
                };
                *offset += 1;
                let k = Value::Int(val);
                Ok(Some((k.clone(), k)))
            }
            StreamCursor::Fam { fam_id, domain } => {
                let Some((k, _)) = self.next_cursor_item(domain)? else {
                    return Ok(None);
                };
                let v = self.demand_lookup(*fam_id, &k)?;
                Ok(Some((k, v)))
            }
            StreamCursor::Map { map_id, source } => {
                let Some((k, src_v)) = self.next_cursor_item(source)? else {
                    return Ok(None);
                };
                let v = self.eval_map_cursor_entry(*map_id, &k, src_v)?;
                Ok(Some((k, v)))
            }
            other => self.next_derived_cursor_item(other),
        }
    }

    fn next_derived_cursor_item(
        &mut self,
        cursor: &mut StreamCursor,
    ) -> Result<Option<(Value, Value)>, EvalBreak> {
        match cursor {
            StreamCursor::Discard { disc_id, source } => {
                while let Some((k, src_v)) = self.next_cursor_item(source)? {
                    if let Some(kept) = self.eval_discard_cursor_entry(*disc_id, &k, &src_v)? {
                        return Ok(Some((k, kept)));
                    }
                }
                Ok(None)
            }
            StreamCursor::Take { source, remaining } => {
                if *remaining == 0 {
                    return Ok(None);
                }
                let Some(pair) = self.next_cursor_item(source)? else {
                    return Ok(None);
                };
                *remaining -= 1;
                Ok(Some(pair))
            }
            StreamCursor::Drop {
                source,
                skipped,
                skip,
            } => {
                if self.skip_cursor_prefix(source, skipped, *skip)? {
                    return Ok(None);
                }
                self.next_cursor_item(source)
            }
            StreamCursor::Slice {
                source,
                started,
                start,
                remaining,
            } => {
                if self.skip_cursor_prefix(source, started, *start)? || *remaining == 0 {
                    return Ok(None);
                }
                let Some(pair) = self.next_cursor_item(source)? else {
                    return Ok(None);
                };
                *remaining -= 1;
                Ok(Some(pair))
            }
            StreamCursor::Gen { gen_id, next_idx } => {
                let idx = *next_idx;
                let Some(val) = self.ensure_gen_frame(*gen_id, idx)? else {
                    return Ok(None);
                };
                *next_idx += 1;
                let gen_key = Value::Int(Int::from(i64::try_from(idx).unwrap_or(0) - 1));
                Ok(Some((gen_key, val)))
            }
            _ => Ok(None),
        }
    }

    fn skip_cursor_prefix(
        &mut self,
        source: &mut StreamCursor,
        done: &mut bool,
        count: usize,
    ) -> Result<bool, EvalBreak> {
        if *done {
            return Ok(false);
        }
        for _ in 0..count {
            if self.next_cursor_item(source)?.is_none() {
                *done = true;
                return Ok(true);
            }
        }
        *done = true;
        Ok(false)
    }

    fn eval_map_cursor_entry(
        &mut self,
        map_id: FamilyId,
        key: &Value,
        src_val: Value,
    ) -> Result<Value, EvalBreak> {
        let (key_var, val_var, new_val, captures) = match self.families.get(map_id) {
            Some(LazyFamilyNode::Map {
                key_var,
                val_var,
                new_val,
                captures,
                cache,
                ..
            }) => {
                if let Some(v) = cache.get(key) {
                    return Ok(v.clone());
                }
                (*key_var, *val_var, *new_val, captures.clone())
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let mut binds = vec![(key_var, key.clone())];
        if let Some(vv) = val_var {
            binds.push((vv, src_val));
        }
        let val = self.eval_entry_body(PureRegionKind::Reindex, key, &captures, &binds, new_val)?;
        if let Some(LazyFamilyNode::Map { cache, .. }) = self.families.get_mut(map_id) {
            cache.insert(key.clone(), val.clone());
        }
        Ok(val)
    }

    fn eval_discard_cursor_entry(
        &mut self,
        disc_id: FamilyId,
        key: &Value,
        src_val: &Value,
    ) -> Result<Option<Value>, EvalBreak> {
        let (key_var, val_var, pred, mode, captures) = match self.families.get(disc_id) {
            Some(LazyFamilyNode::Discard {
                key_var,
                val_var,
                pred,
                mode,
                captures,
                decided,
                ..
            }) => {
                if let Some(dec) = decided.get(key) {
                    return Ok(match dec {
                        DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => Some(v.clone()),
                        DiscardDecision::Drop => None,
                    });
                }
                (*key_var, *val_var, *pred, *mode, captures.clone())
            }
            _ => return Err(KernelError::TypeMismatch { prim: Prim::At }.into()),
        };
        let dec = self.eval_discard_entry(key, src_val, key_var, val_var, pred, mode, &captures)?;
        let out = match &dec {
            DiscardDecision::Drop => None,
            DiscardDecision::Keep(v) | DiscardDecision::Boundary(v) => Some(v.clone()),
        };
        if let Some(LazyFamilyNode::Discard { decided, .. }) = self.families.get_mut(disc_id) {
            decided.insert(key.clone(), dec);
        }
        Ok(out)
    }

    /// Materializes a finite [`FamilyId`] into a deterministic `BTreeMap`.
    ///
    /// Propagates `EvalBreak::GenAtom` and `EvalBreak::UndefinedDep` without
    /// caching a partial map in the arena.
    pub(crate) fn materialize_family_id(
        &mut self,
        fid: FamilyId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("materialize").into());
        }
        let mut cursor = self.open_cursor(fid)?;
        let mut out = BTreeMap::new();
        while let Some((k, v)) = self.next_cursor_item(&mut cursor)? {
            let mv = self.materialize_value(v)?;
            out.insert(k, mv);
        }
        let is_interval = is_contiguous_int_interval(&out);
        if let Some(slot) = self.families.get_mut(fid) {
            *slot = LazyFamilyNode::Concrete {
                entries: out.clone(),
                is_interval,
            };
        }
        Ok(out)
    }

    /// Materializes finite lazy families inside `val`, leaving pure `Range`s as
    /// `Value::Range` and surfacing `Gen` guard failure atoms directly.
    pub(crate) fn materialize_value(&mut self, val: Value) -> Result<Value, EvalBreak> {
        match val {
            Value::Lazy(fid) => {
                if let Some(LazyFamilyNode::Range(r)) = self.families.get(fid) {
                    return Ok(Value::Range(r.clone()));
                }
                match self.materialize_family_id(fid) {
                    Ok(map) => Ok(Value::Family(map)),
                    Err(EvalBreak::GenAtom(atom)) => Ok(atom),
                    Err(other) => Err(other),
                }
            }
            Value::Tuple(items) => {
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    out.push(self.materialize_value(item)?);
                }
                Ok(Value::Tuple(out))
            }
            Value::Record(fields) => {
                let mut out = BTreeMap::new();
                for (k, v) in fields {
                    out.insert(k, self.materialize_value(v)?);
                }
                Ok(Value::Record(out))
            }
            Value::Atom { name, payload } => {
                let mut out = Vec::with_capacity(payload.len());
                for item in payload {
                    out.push(self.materialize_value(item)?);
                }
                Ok(Value::Atom { name, payload: out })
            }
            other => Ok(other),
        }
    }

    pub(crate) fn materialize_if_finite_lazy(&mut self, val: Value) -> Result<Value, EvalBreak> {
        match val {
            Value::Lazy(fid) if !self.families.is_unbounded(fid) => {
                self.materialize_value(Value::Lazy(fid))
            }
            other => Ok(other),
        }
    }
}

enum CursorOpen {
    Ready(StreamCursor),
    Fam(FamilyId),
    Map(FamilyId),
    Discard(FamilyId),
    Take(FamilyId, usize),
    Drop(FamilyId, usize),
    Slice(FamilyId, usize, usize),
    Reindex,
    Fix,
}

fn next_btree_entry(
    entries: &BTreeMap<Value, Value>,
    last_key: &mut Option<Value>,
) -> Option<(Value, Value)> {
    let next = match last_key {
        None => entries.iter().next(),
        Some(prev) => entries
            .range((Bound::Excluded(prev.clone()), Bound::Unbounded))
            .next(),
    };
    let (k, v) = next?;
    *last_key = Some(k.clone());
    Some((k.clone(), v.clone()))
}
