//! Iterative heap-framed family and value materialization.

use std::collections::BTreeMap;

use zed_intern::SymId;

use crate::error::KernelError;
use crate::eval::{EvalBreak, EvalSession};
use crate::family::LazyFamilyNode;
use crate::family_stream::StreamCursor;
use crate::value::{FamilyId, Value};
use crate::value_ord::{map_has_lazy, value_has_lazy};

enum MatFrame {
    Tuple {
        iter: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    Atom {
        name: SymId,
        iter: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    KeyPath {
        iter: std::vec::IntoIter<Value>,
        out: Vec<Value>,
    },
    Record {
        iter: std::collections::btree_map::IntoIter<SymId, Value>,
        cur_key: Option<SymId>,
        out: BTreeMap<SymId, Value>,
    },
    FamilyMap {
        iter: std::collections::btree_map::IntoIter<Value, Value>,
        pending_val: Option<Value>,
        cur_key: Option<Value>,
        out: BTreeMap<Value, Value>,
    },
    LazyFamily {
        fid: FamilyId,
        cursor: StreamCursor,
        cur_key: Option<Value>,
        out: BTreeMap<Value, Value>,
        wrap_value: bool,
    },
}

enum MatStep {
    Child(Value),
    DoneFrame(Value),
}

impl EvalSession<'_, '_> {
    /// Iteratively materializes a finite [`FamilyId`] into a deterministic
    /// `BTreeMap` without native stack recursion.
    pub(crate) fn materialize_family_id(
        &mut self,
        fid: FamilyId,
    ) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("materialize").into());
        }
        if let Some(LazyFamilyNode::Concrete { entries, .. }) = self.families.get(fid)
            && !map_has_lazy(entries)
        {
            return Ok(entries.clone());
        }
        if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
            return self.materialize_pmap_root(*root);
        }
        let cursor = self.open_cursor(fid)?;
        let stack = vec![MatFrame::LazyFamily {
            fid,
            cursor,
            cur_key: None,
            out: BTreeMap::new(),
            wrap_value: false,
        }];
        Ok(self
            .drive_materialize(stack, false)?
            .into_family()
            .unwrap_or_default())
    }

    fn materialize_pmap_root(&mut self, root: u32) -> Result<BTreeMap<Value, Value>, EvalBreak> {
        let map = self.families.pmaps.to_btree(root);
        if !map_has_lazy(&map) {
            return Ok(map);
        }
        let stack = vec![MatFrame::FamilyMap {
            iter: map.into_iter(),
            pending_val: None,
            cur_key: None,
            out: BTreeMap::new(),
        }];
        Ok(self
            .drive_materialize(stack, false)?
            .into_family()
            .unwrap_or_default())
    }

    /// Iteratively materializes all finite lazy families and persistent sequences
    /// inside `val`, fast-exiting when `!value_has_lazy(&val)`.
    pub(crate) fn materialize_value(&mut self, val: Value) -> Result<Value, EvalBreak> {
        self.materialize_value_with_mode(val, false)
    }

    /// Iteratively materializes every finite `Value::Lazy` nested inside `val`
    /// while preserving unbounded `Value::Lazy` handles.
    pub(crate) fn materialize_finite_lazy_deep(&mut self, val: Value) -> Result<Value, EvalBreak> {
        self.materialize_value_with_mode(val, true)
    }

    fn materialize_value_with_mode(
        &mut self,
        val: Value,
        keep_unbounded: bool,
    ) -> Result<Value, EvalBreak> {
        if !value_has_lazy(&val) {
            return Ok(val);
        }
        let mut stack = Vec::new();
        if let Some(done) = self.enter_mat(val, keep_unbounded, &mut stack)? {
            return Ok(done);
        }
        self.drive_materialize(stack, keep_unbounded)
    }

    fn drive_materialize(
        &mut self,
        mut stack: Vec<MatFrame>,
        keep_unbounded: bool,
    ) -> Result<Value, EvalBreak> {
        while let Some(frame) = stack.pop() {
            match self.step_mat_frame(frame, &mut stack)? {
                MatStep::Child(child) => {
                    if let Some(done) = self.enter_mat(child, keep_unbounded, &mut stack)? {
                        let _ = deliver_mat(&mut stack, done);
                    }
                }
                MatStep::DoneFrame(val) => {
                    if let Some(root) = deliver_mat(&mut stack, val) {
                        return Ok(root);
                    }
                }
            }
        }
        Ok(Value::Unit)
    }

    fn enter_mat(
        &mut self,
        mut val: Value,
        keep_unbounded: bool,
        stack: &mut Vec<MatFrame>,
    ) -> Result<Option<Value>, EvalBreak> {
        match val {
            Value::Lazy(fid) => self.enter_mat_lazy(fid, keep_unbounded, stack),
            Value::Tuple(ref mut items) => {
                let items = std::mem::take(items);
                stack.push(MatFrame::Tuple {
                    out: Vec::with_capacity(items.len()),
                    iter: items.into_iter(),
                });
                Ok(None)
            }
            Value::Atom {
                name,
                ref mut payload,
            } => {
                let payload = std::mem::take(payload);
                stack.push(MatFrame::Atom {
                    name,
                    out: Vec::with_capacity(payload.len()),
                    iter: payload.into_iter(),
                });
                Ok(None)
            }
            Value::KeyPath(ref mut items) => {
                let items = std::mem::take(items);
                stack.push(MatFrame::KeyPath {
                    out: Vec::with_capacity(items.len()),
                    iter: items.into_iter(),
                });
                Ok(None)
            }
            Value::Record(ref mut fields) => {
                stack.push(MatFrame::Record {
                    iter: std::mem::take(fields).into_iter(),
                    cur_key: None,
                    out: BTreeMap::new(),
                });
                Ok(None)
            }
            Value::Family(ref mut map) => {
                stack.push(MatFrame::FamilyMap {
                    iter: std::mem::take(map).into_iter(),
                    pending_val: None,
                    cur_key: None,
                    out: BTreeMap::new(),
                });
                Ok(None)
            }
            other => Ok(Some(other)),
        }
    }

    fn enter_mat_lazy(
        &mut self,
        fid: FamilyId,
        keep_unbounded: bool,
        stack: &mut Vec<MatFrame>,
    ) -> Result<Option<Value>, EvalBreak> {
        if keep_unbounded && self.families.is_unbounded(fid) {
            return Ok(Some(Value::Lazy(fid)));
        }
        if let Some(LazyFamilyNode::Range(r)) = self.families.get(fid) {
            return Ok(Some(Value::Range(r.clone())));
        }
        if let Some(root) = self.families.pvec_root(fid) {
            let raw = self.families.pvecs.to_vec(root);
            if raw.is_empty() || !raw.iter().any(value_has_lazy) {
                return Ok(Some(Value::Tuple(raw)));
            }
            stack.push(MatFrame::Tuple {
                out: Vec::with_capacity(raw.len()),
                iter: raw.into_iter(),
            });
            return Ok(None);
        }
        if let Some(root) = self.families.pbytes_root(fid) {
            return Ok(Some(Value::Bytes(self.families.pbytes.to_vec(root))));
        }
        if self.families.is_unbounded(fid) {
            return Err(KernelError::UnboundedFamily("materialize").into());
        }
        if let Some(LazyFamilyNode::Concrete { entries, .. }) = self.families.get(fid)
            && !map_has_lazy(entries)
        {
            return Ok(Some(Value::Family(entries.clone())));
        }
        if let Some(LazyFamilyNode::PMap { root }) = self.families.get(fid) {
            return Ok(Some(Value::Family(self.materialize_pmap_root(*root)?)));
        }
        let cursor = match self.open_cursor(fid) {
            Ok(c) => c,
            Err(EvalBreak::GenAtom(atom)) => return Ok(Some(atom)),
            Err(other) => return Err(other),
        };
        stack.push(MatFrame::LazyFamily {
            fid,
            cursor,
            cur_key: None,
            out: BTreeMap::new(),
            wrap_value: true,
        });
        Ok(None)
    }

    fn step_mat_frame(
        &mut self,
        mut frame: MatFrame,
        stack: &mut Vec<MatFrame>,
    ) -> Result<MatStep, EvalBreak> {
        match &mut frame {
            MatFrame::Tuple { iter, .. }
            | MatFrame::Atom { iter, .. }
            | MatFrame::KeyPath { iter, .. } => {
                if let Some(child) = iter.next() {
                    stack.push(frame);
                    return Ok(MatStep::Child(child));
                }
            }
            MatFrame::Record { iter, cur_key, .. } => {
                if let Some((k, v)) = iter.next() {
                    *cur_key = Some(k);
                    stack.push(frame);
                    return Ok(MatStep::Child(v));
                }
            }
            MatFrame::FamilyMap {
                iter,
                pending_val,
                cur_key,
                ..
            } => {
                if cur_key.is_some()
                    && let Some(v) = pending_val.take()
                {
                    stack.push(frame);
                    return Ok(MatStep::Child(v));
                }
                if let Some((k, v)) = iter.next() {
                    *pending_val = Some(v);
                    stack.push(frame);
                    return Ok(MatStep::Child(k));
                }
            }
            MatFrame::LazyFamily { .. } => return self.step_mat_lazy_frame(frame, stack),
        }
        let finished = match frame {
            MatFrame::Tuple { out, .. } => Value::Tuple(out),
            MatFrame::Atom { name, out, .. } => Value::Atom { name, payload: out },
            MatFrame::KeyPath { out, .. } => Value::KeyPath(out),
            MatFrame::Record { out, .. } => Value::Record(out),
            MatFrame::FamilyMap { out, .. } | MatFrame::LazyFamily { out, .. } => {
                Value::Family(out)
            }
        };
        Ok(MatStep::DoneFrame(finished))
    }

    fn step_mat_lazy_frame(
        &mut self,
        frame: MatFrame,
        stack: &mut Vec<MatFrame>,
    ) -> Result<MatStep, EvalBreak> {
        let MatFrame::LazyFamily {
            fid,
            mut cursor,
            out,
            wrap_value,
            ..
        } = frame
        else {
            return Ok(MatStep::DoneFrame(Value::Unit));
        };
        match self.next_cursor_item(&mut cursor) {
            Ok(Some((k, v))) => {
                stack.push(MatFrame::LazyFamily {
                    fid,
                    cursor,
                    cur_key: Some(k),
                    out,
                    wrap_value,
                });
                Ok(MatStep::Child(v))
            }
            Ok(None) => {
                if self.tx_journal_depth == 0 && !self.in_fix_discovery() {
                    let is_interval = !out.is_empty() && self.families.is_interval_domain(fid);
                    if let Some(slot) = self.families.get_mut(fid) {
                        *slot = LazyFamilyNode::Concrete {
                            entries: out.clone(),
                            is_interval,
                        };
                    }
                }
                Ok(MatStep::DoneFrame(Value::Family(out)))
            }
            Err(EvalBreak::GenAtom(atom)) if wrap_value => Ok(MatStep::DoneFrame(atom)),
            Err(other) => Err(other),
        }
    }
}

fn deliver_mat(stack: &mut [MatFrame], val: Value) -> Option<Value> {
    let Some(parent) = stack.last_mut() else {
        return Some(val);
    };
    match parent {
        MatFrame::Tuple { out, .. }
        | MatFrame::Atom { out, .. }
        | MatFrame::KeyPath { out, .. } => out.push(val),
        MatFrame::Record { cur_key, out, .. } => {
            if let Some(k) = cur_key.take() {
                out.insert(k, val);
            }
        }
        MatFrame::FamilyMap { cur_key, out, .. } => {
            if let Some(k) = cur_key.take() {
                out.insert(k, val);
            } else {
                *cur_key = Some(val);
            }
        }
        MatFrame::LazyFamily { cur_key, out, .. } => {
            if let Some(k) = cur_key.take() {
                out.insert(k, val);
            }
        }
    }
    None
}
