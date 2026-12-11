//! Real native W^X invocation and Perceus `ObjTag::Record` packing/unpacking
//! methods on [`super::LiveCodeTable`] (`design/05-08 §§2-4`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, RtHeap};

use crate::live_eval::{FnSlotId as EvalFnSlotId, WxPageId};
use crate::live_patch::code_table::LiveCodeTable;
use crate::live_patch::migrate::LiveRecordValue;
use crate::live_patch::reconcile::release_word;
use crate::live_patch::types::{FieldTypeTag, FnSlotId, LivePatchError};
use crate::live_patch::wx_bridge::map_eval_err;
use crate::value_codec::{kernel_to_word, word_to_kernel};

impl LiveCodeTable {
    /// Executes `slot` natively (or via adaptive tiering) in `self.eval_table`,
    /// guaranteeing exact Perceus `live_objects() == 0` teardown.
    pub fn invoke_slot(&mut self, slot: FnSlotId, args: &[Value]) -> Result<Value, LivePatchError> {
        let eval_slot = self.require_eval_slot(slot)?;
        let name = self.slots.get(&slot).map_or("<slot>", |s| s.name.as_str());
        self.eval_table
            .live_invoke(eval_slot, args)
            .map_err(|e| map_eval_err(name, e))
    }

    /// Executes a resident native W^X `slot` via shared `&self` (enabling concurrent
    /// reads during `ReconcileState` without cloning `LiveCodeTable`).
    pub fn invoke_native_slot_ref(
        &self,
        slot: FnSlotId,
        args: &[Value],
    ) -> Result<Value, LivePatchError> {
        let eval_slot = self.require_eval_slot(slot)?;
        let name = self.slots.get(&slot).map_or("<slot>", |s| s.name.as_str());
        self.eval_table
            .invoke_native_ref(eval_slot, args)
            .map_err(|e| map_eval_err(name, e))
    }

    /// Executes a resident native W^X `slot` directly on live Perceus [`OwnedWord`]s
    /// inside `rt`, returning the resulting [`OwnedWord`] with zero value-codec copies.
    pub fn invoke_native_slot_owned_ref(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LivePatchError> {
        let eval_slot = self.require_eval_slot(slot)?;
        let name = self.slots.get(&slot).map_or("<slot>", |s| s.name.as_str());
        self.eval_table
            .invoke_native_owned_ref(eval_slot, rt, args)
            .map_err(|e| map_eval_err(name, e))
    }

    /// Strictly `O(1)` zero-allocation native `i64 -> i64` invocation on a resident W^X slot.
    pub fn invoke_slot_i64_zero_alloc(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LivePatchError> {
        let eval_slot = self.require_eval_slot(slot)?;
        let name = self.slots.get(&slot).map_or("<slot>", |s| s.name.as_str());
        self.eval_table
            .live_invoke_i64_zero_alloc(eval_slot, rt, arg)
            .map_err(|e| map_eval_err(name, e))
    }

    /// Executes a still-pinned retired W^X page (`page_id`) to its return boundary
    /// during Tier-3 Policy-A deferred completion (`design/05-08 §4.3`).
    pub fn invoke_pinned_wx_page(
        &self,
        page_id: WxPageId,
        args: &[Value],
    ) -> Result<Value, LivePatchError> {
        self.eval_table
            .invoke_pinned_page(page_id, args)
            .map_err(|e| map_eval_err("pinned_wx_page", e))
    }

    /// Executes a still-pinned retired W^X page directly on live Perceus [`OwnedWord`]s.
    pub fn invoke_pinned_wx_page_owned(
        &self,
        page_id: WxPageId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LivePatchError> {
        self.eval_table
            .invoke_pinned_page_owned(page_id, rt, args)
            .map_err(|e| map_eval_err("pinned_wx_page", e))
    }

    /// Packs a reconciled [`LiveRecordValue`] into a real Perceus `ObjTag::Record`
    /// [`OwnedWord`] using the exact `SymId` field mapping of `slot`'s compiled `Interner`.
    pub fn pack_live_record_for_slot(
        &self,
        heap: &mut RtHeap,
        slot: FnSlotId,
        record: &LiveRecordValue,
    ) -> Result<OwnedWord, LivePatchError> {
        let artifact = self
            .slot_artifact(slot)
            .ok_or(LivePatchError::UnknownSlot(slot))?;
        let interner = artifact.interner();
        let mut pairs: Vec<(u32, &OwnedWord)> = Vec::with_capacity(record.fields.len());
        for (fname, (_, word)) in &record.fields {
            let sym = interner
                .get(fname)
                .ok_or_else(|| LivePatchError::IncompatibleMigration {
                    field: fname.clone(),
                    reason: format!("field `{fname}` not interned in compiled slot {slot:?}"),
                })?;
            pairs.push((sym.0, word));
        }
        heap.alloc_record_owned(&pairs)
            .map_err(|e| LivePatchError::HeapError(e.to_string()))
    }

    /// Unpacks a live `ObjTag::Record` [`OwnedWord`] produced by `slot` back into a
    /// named [`LiveRecordValue`] with independent Perceus ownership.
    pub fn unpack_record_word_for_slot(
        &self,
        rt: &mut RtContext,
        slot: FnSlotId,
        word: &OwnedWord,
        schema_id: u64,
        field_types: &BTreeMap<String, FieldTypeTag>,
    ) -> Result<LiveRecordValue, LivePatchError> {
        let artifact = self
            .slot_artifact(slot)
            .ok_or(LivePatchError::UnknownSlot(slot))?;
        let wref = word.as_ref(&rt.heap).map_err(heap_err)?;
        let val = word_to_kernel(rt, wref).map_err(heap_err)?;
        let Value::Record(raw_fields) = &val else {
            return Err(LivePatchError::NativeExecution(
                "expected Record value when unpacking live record".to_owned(),
            ));
        };
        let interner = artifact.interner();
        let mut resolved = Vec::with_capacity(raw_fields.len());
        for (&sym_id, fval) in raw_fields {
            let fname = interner.resolve(sym_id).ok_or_else(|| {
                LivePatchError::NativeExecution(format!(
                    "record field SymId({}) missing in slot interner",
                    sym_id.0
                ))
            })?;
            resolved.push((fname, fval));
        }
        let mut out_fields = BTreeMap::new();
        for (fname, fval) in resolved {
            let owned = match kernel_to_word(rt, fval) {
                Ok(w) => w,
                Err(e) => {
                    for (_, (_, w)) in out_fields {
                        let _ = release_word(&mut rt.heap, w);
                    }
                    return Err(LivePatchError::HeapError(e.to_string()));
                }
            };
            let ty = field_types.get(fname).cloned().unwrap_or(FieldTypeTag::Any);
            out_fields.insert(fname.to_owned(), (ty, owned));
        }
        Ok(LiveRecordValue {
            schema_id,
            fields: out_fields,
        })
    }

    fn require_eval_slot(&self, slot: FnSlotId) -> Result<EvalFnSlotId, LivePatchError> {
        let entry = self.resolve_callable(slot)?;
        entry.eval_slot.ok_or_else(|| {
            LivePatchError::NativeExecution(format!(
                "slot `{}` ({slot:?}) has no executable live_eval W^X backing",
                entry.name
            ))
        })
    }
}

fn heap_err<E: std::fmt::Display>(err: E) -> LivePatchError {
    LivePatchError::HeapError(err.to_string())
}
