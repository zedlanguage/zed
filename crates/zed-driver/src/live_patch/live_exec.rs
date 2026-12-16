//! Real native W^X registration, reactive source editing, cooperative multi-wave
//! safepoint execution, and iterative `Value -> RtHeap` conversion (`design/05-08`).

#![forbid(unsafe_code)]

use zed_kernel::Value;
use zed_rt::{OwnedWord, RtContext, RtHeap};
use zed_syntax::SyntaxMode;

use crate::live_eval::WxPageId;
use crate::live_patch::diff::{ReactiveDiffPlan, rollback_code_only};
use crate::live_patch::engine::LivePatchEngine;
use crate::live_patch::reconcile::release_word;
use crate::live_patch::stack_osr::LiveStackSnapshot;
use crate::live_patch::txn::PatchUndo;
use crate::live_patch::types::{FnSlotId, LivePatchCap, LivePatchError};
use crate::live_patch::zir_extract::ExtractedSourceModule;

/// Cooperative execution frame handle binding a live function slot and wave counter.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CooperativeFrameState {
    /// Active function slot executing in `LiveCodeTable`.
    pub fn_slot: FnSlotId,
    /// Real mapped `WxPageId` active at pause time.
    pub pinned_page_id: Option<WxPageId>,
    /// Completed wave / iteration generation at safepoint pause.
    pub wave_index: u64,
}

impl LivePatchEngine {
    /// Compiles real Zed `source` under `mode` (`Legacy` or `DotAssign`), verifies ZIR,
    /// and publishes EVERY function as a real sealed W^X `JitModule` page in `self.code`.
    pub fn register_zed_source_with_mode(
        &mut self,
        cap: &LivePatchCap,
        unit_name: &str,
        source: &str,
        mode: SyntaxMode,
    ) -> Result<Vec<FnSlotId>, LivePatchError> {
        let extracted = ExtractedSourceModule::extract_with_mode(cap, unit_name, source, mode)?;
        let mut undo = PatchUndo::new(&self.code);
        let mut slots = Vec::with_capacity(extracted.entries.len());
        let mut pending_callees = Vec::with_capacity(extracted.entries.len());
        for entry in &extracted.entries {
            let artifact =
                match extracted.build_verified_artifact(cap, entry.func_id, &entry.spec.name) {
                    Ok(a) => a,
                    Err(e) => {
                        rollback_code_only(&mut self.code, undo);
                        return Err(e);
                    }
                };
            match self.code.live_add_verified_fn_with_undo(
                cap,
                entry.spec.clone(),
                artifact,
                Some(&mut undo),
            ) {
                Ok(slot) => {
                    slots.push(slot);
                    pending_callees.push((slot, entry.callee_names.clone()));
                }
                Err(e) => {
                    rollback_code_only(&mut self.code, undo);
                    return Err(e);
                }
            }
        }
        for (slot, cnames) in pending_callees {
            let resolved = self.resolve_callee_slots(&cnames);
            self.code.set_slot_callees(slot, resolved);
        }
        self.unit_slots
            .entry(unit_name.to_owned())
            .or_default()
            .extend(slots.iter().copied());
        Ok(slots)
    }

    /// Compiles real Zed `new_source` under `mode` and applies 3-checkpoint reactive
    /// diffing onto real `live_eval::LiveCodeTable` W^X pages (zero recompile on cutoff).
    pub fn apply_zed_source_edit_with_mode(
        &mut self,
        cap: &LivePatchCap,
        unit_name: &str,
        new_source: &str,
        mode: SyntaxMode,
    ) -> Result<ReactiveDiffPlan, LivePatchError> {
        let extracted = ExtractedSourceModule::extract_with_mode(cap, unit_name, new_source, mode)?;
        let mut undo = PatchUndo::new(&self.code);
        match self.apply_extracted_source_inner(cap, &extracted, Some(&mut undo)) {
            Ok((plan, present_slots, _deleted)) => {
                self.unit_slots.insert(extracted.unit_name, present_slots);
                Ok(plan)
            }
            Err(e) => {
                rollback_code_only(&mut self.code, undo);
                Err(e)
            }
        }
    }

    pub(crate) fn apply_extracted_source_inner(
        &mut self,
        cap: &LivePatchCap,
        extracted: &ExtractedSourceModule,
        mut undo: Option<&mut PatchUndo>,
    ) -> Result<
        (
            ReactiveDiffPlan,
            std::collections::BTreeSet<FnSlotId>,
            Vec<FnSlotId>,
        ),
        LivePatchError,
    > {
        let mut pending_edits = Vec::new();
        let mut new_callees = Vec::new();
        let mut present_slots = std::collections::BTreeSet::new();
        for entry in &extracted.entries {
            if let Some(slot) = self.code.slot_by_name(&entry.spec.name) {
                present_slots.insert(slot);
                pending_edits.push((
                    slot,
                    entry.spec.clone(),
                    entry.callee_names.clone(),
                    entry.func_id,
                ));
            } else {
                let artifact =
                    extracted.build_verified_artifact(cap, entry.func_id, &entry.spec.name)?;
                let slot = self.code.live_add_verified_fn_with_undo(
                    cap,
                    entry.spec.clone(),
                    artifact,
                    undo.as_deref_mut(),
                )?;
                present_slots.insert(slot);
                new_callees.push((slot, entry.callee_names.clone()));
            }
        }
        let deleted_slots: Vec<FnSlotId> = self
            .unit_slots
            .get(&extracted.unit_name)
            .map(|prev| prev.difference(&present_slots).copied().collect())
            .unwrap_or_default();
        for slot in &deleted_slots {
            if self.code.slots.get(slot).is_some_and(|s| !s.tombstoned) {
                self.code
                    .tombstone_slot_deferred_with_undo(cap, *slot, undo.as_deref_mut())?;
            }
        }
        for (slot, cnames) in new_callees {
            let resolved = self.resolve_callee_slots(&cnames);
            self.code
                .set_slot_callees_with_undo(slot, resolved, undo.as_deref_mut());
        }
        let mut edits = Vec::with_capacity(pending_edits.len());
        for (slot, mut spec, cnames, func_id) in pending_edits {
            spec.callees = self.resolve_callee_slots(&cnames);
            edits.push((slot, spec, func_id));
        }
        let plan = self
            .code
            .apply_reactive_source_edits(cap, &edits, extracted, undo)?;
        Ok((plan, present_slots, deleted_slots))
    }

    /// Invokes a live compiled Zed slot natively through the embedded `live_eval::LiveCodeTable`.
    pub fn invoke_native_slot(
        &mut self,
        slot: FnSlotId,
        args: &[Value],
    ) -> Result<Value, LivePatchError> {
        self.code.invoke_slot(slot, args)
    }

    /// Invokes a live compiled Zed slot directly on Perceus [`OwnedWord`]s inside `rt`.
    pub fn invoke_native_slot_owned(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, LivePatchError> {
        self.code.invoke_native_slot_owned_ref(slot, rt, args)
    }

    /// Strictly `O(1)` zero-allocation native `i64 -> i64` invocation on a live W^X slot.
    pub fn invoke_native_slot_i64_zero_alloc(
        &self,
        slot: FnSlotId,
        rt: &mut RtContext,
        arg: &OwnedWord,
    ) -> Result<i64, LivePatchError> {
        self.code.invoke_slot_i64_zero_alloc(slot, rt, arg)
    }

    /// Executes `total_waves` native generations of `slot` (`state' = slot(state)`),
    /// yielding at a clean cooperative Perceus safepoint between EVERY wave so live
    /// patches can splice new W^X code and reconcile state with zero heap leaks.
    pub fn run_cooperative_waves<F>(
        &mut self,
        rt: &mut RtContext,
        slot: FnSlotId,
        initial_state: OwnedWord,
        total_waves: u64,
        mut on_safepoint: F,
    ) -> Result<OwnedWord, LivePatchError>
    where
        F: FnMut(u64, &mut Self, &mut RtContext, &mut OwnedWord) -> Result<(), LivePatchError>,
    {
        let mut state = initial_state;
        for wave in 0..total_waves {
            let _requested = self.barrier.poll_safepoint_o1();
            if let Err(err) = on_safepoint(wave, self, rt, &mut state) {
                let _ = release_word(&mut rt.heap, state);
                return Err(err);
            }
            let next = match self.code.invoke_native_slot_owned_ref(slot, rt, &[&state]) {
                Ok(w) => w,
                Err(err) => {
                    let _ = release_word(&mut rt.heap, state);
                    return Err(err);
                }
            };
            release_word(&mut rt.heap, state)?;
            state = next;
        }
        Ok(state)
    }

    /// Finishes an in-flight Tier-3 Policy-A deferred frame by invoking its pinned old
    /// W^X page (`old_page_id`), then unpins deferred epochs and drains the superseded page.
    pub fn finish_deferred_frame_native(
        &mut self,
        stack: &mut LiveStackSnapshot,
        old_page_id: WxPageId,
        args: &[Value],
    ) -> Result<(Value, usize), LivePatchError> {
        let old_output = self.code.invoke_pinned_wx_page(old_page_id, args)?;
        let reclaimed = self.complete_deferred_frames(stack);
        Ok((old_output, reclaimed))
    }
}

enum HeapConvWork<'a> {
    Eval(&'a Value),
    BuildTuple(usize),
    BuildRecord(Vec<u32>),
}

/// Strictly iterative conversion from kernel [`Value`] into a Perceus [`OwnedWord`]
/// allocated directly inside `heap` (zero recursion, zero leaks on error).
pub(crate) fn value_to_heap_word(
    heap: &mut RtHeap,
    root: &Value,
) -> Result<OwnedWord, LivePatchError> {
    let mut work = vec![HeapConvWork::Eval(root)];
    let mut out: Vec<OwnedWord> = Vec::new();
    while let Some(step) = work.pop() {
        let res = match step {
            HeapConvWork::Eval(val) => eval_one_value(heap, val, &mut work, &mut out),
            HeapConvWork::BuildTuple(n) => build_tuple_word(heap, n, &mut out),
            HeapConvWork::BuildRecord(keys) => build_record_word(heap, &keys, &mut out),
        };
        if let Err(err) = res {
            for w in out {
                let _ = release_word(heap, w);
            }
            return Err(err);
        }
    }
    let Some(word) = out.pop() else {
        return Err(LivePatchError::NativeExecution(
            "empty stack after value_to_heap_word".to_owned(),
        ));
    };
    Ok(word)
}

fn eval_one_value<'a>(
    heap: &mut RtHeap,
    val: &'a Value,
    work: &mut Vec<HeapConvWork<'a>>,
    out: &mut Vec<OwnedWord>,
) -> Result<(), LivePatchError> {
    match val {
        Value::Unit => out.push(OwnedWord::unit()),
        Value::Bool(b) => out.push(OwnedWord::bool(*b)),
        Value::Int(n) => {
            let Some(i) = n.to_i64() else {
                return Err(LivePatchError::NativeExecution(
                    "integer out of i64 range in live_patch heap conversion".to_owned(),
                ));
            };
            out.push(OwnedWord::int(i));
        }
        Value::F64(f) => out.push(OwnedWord::f64(f.get())),
        Value::Str(s) => out.push(
            heap.alloc_rope_str_owned(s)
                .map_err(|e| LivePatchError::HeapError(e.to_string()))?,
        ),
        Value::Bytes(bs) => out.push(
            heap.alloc_bytes_owned(bs)
                .map_err(|e| LivePatchError::HeapError(e.to_string()))?,
        ),
        Value::Atom { name, payload } if payload.is_empty() => out.push(OwnedWord::atom(name.0)),
        Value::Tuple(xs) => {
            work.push(HeapConvWork::BuildTuple(xs.len()));
            for x in xs.iter().rev() {
                work.push(HeapConvWork::Eval(x));
            }
        }
        Value::Record(fields) => {
            let keys: Vec<u32> = fields.keys().map(|k| k.0).collect();
            work.push(HeapConvWork::BuildRecord(keys));
            for v in fields.values().rev() {
                work.push(HeapConvWork::Eval(v));
            }
        }
        other => {
            return Err(LivePatchError::NativeExecution(format!(
                "unsupported value variant for RtHeap conversion: {other:?}"
            )));
        }
    }
    Ok(())
}

fn build_tuple_word(
    heap: &mut RtHeap,
    count: usize,
    out: &mut Vec<OwnedWord>,
) -> Result<(), LivePatchError> {
    let start = out.len().saturating_sub(count);
    let items: Vec<OwnedWord> = out.drain(start..).collect();
    let refs: Vec<&OwnedWord> = items.iter().collect();
    let built = heap
        .alloc_tuple_owned(&refs)
        .map_err(|e| LivePatchError::HeapError(e.to_string()));
    for w in items {
        let _ = release_word(heap, w);
    }
    out.push(built?);
    Ok(())
}

fn build_record_word(
    heap: &mut RtHeap,
    keys: &[u32],
    out: &mut Vec<OwnedWord>,
) -> Result<(), LivePatchError> {
    let start = out.len().saturating_sub(keys.len());
    let items: Vec<OwnedWord> = out.drain(start..).collect();
    let pairs: Vec<(u32, &OwnedWord)> = keys.iter().copied().zip(items.iter()).collect();
    let built = heap
        .alloc_record_owned(&pairs)
        .map_err(|e| LivePatchError::HeapError(e.to_string()));
    for w in items {
        let _ = release_word(heap, w);
    }
    out.push(built?);
    Ok(())
}
