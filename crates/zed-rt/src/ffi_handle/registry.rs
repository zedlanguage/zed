//! Generational FFI handle registry storage, `O(1)` queries, intrusive
//! `held(by:)` child lists, registration, and slot finalization
//! (`design/05-06 §§3–5, 8`).

#![forbid(unsafe_code)]

use crate::heap::RtHeap;
use crate::owned::OwnedWord;

use super::types::{
    FailureAtom, FfiHandleError, HandleConsumePolicy, HandleId, HandleKind, HandleSpec, HandleState,
};

pub(crate) struct HandleSlot {
    pub(crate) generation: u32,
    pub(crate) state: HandleState,
    pub(crate) kind: HandleKind,
    pub(crate) policy: HandleConsumePolicy,
    pub(crate) keeps: Vec<HandleId>,
    pub(crate) active_dependents: usize,
    pub(crate) active_held_children: usize,
    pub(crate) first_held_child: Option<u32>,
    pub(crate) prev_held_sibling: Option<u32>,
    pub(crate) next_held_sibling: Option<u32>,
    pub(crate) pinned_word: Option<OwnedWord>,
    pub(crate) not_passed_during_stop: bool,
    pub(crate) last_failure: Option<FailureAtom>,
}

/// Safe-Rust generational FFI handle table with deterministic DAG-postorder
/// cleanup and `O(1)` zero-allocation liveness queries.
pub struct FfiHandleRegistry {
    pub(crate) slots: Vec<HandleSlot>,
    pub(crate) free_slots: Vec<u32>,
    pub(crate) live_count: usize,
    pub(crate) pinned_word_count: usize,
    pub(crate) total_registered: u64,
    pub(crate) stop_ready_stack: Vec<u32>,
    pub(crate) stop_in_degree: Vec<usize>,
    pub(crate) stop_live_snapshot: Vec<u32>,
}

impl Default for FfiHandleRegistry {
    fn default() -> Self {
        Self::new()
    }
}

impl FfiHandleRegistry {
    /// Creates an empty FFI handle registry.
    #[must_use]
    pub fn new() -> Self {
        Self {
            slots: Vec::new(),
            free_slots: Vec::new(),
            live_count: 0,
            pinned_word_count: 0,
            total_registered: 0,
            stop_ready_stack: Vec::new(),
            stop_in_degree: Vec::new(),
            stop_live_snapshot: Vec::new(),
        }
    }

    /// Creates a registry pre-sized for `capacity` handles to avoid reallocations.
    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            slots: Vec::with_capacity(capacity),
            free_slots: Vec::with_capacity(capacity),
            live_count: 0,
            pinned_word_count: 0,
            total_registered: 0,
            stop_ready_stack: Vec::with_capacity(capacity),
            stop_in_degree: Vec::with_capacity(capacity),
            stop_live_snapshot: Vec::with_capacity(capacity),
        }
    }

    /// Number of currently live handles in the registry (`O(1)`, zero-alloc).
    #[must_use]
    pub const fn live_count(&self) -> usize {
        self.live_count
    }

    /// Number of currently pinned [`OwnedWord`]s held by live handles (`O(1)`).
    #[must_use]
    pub const fn pinned_word_count(&self) -> usize {
        self.pinned_word_count
    }

    /// Monotonic count of handles registered over this registry's lifetime (`O(1)`).
    #[must_use]
    pub const fn total_registered(&self) -> u64 {
        self.total_registered
    }

    /// Returns `true` iff `id` matches a live slot with exact generation (`O(1)`, zero-alloc).
    #[must_use]
    pub fn is_live(&self, id: HandleId) -> bool {
        matches!(self.state(id), Some(HandleState::Live))
    }

    /// Returns the recorded [`HandleState`] for `id` iff its generation matches (`O(1)`).
    #[must_use]
    pub fn state(&self, id: HandleId) -> Option<HandleState> {
        let slot = self.slots.get(id.slot as usize)?;
        if slot.generation == id.generation {
            Some(slot.state)
        } else {
            None
        }
    }

    /// Returns the number of live `keeps(...)` dependents referencing `id` (`O(1)`).
    #[must_use]
    pub fn active_dependents(&self, id: HandleId) -> Option<usize> {
        let slot = self.slots.get(id.slot as usize)?;
        if slot.generation == id.generation {
            Some(slot.active_dependents)
        } else {
            None
        }
    }

    /// Returns the number of live `held(by: id)` buffers currently pinned by `id` (`O(1)`).
    #[must_use]
    pub fn active_held_children(&self, id: HandleId) -> Option<usize> {
        let slot = self.slots.get(id.slot as usize)?;
        if slot.generation == id.generation {
            Some(slot.active_held_children)
        } else {
            None
        }
    }

    /// Returns the [`HandleKind`] of `id` iff its generation matches (`O(1)`).
    #[must_use]
    pub fn kind(&self, id: HandleId) -> Option<&HandleKind> {
        let slot = self.slots.get(id.slot as usize)?;
        if slot.generation == id.generation {
            Some(&slot.kind)
        } else {
            None
        }
    }

    /// Registers a new handle without a pinned [`OwnedWord`].
    pub fn register(&mut self, spec: HandleSpec) -> Result<HandleId, FfiHandleError> {
        match self.register_inner(spec, None) {
            Ok(id) => Ok(id),
            Err((err, _)) => Err(err),
        }
    }

    /// Registers a new handle and pins a retained [`OwnedWord`] on `heap` so
    /// the backing heap object stays alive until the handle is consumed, handed
    /// back, lost, or stop-released (`heap.live_objects() == 0` on cleanup).
    pub fn register_with_pinned_word(
        &mut self,
        spec: HandleSpec,
        word: &OwnedWord,
        heap: &mut RtHeap,
    ) -> Result<HandleId, FfiHandleError> {
        let retained = match heap.retain_owned(word) {
            Ok(w) => w,
            Err(err) => return Err(FfiHandleError::Heap(err.to_string())),
        };
        match self.register_inner(spec, Some(retained)) {
            Ok(id) => Ok(id),
            Err((err, pinned_opt)) => {
                if let Some(w) = pinned_opt {
                    let _ = heap.release(w);
                }
                Err(err)
            }
        }
    }

    fn register_inner(
        &mut self,
        spec: HandleSpec,
        pinned_word: Option<OwnedWord>,
    ) -> Result<HandleId, (FfiHandleError, Option<OwnedWord>)> {
        if let Err(err) = spec.kind.validate() {
            return Err((err, pinned_word));
        }
        if let HandleConsumePolicy::AutoRelease { ref release_fn } = spec.policy
            && release_fn.trim().is_empty()
        {
            return Err((
                FfiHandleError::EmptyIdentifier {
                    field: "release_fn",
                },
                pinned_word,
            ));
        }
        if self.free_slots.is_empty() && u32::try_from(self.slots.len()).is_err() {
            return Err((FfiHandleError::CapacityOverflow, pinned_word));
        }
        let (held_holder, unique_keeps) = match self.validate_register_deps(&spec.kind, spec.keeps)
        {
            Ok(res) => res,
            Err(err) => return Err((err, pinned_word)),
        };

        if pinned_word.is_some() {
            self.pinned_word_count += 1;
        }
        for &dep in &unique_keeps {
            self.slots[dep.slot as usize].active_dependents += 1;
        }

        let id = self.allocate_slot_checked(
            spec.kind,
            spec.policy,
            unique_keeps,
            pinned_word,
            spec.not_passed_during_stop,
        );
        if let Some(holder) = held_holder {
            self.link_held_child(holder.slot, id.slot);
        }
        self.reserve_stop_scratch();
        self.live_count += 1;
        self.total_registered += 1;
        Ok(id)
    }

    fn validate_register_deps(
        &self,
        kind: &HandleKind,
        keeps: Vec<HandleId>,
    ) -> Result<(Option<HandleId>, Vec<HandleId>), FfiHandleError> {
        let held_holder = match *kind {
            HandleKind::HeldBuffer { holder, .. } => {
                if !self.is_live(holder) {
                    return Err(FfiHandleError::InactiveDependency { dependency: holder });
                }
                Some(holder)
            }
            _ => None,
        };
        let mut unique_keeps = keeps;
        if unique_keeps.is_empty() {
            return Ok((held_holder, unique_keeps));
        }
        if let Some(holder) = held_holder {
            unique_keeps.retain(|&dep| dep != holder);
        }
        if unique_keeps.len() > 1 {
            unique_keeps.sort_unstable();
            unique_keeps.dedup();
        }
        for &dep in &unique_keeps {
            if !self.is_live(dep) {
                return Err(FfiHandleError::InactiveDependency { dependency: dep });
            }
        }
        if let Some(holder) = held_holder
            && !unique_keeps.is_empty()
            && let Some(cyclic_dep) = self.find_cycle_reaching_holder(holder, &unique_keeps)
        {
            return Err(FfiHandleError::DependencyCycle {
                holder,
                dependency: cyclic_dep,
            });
        }
        Ok((held_holder, unique_keeps))
    }

    fn allocate_slot_checked(
        &mut self,
        kind: HandleKind,
        policy: HandleConsumePolicy,
        keeps: Vec<HandleId>,
        pinned_word: Option<OwnedWord>,
        not_passed_during_stop: bool,
    ) -> HandleId {
        if let Some(slot_idx) = self.free_slots.pop() {
            let slot = &mut self.slots[slot_idx as usize];
            let next_gen = slot.generation + 1;
            *slot = HandleSlot {
                generation: next_gen,
                state: HandleState::Live,
                kind,
                policy,
                keeps,
                active_dependents: 0,
                active_held_children: 0,
                first_held_child: None,
                prev_held_sibling: None,
                next_held_sibling: None,
                pinned_word,
                not_passed_during_stop,
                last_failure: None,
            };
            return HandleId::new(slot_idx, next_gen);
        }

        let slot_idx = self.slots.len() as u32;
        self.slots.push(HandleSlot {
            generation: 1,
            state: HandleState::Live,
            kind,
            policy,
            keeps,
            active_dependents: 0,
            active_held_children: 0,
            first_held_child: None,
            prev_held_sibling: None,
            next_held_sibling: None,
            pinned_word,
            not_passed_during_stop,
            last_failure: None,
        });
        HandleId::new(slot_idx, 1)
    }

    fn link_held_child(&mut self, holder_slot: u32, child_slot: u32) {
        let old_head = self.slots[holder_slot as usize].first_held_child;
        self.slots[child_slot as usize].prev_held_sibling = None;
        self.slots[child_slot as usize].next_held_sibling = old_head;
        if let Some(head) = old_head {
            self.slots[head as usize].prev_held_sibling = Some(child_slot);
        }
        self.slots[holder_slot as usize].first_held_child = Some(child_slot);
        self.slots[holder_slot as usize].active_held_children += 1;
    }

    fn unlink_held_child(&mut self, holder_slot: u32, child_slot: u32) {
        let prev = self.slots[child_slot as usize].prev_held_sibling.take();
        let next = self.slots[child_slot as usize].next_held_sibling.take();
        match prev {
            Some(p) => self.slots[p as usize].next_held_sibling = next,
            None => self.slots[holder_slot as usize].first_held_child = next,
        }
        if let Some(n) = next {
            self.slots[n as usize].prev_held_sibling = prev;
        }
        self.slots[holder_slot as usize].active_held_children -= 1;
    }

    fn find_cycle_reaching_holder(
        &self,
        holder: HandleId,
        unique_keeps: &[HandleId],
    ) -> Option<HandleId> {
        let target_slot = holder.slot;
        let mut visited = vec![false; self.slots.len()];
        let mut stack: Vec<u32> = Vec::new();
        for &dep in unique_keeps {
            stack.clear();
            stack.push(dep.slot);
            while let Some(cur) = stack.pop() {
                if cur == target_slot {
                    return Some(dep);
                }
                let idx = cur as usize;
                if visited[idx] || self.slots[idx].state != HandleState::Live {
                    continue;
                }
                visited[idx] = true;
                for &k in &self.slots[idx].keeps {
                    stack.push(k.slot);
                }
                let mut child = self.slots[idx].first_held_child;
                while let Some(c) = child {
                    stack.push(c);
                    child = self.slots[c as usize].next_held_sibling;
                }
            }
        }
        None
    }

    fn reserve_stop_scratch(&mut self) {
        let n = self.slots.len();
        if self.free_slots.capacity() < n {
            self.free_slots.reserve(n - self.free_slots.len());
        }
        if self.stop_ready_stack.capacity() < n {
            self.stop_ready_stack
                .reserve(n - self.stop_ready_stack.len());
        }
        if self.stop_in_degree.capacity() < n {
            self.stop_in_degree.reserve(n - self.stop_in_degree.len());
        }
        if self.stop_live_snapshot.capacity() < n {
            self.stop_live_snapshot
                .reserve(n - self.stop_live_snapshot.len());
        }
    }

    pub(crate) fn validate_live_slot(&self, id: HandleId) -> Result<usize, FfiHandleError> {
        let idx = id.slot as usize;
        let Some(slot) = self.slots.get(idx) else {
            return Err(FfiHandleError::UnknownHandle { id });
        };
        if slot.generation != id.generation {
            return Err(FfiHandleError::StaleGeneration {
                id,
                current_generation: slot.generation,
            });
        }
        if slot.state != HandleState::Live {
            return Err(FfiHandleError::AlreadyConsumed {
                id,
                state: slot.state,
            });
        }
        Ok(idx)
    }

    pub(crate) fn check_pinned_heap_present(
        &self,
        idx: usize,
        id: HandleId,
        heap: Option<&RtHeap>,
    ) -> Result<(), FfiHandleError> {
        let Some(ref word) = self.slots[idx].pinned_word else {
            return Ok(());
        };
        let Some(h) = heap else {
            return Err(FfiHandleError::MissingHeapForPinnedWord { id });
        };
        if !h.owns_word(word) {
            return Err(FfiHandleError::Heap(
                "pinned OwnedWord does not belong to provided RtHeap".to_owned(),
            ));
        }
        Ok(())
    }

    pub(crate) fn finalize_slot(
        &mut self,
        idx: usize,
        id: HandleId,
        terminal_state: HandleState,
        heap: Option<&mut RtHeap>,
    ) -> Result<(), FfiHandleError> {
        self.check_pinned_heap_present(idx, id, heap.as_deref())?;
        if let Some(h) = heap
            && let Some(word) = self.slots[idx].pinned_word.take()
        {
            if let Err(rel_err) = h.release(word) {
                let (recovered, err) = rel_err.into_parts();
                self.slots[idx].pinned_word = Some(recovered);
                return Err(FfiHandleError::Heap(err.to_string()));
            }
            self.pinned_word_count -= 1;
        }
        let held_holder = match self.slots[idx].kind {
            HandleKind::HeldBuffer { holder, .. } => Some(holder),
            _ => None,
        };
        if let Some(holder) = held_holder {
            self.unlink_held_child(holder.slot, idx as u32);
        }
        let dep_len = self.slots[idx].keeps.len();
        for di in 0..dep_len {
            let dep = self.slots[idx].keeps[di];
            self.slots[dep.slot as usize].active_dependents -= 1;
        }
        self.slots[idx].state = terminal_state;
        self.live_count -= 1;
        if self.slots[idx].generation < u32::MAX {
            self.free_slots.push(idx as u32);
        }
        Ok(())
    }
}
