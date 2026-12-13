//! Reusable `O(V + E)` Perceus candidate pool with exact-layout and size-class
//! LIFO stacks, lazy deletion, child-holder eviction, and `O(1)` input-overlap
//! stamping.

use std::collections::BTreeMap;

use zed_ds::Id;

use crate::ir::{NodeId, ValueId};
use crate::rc_reuse::{ReuseLayout, ReuseSizeClass};

#[derive(Clone, Copy, Debug)]
pub(super) enum DropSource {
    Entry(usize),
    Post(NodeId, usize),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct ReuseCandidate {
    pub(super) from: ValueId,
    pub(super) layout: ReuseLayout,
    pub(super) source: DropSource,
}

/// Reusable `O(V + E)` Perceus candidate pool with exact-layout and size-class
/// LIFO stacks, lazy deletion, and `O(1)` input-overlap stamping.
pub(crate) struct ReusePool {
    candidates: Vec<Option<ReuseCandidate>>,
    child_holder_ids: Vec<u32>,
    by_exact: BTreeMap<ReuseLayout, Vec<u32>>,
    by_class: BTreeMap<ReuseSizeClass, Vec<u32>>,
    skipped: Vec<u32>,
    input_stamp: Vec<u32>,
    pub(super) cur_stamp: u32,
}

impl ReusePool {
    pub(crate) fn new(value_count: usize) -> Self {
        Self {
            candidates: Vec::new(),
            child_holder_ids: Vec::new(),
            by_exact: BTreeMap::new(),
            by_class: BTreeMap::new(),
            skipped: Vec::new(),
            input_stamp: vec![0u32; value_count],
            cur_stamp: 0,
        }
    }

    pub(super) fn clear(&mut self) {
        self.candidates.clear();
        self.child_holder_ids.clear();
        self.by_exact.clear();
        self.by_class.clear();
        self.skipped.clear();
    }

    pub(super) fn evict_child_holders(&mut self) {
        while let Some(id) = self.child_holder_ids.pop() {
            if let Some(slot) = self.candidates.get_mut(id as usize) {
                *slot = None;
            }
        }
    }

    pub(super) fn push(&mut self, cand: ReuseCandidate, holds_children: bool) {
        let Ok(id) = u32::try_from(self.candidates.len()) else {
            return;
        };
        self.candidates.push(Some(cand));
        if holds_children {
            self.child_holder_ids.push(id);
        }
        self.by_exact.entry(cand.layout).or_default().push(id);
        self.by_class
            .entry(cand.layout.size_class())
            .or_default()
            .push(id);
    }

    fn stamp_inputs(&mut self, inputs: &[ValueId]) -> u32 {
        if self.cur_stamp == u32::MAX {
            self.input_stamp.fill(0);
            self.cur_stamp = 1;
        } else {
            self.cur_stamp += 1;
        }
        let stamp = self.cur_stamp;
        for &inp in inputs {
            if let Some(slot) = self.input_stamp.get_mut(inp.index()) {
                *slot = stamp;
            }
        }
        stamp
    }

    pub(super) fn take(
        &mut self,
        target_layout: ReuseLayout,
        inputs: &[ValueId],
    ) -> Option<ReuseCandidate> {
        let stamp = self.stamp_inputs(inputs);
        if let Some(stack) = self.by_exact.get_mut(&target_layout)
            && let Some(cand) = pop_non_input(
                stack,
                &mut self.candidates,
                &self.input_stamp,
                stamp,
                &mut self.skipped,
            )
        {
            return Some(cand);
        }
        let stack = self.by_class.get_mut(&target_layout.size_class())?;
        pop_non_input(
            stack,
            &mut self.candidates,
            &self.input_stamp,
            stamp,
            &mut self.skipped,
        )
    }
}

fn pop_non_input(
    stack: &mut Vec<u32>,
    candidates: &mut [Option<ReuseCandidate>],
    input_stamp: &[u32],
    stamp: u32,
    skipped: &mut Vec<u32>,
) -> Option<ReuseCandidate> {
    skipped.clear();
    let mut chosen = None;
    while let Some(id) = stack.pop() {
        let Some(slot) = candidates.get_mut(id as usize) else {
            continue;
        };
        let Some(cand) = *slot else { continue };
        if input_stamp.get(cand.from.index()).copied() == Some(stamp) {
            skipped.push(id);
            continue;
        }
        *slot = None;
        chosen = Some(cand);
        break;
    }
    while let Some(id) = skipped.pop() {
        stack.push(id);
    }
    chosen
}
