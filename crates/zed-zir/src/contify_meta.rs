//! Remap and keypath provenance preservation across contification rewrites.
//!
//! Indexes source [`crate::NodeRemapInfo`] and [`crate::ValueKeyPath`] tables in
//! `O(|remaps| + |keypaths|)` (zero work when empty) so every emitted node and
//! freshly created SSA value in the rewritten module retains its exact remap
//! certificates, collision metadata, and remapped dynamic keypath coordinates.

use zed_hash::FastHashMap;

use crate::contify_lower::vid_idx;
use crate::contify_rewrite::Rewriter;
use crate::ir::{NodeId, ValueId, ZirModule};
use crate::keypath::{KeyPath, KeyStep, ValueKeyPath};

/// Fast lookup tables for source remap and keypath annotations during rewrite.
pub(crate) struct ContifyMetaIndex {
    remap_by_node: FastHashMap<NodeId, usize>,
    keypath_by_val: FastHashMap<ValueId, usize>,
}

impl ContifyMetaIndex {
    pub(crate) fn build(src: &ZirModule) -> Self {
        let mut remap_by_node = FastHashMap::default();
        if !src.remaps.is_empty() {
            remap_by_node.reserve(src.remaps.len());
            for (idx, info) in src.remaps.iter().enumerate() {
                remap_by_node.insert(info.node, idx);
            }
        }
        let mut keypath_by_val = FastHashMap::default();
        if !src.keypaths.is_empty() {
            keypath_by_val.reserve(src.keypaths.len());
            for (idx, kp) in src.keypaths.iter().enumerate() {
                keypath_by_val.insert(kp.value, idx);
            }
        }
        Self {
            remap_by_node,
            keypath_by_val,
        }
    }

    pub(crate) fn remap_index(&self, old_node: NodeId) -> Option<usize> {
        self.remap_by_node.get(&old_node).copied()
    }

    pub(crate) fn keypath_index(&self, old_val: ValueId) -> Option<usize> {
        self.keypath_by_val.get(&old_val).copied()
    }
}

impl Rewriter<'_> {
    /// Copies the source [`crate::NodeRemapInfo`] attached to `old_node` onto `new_node`.
    pub(crate) fn copy_remap_if_present(&mut self, old_node: NodeId, new_node: NodeId) {
        let Some(idx) = self.meta.remap_index(old_node) else {
            return;
        };
        let mut info = self.src.remaps[idx].clone();
        info.node = new_node;
        let res = self.builder.attach_remap(info);
        self.record(res, ());
    }

    /// Queues a freshly created `(old_val, new_val)` pair for keypath transfer before
    /// the enclosing region unwinds its value map.
    pub(crate) fn queue_keypath_if_present(&mut self, old_val: ValueId, new_val: ValueId) {
        if let Some(kp_idx) = self.meta.keypath_index(old_val) {
            self.pending_kps.push((kp_idx, new_val));
        }
    }

    /// Remaps and attaches all keypaths queued since `kp_mark` while every value in
    /// the current region and its dominating ancestors is still live in `self.val_map`.
    pub(crate) fn flush_keypaths_since(&mut self, kp_mark: usize) {
        if self.pending_kps.len() <= kp_mark {
            return;
        }
        let drained: Vec<(usize, ValueId)> = self.pending_kps.drain(kp_mark..).collect();
        for (kp_idx, new_val) in drained {
            let src_kp = &self.src.keypaths[kp_idx];
            if let Some(remapped) = remap_keypath(src_kp, new_val, &self.val_map) {
                let res = self.builder.attach_keypath(remapped);
                self.record(res, ());
            }
        }
    }
}

fn remap_keypath(
    src_kp: &ValueKeyPath,
    new_val: ValueId,
    val_map: &[Option<ValueId>],
) -> Option<ValueKeyPath> {
    let new_source = match src_kp.source {
        None => None,
        Some(old_src) => Some(val_map.get(vid_idx(old_src)).copied().flatten()?),
    };
    let mut steps = Vec::with_capacity(src_kp.keypath.as_slice().len());
    for step in src_kp.keypath.as_slice() {
        match step {
            KeyStep::DynamicKey(old_dep) => {
                let mapped = val_map.get(vid_idx(*old_dep)).copied().flatten()?;
                steps.push(KeyStep::DynamicKey(mapped));
            }
            other => steps.push(other.clone()),
        }
    }
    Some(ValueKeyPath {
        value: new_val,
        source: new_source,
        transform: src_kp.transform.clone(),
        keypath: KeyPath::from_steps(steps),
        origin: src_kp.origin,
    })
}
