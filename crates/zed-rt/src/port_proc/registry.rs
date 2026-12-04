//! Zero-allocation Step-2 stop-release table for spawned child processes registered
//! with [`crate::ResourceFinalizerRegistry`] (`R5-01a/net-proc`).

#![forbid(unsafe_code)]

use crate::iter_drop::{ResourceFinalizerRegistry, ResourceId};

use super::ChildHandle;
use super::types::ProcError;

/// Lightweight handle identifying a child registered in [`ProcResourceTable`] and
/// [`ResourceFinalizerRegistry`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RegisteredProcHandle {
    slot: usize,
    resource_id: ResourceId,
}

impl RegisteredProcHandle {
    /// Returns the DAG finalizer [`ResourceId`].
    #[must_use]
    pub const fn resource_id(self) -> ResourceId {
        self.resource_id
    }

    /// Returns the table slot index.
    #[must_use]
    pub const fn slot(self) -> usize {
        self.slot
    }
}

/// Owned table of spawned child processes stopped and reaped in strict DAG postorder by
/// [`ResourceFinalizerRegistry::release_all`] with **zero heap allocation**.
#[derive(Default)]
pub struct ProcResourceTable {
    slots: Vec<Option<ChildHandle>>,
    active_count: usize,
    stopped_count: usize,
}

impl ProcResourceTable {
    /// Creates an empty child-process resource table.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Number of currently live (not yet released) child handles.
    #[must_use]
    pub const fn active_count(&self) -> usize {
        self.active_count
    }

    /// Total number of child handles finalized so far.
    #[must_use]
    pub const fn stopped_count(&self) -> usize {
        self.stopped_count
    }

    /// Registers `child` with DAG dependencies `deps` in `registry`.
    pub fn register_child(
        &mut self,
        child: ChildHandle,
        deps: &[ResourceId],
        registry: &mut ResourceFinalizerRegistry<Self>,
    ) -> Result<RegisteredProcHandle, ProcError> {
        let slot = self.slots.len();
        let resource_id = registry.register("proc.child", deps, move |tbl: &mut Self| {
            tbl.stop_slot_no_alloc(slot);
        })?;
        self.slots.push(Some(child));
        self.active_count += 1;
        Ok(RegisteredProcHandle { slot, resource_id })
    }

    fn stop_slot_no_alloc(&mut self, slot: usize) {
        if let Some(cell) = self.slots.get_mut(slot)
            && let Some(mut child) = cell.take()
        {
            let _ = child.stop();
            self.active_count = self.active_count.saturating_sub(1);
            self.stopped_count += 1;
        }
    }

    /// Returns mutable access to a live registered [`ChildHandle`].
    pub fn child_mut(
        &mut self,
        handle: RegisteredProcHandle,
    ) -> Result<&mut ChildHandle, ProcError> {
        self.slots
            .get_mut(handle.slot)
            .and_then(Option::as_mut)
            .ok_or(ProcError::ClosedHandle { slot: handle.slot })
    }
}
