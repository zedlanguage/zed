//! Deterministic DAG-postorder registry for explicit resources (ports, FFI handles,
//! tokens) (`design/05-01 §2.3 & §2.9(3)-(4)`).

use std::collections::BinaryHeap;
use std::fmt;

use thiserror::Error;

/// Unique handle identifying an explicit resource registered for deterministic
/// DAG-postorder finalization (ports, FFI handles, tokens).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ResourceId(pub u32);

/// Error returned by [`ResourceFinalizerRegistry`] operations.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResourceError {
    /// Resource handle does not exist in this registry.
    #[error("unknown resource handle {id:?}")]
    UnknownResource {
        /// Offending resource handle.
        id: ResourceId,
    },
    /// Dependency handle referenced by `dependent` does not exist.
    #[error("resource {dependent:?} references unknown dependency {dependency:?}")]
    UnknownDependency {
        /// Dependent (consumer) resource handle.
        dependent: ResourceId,
        /// Missing dependency resource handle.
        dependency: ResourceId,
    },
    /// Resource was already finalized.
    #[error("resource {id:?} has already been released")]
    AlreadyReleased {
        /// Already-released resource handle.
        id: ResourceId,
    },
    /// Dependency resource was already finalized before `dependent` attached to it.
    #[error("resource {dependent:?} cannot depend on already-released resource {dependency:?}")]
    AlreadyReleasedDependency {
        /// Dependent resource handle.
        dependent: ResourceId,
        /// Already-released dependency handle.
        dependency: ResourceId,
    },
    /// Adding edge `dependent -> dependency` would introduce a dependency cycle.
    #[error("cyclic resource dependency detected: {dependent:?} -> {dependency:?}")]
    CyclicDependency {
        /// Dependent resource handle.
        dependent: ResourceId,
        /// Dependency resource handle creating the cycle.
        dependency: ResourceId,
    },
    /// Attempted early release of a resource that still has unreleased dependents.
    #[error("cannot release resource {id:?} while {dependent_count} dependent(s) remain active")]
    HasActiveDependents {
        /// Resource handle whose early release was rejected.
        id: ResourceId,
        /// Number of unreleased resources currently depending on `id`.
        dependent_count: usize,
    },
    /// Registry reached the `u32::MAX` resource capacity bound.
    #[error("resource finalizer registry capacity overflow")]
    CapacityOverflow,
}

type FinalizerFn<C> = Box<dyn FnOnce(&mut C)>;

struct ResourceEntry<C> {
    label: &'static str,
    deps: Vec<ResourceId>,
    active_dependents: usize,
    active_pos: usize,
    released: bool,
    finalizer: Option<FinalizerFn<C>>,
}

/// Deterministic DAG-postorder registry for explicit resources (ports, FFI handles, tokens).
///
/// An edge `dependent -> dependency` guarantees `dependent` is finalized strictly before
/// `dependency` (`design/05-01 §2.3`). Ready-heap capacity is reserved during [`Self::register`]
/// so [`Self::release_all`] executes in `O(active)` time with **zero heap allocation**
/// during shutdown.
pub struct ResourceFinalizerRegistry<C = ()> {
    entries: Vec<ResourceEntry<C>>,
    active_ids: Vec<ResourceId>,
    active_count: usize,
    ready_heap: BinaryHeap<ResourceId>,
    visit_marks: Vec<u32>,
    visit_epoch: u32,
    visit_stack: Vec<ResourceId>,
}

impl<C> Default for ResourceFinalizerRegistry<C> {
    fn default() -> Self {
        Self::new()
    }
}

impl<C> fmt::Debug for ResourceFinalizerRegistry<C> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResourceFinalizerRegistry")
            .field("total_registered", &self.entries.len())
            .field("active_count", &self.active_count)
            .finish()
    }
}

impl<C> ResourceFinalizerRegistry<C> {
    /// Creates an empty explicit-resource finalizer registry.
    #[must_use]
    pub fn new() -> Self {
        Self {
            entries: Vec::new(),
            active_ids: Vec::new(),
            active_count: 0,
            ready_heap: BinaryHeap::new(),
            visit_marks: Vec::new(),
            visit_epoch: 0,
            visit_stack: Vec::new(),
        }
    }

    /// Number of currently active (not yet finalized) explicit resources.
    #[must_use]
    pub const fn active_count(&self) -> usize {
        self.active_count
    }

    /// Total number of resources ever registered in this registry.
    #[must_use]
    pub const fn total_registered(&self) -> usize {
        self.entries.len()
    }

    /// Returns `Some(true)` if `id` was already released, `Some(false)` if still active,
    /// or `None` if `id` is unknown.
    #[must_use]
    pub fn is_released(&self, id: ResourceId) -> Option<bool> {
        self.entries.get(id.0 as usize).map(|e| e.released)
    }

    /// Returns the count of currently active dependents referencing `id`, or `None` if unknown.
    #[must_use]
    pub fn active_dependents(&self, id: ResourceId) -> Option<usize> {
        self.entries.get(id.0 as usize).map(|e| e.active_dependents)
    }

    /// Registers an explicit resource with `label`, dependency handles `deps`, and `finalizer`.
    ///
    /// Every resource in `deps` must already exist and remain unreleased; this guarantees
    /// `self` stays acyclic upon registration. Duplicate entries in `deps` are deduplicated.
    pub fn register<F>(
        &mut self,
        label: &'static str,
        deps: &[ResourceId],
        finalizer: F,
    ) -> Result<ResourceId, ResourceError>
    where
        F: FnOnce(&mut C) + 'static,
    {
        self.register_boxed(label, deps, Box::new(finalizer))
    }

    fn register_boxed(
        &mut self,
        label: &'static str,
        deps: &[ResourceId],
        finalizer: FinalizerFn<C>,
    ) -> Result<ResourceId, ResourceError> {
        let raw_id =
            u32::try_from(self.entries.len()).map_err(|_| ResourceError::CapacityOverflow)?;
        let id = ResourceId(raw_id);
        let mut unique_deps: Vec<ResourceId> = deps.to_vec();
        unique_deps.sort_unstable();
        unique_deps.dedup();
        for &dep in &unique_deps {
            let Some(entry) = self.entries.get(dep.0 as usize) else {
                return Err(ResourceError::UnknownDependency {
                    dependent: id,
                    dependency: dep,
                });
            };
            if entry.released {
                return Err(ResourceError::AlreadyReleasedDependency {
                    dependent: id,
                    dependency: dep,
                });
            }
        }
        self.ready_heap.reserve(self.active_count + 1);
        for &dep in &unique_deps {
            self.entries[dep.0 as usize].active_dependents += 1;
        }
        let active_pos = self.active_ids.len();
        self.active_ids.push(id);
        self.entries.push(ResourceEntry {
            label,
            deps: unique_deps,
            active_dependents: 0,
            active_pos,
            released: false,
            finalizer: Some(finalizer),
        });
        self.active_count += 1;
        Ok(id)
    }

    /// Adds a dependency edge `dependent -> dependency` after registration, failing closed
    /// on unknown handles, released handles, or any cycle (checked iteratively).
    pub fn add_dependency(
        &mut self,
        dependent: ResourceId,
        dependency: ResourceId,
    ) -> Result<(), ResourceError> {
        let Some(dep_entry) = self.entries.get(dependent.0 as usize) else {
            return Err(ResourceError::UnknownResource { id: dependent });
        };
        if dep_entry.released {
            return Err(ResourceError::AlreadyReleased { id: dependent });
        }
        let Some(target_entry) = self.entries.get(dependency.0 as usize) else {
            return Err(ResourceError::UnknownDependency {
                dependent,
                dependency,
            });
        };
        if target_entry.released {
            return Err(ResourceError::AlreadyReleasedDependency {
                dependent,
                dependency,
            });
        }
        if dependent == dependency {
            return Err(ResourceError::CyclicDependency {
                dependent,
                dependency,
            });
        }
        let insert_pos = match self.entries[dependent.0 as usize]
            .deps
            .binary_search(&dependency)
        {
            Ok(_) => return Ok(()),
            Err(pos) => pos,
        };
        if self.reaches_iteratively(dependency, dependent) {
            return Err(ResourceError::CyclicDependency {
                dependent,
                dependency,
            });
        }
        self.entries[dependent.0 as usize]
            .deps
            .insert(insert_pos, dependency);
        self.entries[dependency.0 as usize].active_dependents += 1;
        Ok(())
    }

    /// Releases a single explicit resource `id` immediately iff zero active dependents
    /// currently reference it; otherwise fails closed with [`ResourceError::HasActiveDependents`].
    pub fn release_one(
        &mut self,
        id: ResourceId,
        ctx: &mut C,
    ) -> Result<&'static str, ResourceError> {
        let idx = id.0 as usize;
        let Some(entry) = self.entries.get(idx) else {
            return Err(ResourceError::UnknownResource { id });
        };
        if entry.released {
            return Err(ResourceError::AlreadyReleased { id });
        }
        if entry.active_dependents > 0 {
            return Err(ResourceError::HasActiveDependents {
                id,
                dependent_count: entry.active_dependents,
            });
        }
        let label = self.entries[idx].label;
        let finalizer = self.entries[idx].finalizer.take();
        self.entries[idx].released = true;
        self.active_count -= 1;
        self.remove_active(idx);
        let dep_len = self.entries[idx].deps.len();
        for di in 0..dep_len {
            let dep_idx = self.entries[idx].deps[di].0 as usize;
            self.entries[dep_idx].active_dependents -= 1;
        }
        if let Some(f) = finalizer {
            f(ctx);
        }
        Ok(label)
    }

    /// Executes all remaining explicit-resource finalizers in strict deterministic
    /// DAG postorder (consumers before dependencies, higher [`ResourceId`] first among
    /// independent ready resources) with **zero heap allocation**.
    pub fn release_all(&mut self, ctx: &mut C) -> usize {
        self.release_all_inner(ctx, &mut |_, _| {})
    }

    /// Executes all remaining explicit-resource finalizers in strict deterministic
    /// DAG postorder, invoking `on_release(id, label)` for each released resource
    /// with **zero heap allocation**.
    pub fn release_all_with_observer(
        &mut self,
        ctx: &mut C,
        mut on_release: impl FnMut(ResourceId, &'static str),
    ) -> usize {
        self.release_all_inner(ctx, &mut on_release)
    }

    fn release_all_inner(
        &mut self,
        ctx: &mut C,
        on_release: &mut dyn FnMut(ResourceId, &'static str),
    ) -> usize {
        if self.active_count == 0 {
            return 0;
        }
        self.ready_heap.clear();
        for &id in &self.active_ids {
            let entry = &self.entries[id.0 as usize];
            if !entry.released && entry.active_dependents == 0 {
                self.ready_heap.push(id);
            }
        }
        let mut released = 0usize;
        while let Some(id) = self.ready_heap.pop() {
            let idx = id.0 as usize;
            let label = self.entries[idx].label;
            let finalizer = self.entries[idx].finalizer.take();
            self.entries[idx].released = true;
            self.active_count -= 1;
            self.remove_active(idx);
            let dep_len = self.entries[idx].deps.len();
            for di in 0..dep_len {
                let dep_id = self.entries[idx].deps[di];
                let dep_idx = dep_id.0 as usize;
                self.entries[dep_idx].active_dependents -= 1;
                if !self.entries[dep_idx].released && self.entries[dep_idx].active_dependents == 0 {
                    self.ready_heap.push(dep_id);
                }
            }
            if let Some(f) = finalizer {
                f(ctx);
            }
            on_release(id, label);
            released += 1;
        }
        released
    }

    #[inline]
    fn remove_active(&mut self, idx: usize) {
        let pos = self.entries[idx].active_pos;
        let _ = self.active_ids.swap_remove(pos);
        if pos < self.active_ids.len() {
            let moved = self.active_ids[pos];
            self.entries[moved.0 as usize].active_pos = pos;
        }
        self.entries[idx].active_pos = usize::MAX;
    }

    fn reaches_iteratively(&mut self, start: ResourceId, target: ResourceId) -> bool {
        if self.entries[target.0 as usize].active_dependents == 0
            || self.entries[start.0 as usize].deps.is_empty()
        {
            return false;
        }
        if self.visit_marks.len() < self.entries.len() {
            self.visit_marks.resize(self.entries.len(), 0);
        }
        let epoch = self.next_visit_epoch();
        self.visit_stack.clear();
        self.visit_stack.push(start);
        while let Some(cur) = self.visit_stack.pop() {
            if cur == target {
                return true;
            }
            let idx = cur.0 as usize;
            if self.visit_marks[idx] == epoch {
                continue;
            }
            self.visit_marks[idx] = epoch;
            for &next in &self.entries[idx].deps {
                if self.visit_marks[next.0 as usize] != epoch {
                    self.visit_stack.push(next);
                }
            }
        }
        false
    }

    #[inline]
    fn next_visit_epoch(&mut self) -> u32 {
        self.visit_epoch = self.visit_epoch.wrapping_add(1);
        if self.visit_epoch == 0 {
            self.visit_marks.fill(0);
            self.visit_epoch = 1;
        }
        self.visit_epoch
    }
}
