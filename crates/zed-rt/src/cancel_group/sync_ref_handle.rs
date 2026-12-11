//! General capability-scoped [`SyncRefHandle`] supporting optimistic pure CAS
//! updates and strictly serialized single-execution effectful updates
//! (`R9-02c/eop-workflows`).

#![forbid(unsafe_code)]

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError, RwLock};

use super::lock_unpoison;
use super::sync_ref::{
    CasModifyOutcome, CasUpdateOutcome, EffectModifyOutcome, EffectUpdateOutcome,
    EopEffectUpdateError, EopRefError, RefCapabilityGrant, RefTelemetry, UpdaterEffectContract,
};

struct CommitSlot<T> {
    version: u64,
    value: Arc<T>,
}

struct SyncRefInner<T> {
    commit: Mutex<CommitSlot<T>>,
    snapshot: RwLock<(u64, Arc<T>)>,
    cas_commits: AtomicU64,
    cas_retries: AtomicU64,
    effect_commits: AtomicU64,
    effect_invocations: AtomicU64,
    cap: RefCapabilityGrant,
}

/// General capability-scoped `SyncRef` supporting both pure optimistic CAS
/// updates and strictly serialized single-execution effectful updates.
pub struct SyncRefHandle<T> {
    inner: Arc<SyncRefInner<T>>,
}

impl<T> Clone for SyncRefHandle<T> {
    fn clone(&self) -> Self {
        Self {
            inner: Arc::clone(&self.inner),
        }
    }
}

impl<T: Send + Sync + 'static> SyncRefHandle<T> {
    /// Creates a granted [`SyncRefHandle`] initialized to `initial`.
    #[must_use]
    pub fn new(initial: T) -> Self {
        Self::with_capability(initial, RefCapabilityGrant::granted("sync_ref"))
    }

    /// Creates a capability-scoped [`SyncRefHandle`] initialized to `initial`.
    #[must_use]
    pub fn with_capability(initial: T, cap: RefCapabilityGrant) -> Self {
        let arc = Arc::new(initial);
        Self {
            inner: Arc::new(SyncRefInner {
                commit: Mutex::new(CommitSlot {
                    version: 0,
                    value: Arc::clone(&arc),
                }),
                snapshot: RwLock::new((0, arc)),
                cas_commits: AtomicU64::new(0),
                cas_retries: AtomicU64::new(0),
                effect_commits: AtomicU64::new(0),
                effect_invocations: AtomicU64::new(0),
                cap,
            }),
        }
    }

    /// `O(1)` zero-allocation snapshot read (`Arc::clone`), never blocked by an
    /// in-flight `update_effect` computation.
    #[inline]
    pub fn get_snapshot(&self) -> Result<Arc<T>, EopRefError> {
        self.inner.cap.check()?;
        let guard = self
            .inner
            .snapshot
            .read()
            .unwrap_or_else(PoisonError::into_inner);
        Ok(Arc::clone(&guard.1))
    }

    /// Returns the monotonically increasing committed state version (`O(1)`).
    #[inline]
    #[must_use]
    pub fn version(&self) -> u64 {
        self.inner
            .snapshot
            .read()
            .unwrap_or_else(PoisonError::into_inner)
            .0
    }

    /// Optimistic lock-free pure update gated strictly on `!readsExternal && !writesExternal`.
    pub fn update_pure<F>(
        &self,
        contract: UpdaterEffectContract,
        mut f: F,
    ) -> Result<CasUpdateOutcome<Arc<T>>, EopRefError>
    where
        F: FnMut(&T) -> T,
    {
        let out = self.modify_pure(contract, |cur| (f(cur), ()))?;
        Ok(CasUpdateOutcome {
            previous: out.previous,
            current: out.current,
            retries: out.retries,
        })
    }

    /// Optimistic lock-free pure modify returning `(new_state, output)` with retry telemetry.
    pub fn modify_pure<R, F>(
        &self,
        contract: UpdaterEffectContract,
        mut f: F,
    ) -> Result<CasModifyOutcome<Arc<T>, R>, EopRefError>
    where
        F: FnMut(&T) -> (T, R),
    {
        self.modify_pure_dyn(contract, &mut f)
    }

    fn modify_pure_dyn<R>(
        &self,
        contract: UpdaterEffectContract,
        f: &mut dyn FnMut(&T) -> (T, R),
    ) -> Result<CasModifyOutcome<Arc<T>, R>, EopRefError> {
        self.inner.cap.check()?;
        contract.require_pure_for_cas()?;
        let (mut seen_ver, mut snap) = {
            let guard = self
                .inner
                .snapshot
                .read()
                .unwrap_or_else(PoisonError::into_inner);
            (guard.0, Arc::clone(&guard.1))
        };
        let mut retries = 0u64;
        loop {
            let (next_val, output) = f(&snap);
            let mut commit = lock_unpoison(&self.inner.commit);
            if commit.version == seen_ver {
                let next_arc = Arc::new(next_val);
                let new_ver = seen_ver.wrapping_add(1);
                self.publish_commit(&mut commit, new_ver, Arc::clone(&next_arc));
                self.inner.cas_commits.fetch_add(1, Ordering::Relaxed);
                if retries > 0 {
                    self.inner.cas_retries.fetch_add(retries, Ordering::Relaxed);
                }
                return Ok(CasModifyOutcome {
                    previous: snap,
                    current: next_arc,
                    output,
                    retries,
                });
            }
            seen_ver = commit.version;
            snap = Arc::clone(&commit.value);
            retries = retries.saturating_add(1);
        }
    }

    /// Strictly serialized effectful state update executing `f` **strictly once**
    /// (`FnOnce` — never re-executed on contention).
    pub fn update_effect<F>(&self, f: F) -> Result<EffectUpdateOutcome<Arc<T>>, EopRefError>
    where
        F: FnOnce(&T) -> T,
    {
        let out = self.modify_effect(|cur| (f(cur), ()))?;
        Ok(EffectUpdateOutcome {
            previous: out.previous,
            current: out.current,
        })
    }

    /// Strictly serialized effectful modify executing `f` **strictly once**,
    /// returning `(new_state, output)`.
    pub fn modify_effect<R, F>(&self, f: F) -> Result<EffectModifyOutcome<Arc<T>, R>, EopRefError>
    where
        F: FnOnce(&T) -> (T, R),
    {
        self.inner.cap.check()?;
        let mut commit = lock_unpoison(&self.inner.commit);
        let previous = Arc::clone(&commit.value);
        self.inner
            .effect_invocations
            .fetch_add(1, Ordering::Relaxed);
        let (next_val, output) = f(&previous);
        let next_arc = Arc::new(next_val);
        let new_ver = commit.version.wrapping_add(1);
        self.publish_commit(&mut commit, new_ver, Arc::clone(&next_arc));
        self.inner.effect_commits.fetch_add(1, Ordering::Relaxed);
        Ok(EffectModifyOutcome {
            previous,
            current: next_arc,
            output,
        })
    }

    /// Fallible serialized effectful update: executes `f` strictly once and rolls
    /// back atomically (state unchanged) if `f` returns `Err(e)`.
    pub fn try_update_effect<E, F>(
        &self,
        f: F,
    ) -> Result<EffectUpdateOutcome<Arc<T>>, EopEffectUpdateError<E>>
    where
        F: FnOnce(&T) -> Result<T, E>,
    {
        let out = self.try_modify_effect(|cur| f(cur).map(|n| (n, ())))?;
        Ok(EffectUpdateOutcome {
            previous: out.previous,
            current: out.current,
        })
    }

    /// Fallible serialized effectful modify: executes `f` strictly once and leaves
    /// state untouched if `f` returns `Err(e)`.
    pub fn try_modify_effect<R, E, F>(
        &self,
        f: F,
    ) -> Result<EffectModifyOutcome<Arc<T>, R>, EopEffectUpdateError<E>>
    where
        F: FnOnce(&T) -> Result<(T, R), E>,
    {
        self.inner.cap.check()?;
        let mut commit = lock_unpoison(&self.inner.commit);
        let previous = Arc::clone(&commit.value);
        self.inner
            .effect_invocations
            .fetch_add(1, Ordering::Relaxed);
        let (next_val, output) = f(&previous).map_err(EopEffectUpdateError::UpdaterFailed)?;
        let next_arc = Arc::new(next_val);
        let new_ver = commit.version.wrapping_add(1);
        self.publish_commit(&mut commit, new_ver, Arc::clone(&next_arc));
        self.inner.effect_commits.fetch_add(1, Ordering::Relaxed);
        Ok(EffectModifyOutcome {
            previous,
            current: next_arc,
            output,
        })
    }

    /// Returns cumulative CAS and serialized-effect telemetry (`O(1)`).
    #[inline]
    #[must_use]
    pub fn telemetry(&self) -> RefTelemetry {
        RefTelemetry {
            cas_commits: self.inner.cas_commits.load(Ordering::Relaxed),
            cas_retries: self.inner.cas_retries.load(Ordering::Relaxed),
            effect_commits: self.inner.effect_commits.load(Ordering::Relaxed),
            effect_invocations: self.inner.effect_invocations.load(Ordering::Relaxed),
        }
    }

    fn publish_commit(&self, commit: &mut CommitSlot<T>, new_ver: u64, next_arc: Arc<T>) {
        {
            let mut snap = self
                .inner
                .snapshot
                .write()
                .unwrap_or_else(PoisonError::into_inner);
            *snap = (new_ver, Arc::clone(&next_arc));
        }
        commit.version = new_ver;
        commit.value = next_arc;
    }
}
