//! Capability-scoped `Ref` / `SyncRef` ports for `R9-02c/eop-workflows`.
//!
//! Enforces strict separation between pure lock-free atomic CAS updates and
//! serialized effectful updates:
//! - [`PureRef<T>`]: lock-free hardware `AtomicU64` CAS loop (`0` heap
//!   allocations, `O(1)` zero-alloc [`PureRef::get_snapshot`], retry telemetry)
//!   strictly gated on `!readsExternal && !writesExternal`.
//! - [`SyncRefHandle<T>`]: general capability-scoped reference supporting
//!   optimistic pure CAS (`update_pure`/`modify_pure`), strictly serialized
//!   single-execution effectful updates (`update_effect`/`modify_effect` taking
//!   `FnOnce` so an effectful updater can never re-execute on contention), and
//!   non-blocking `O(1)` zero-alloc [`SyncRefHandle::get_snapshot`].

#![forbid(unsafe_code)]

use std::marker::PhantomData;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use thiserror::Error;

pub use super::sync_ref_handle::SyncRefHandle;
use crate::word::CANON_NAN_BITS;

/// Static/runtime effect contract carried by a state-update closure.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct UpdaterEffectContract {
    /// `true` iff the updater reads external port state (`readsExternal`).
    pub reads_external: bool,
    /// `true` iff the updater mutates external port state (`writesExternal`).
    pub writes_external: bool,
}

impl UpdaterEffectContract {
    /// Structurally pure updater (`!readsExternal && !writesExternal`), legal in CAS.
    pub const PURE: Self = Self {
        reads_external: false,
        writes_external: false,
    };
    /// External-reading updater (`readsExternal == true`), forbidden in CAS.
    pub const READS_EXTERNAL: Self = Self {
        reads_external: true,
        writes_external: false,
    };
    /// External-writing updater (`writesExternal == true`), forbidden in CAS.
    pub const WRITES_EXTERNAL: Self = Self {
        reads_external: false,
        writes_external: true,
    };
    /// External read+write updater, forbidden in CAS.
    pub const READ_WRITE_EXTERNAL: Self = Self {
        reads_external: true,
        writes_external: true,
    };

    /// Constructs a contract from explicit `(reads_external, writes_external)` flags.
    #[must_use]
    pub const fn new(reads_external: bool, writes_external: bool) -> Self {
        Self {
            reads_external,
            writes_external,
        }
    }

    /// Returns `true` iff `!reads_external && !writes_external`.
    #[inline]
    #[must_use]
    pub const fn is_pure(self) -> bool {
        !self.reads_external && !self.writes_external
    }

    /// Returns `Ok(())` iff this updater is pure; otherwise fails closed with
    /// [`EopRefError::EffectfulUpdaterForbiddenInCas`].
    #[inline]
    pub const fn require_pure_for_cas(self) -> Result<(), EopRefError> {
        if self.is_pure() {
            Ok(())
        } else {
            Err(EopRefError::EffectfulUpdaterForbiddenInCas {
                reads_external: self.reads_external,
                writes_external: self.writes_external,
            })
        }
    }
}

/// Capability grant controlling access to a scoped [`PureRef`] or [`SyncRefHandle`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RefCapabilityGrant {
    scope: &'static str,
    granted: bool,
}

impl RefCapabilityGrant {
    /// Constructs a granted capability token for `scope`.
    #[must_use]
    pub const fn granted(scope: &'static str) -> Self {
        Self {
            scope,
            granted: true,
        }
    }

    /// Constructs a denied capability token for `scope` (fails closed on access).
    #[must_use]
    pub const fn denied(scope: &'static str) -> Self {
        Self {
            scope,
            granted: false,
        }
    }

    /// Returns `true` iff access is granted.
    #[inline]
    #[must_use]
    pub const fn is_granted(self) -> bool {
        self.granted
    }

    /// Returns the capability scope label.
    #[inline]
    #[must_use]
    pub const fn scope(self) -> &'static str {
        self.scope
    }

    #[inline]
    pub(super) const fn check(self) -> Result<(), EopRefError> {
        if self.granted {
            Ok(())
        } else {
            Err(EopRefError::CapabilityDenied { scope: self.scope })
        }
    }
}

/// Fail-closed error returned by [`PureRef`] and [`SyncRefHandle`] operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Error)]
pub enum EopRefError {
    /// Effectful updater (`readsExternal || writesExternal`) was passed to a lock-free CAS API.
    #[error(
        "effectful updater (readsExternal={reads_external}, writesExternal={writes_external}) \
         is forbidden in lock-free CAS; use `update_effect` or `modify_effect`"
    )]
    EffectfulUpdaterForbiddenInCas {
        /// Whether the rejected updater carried `readsExternal`.
        reads_external: bool,
        /// Whether the rejected updater carried `writesExternal`.
        writes_external: bool,
    },
    /// Operation attempted without an active capability grant for `scope`.
    #[error("capability grant denied for scoped ref `{scope}`")]
    CapabilityDenied {
        /// Scope label naming the missing capability.
        scope: &'static str,
    },
}

/// Failure returned by fallible serialized effectful updaters (`try_update_effect` / `try_modify_effect`).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum EopEffectUpdateError<E> {
    /// Reference capability or contract check failed before invoking the updater.
    #[error(transparent)]
    Ref(#[from] EopRefError),
    /// The serialized updater returned an error; state remains atomically unchanged.
    #[error("serialized effectful updater failed")]
    UpdaterFailed(#[source] E),
}

/// Lock-free telemetry counters recorded by [`PureRef`] and [`SyncRefHandle`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct RefTelemetry {
    /// Total committed pure CAS updates/modifies.
    pub cas_commits: u64,
    /// Total CAS contention retries observed across pure updates/modifies.
    pub cas_retries: u64,
    /// Total committed serialized effectful updates/modifies.
    pub effect_commits: u64,
    /// Total serialized effectful updater invocations (always 1 per call, zero CAS retries).
    pub effect_invocations: u64,
}

/// Outcome of a linearizable pure CAS state update.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CasUpdateOutcome<T> {
    /// State observed immediately before commit.
    pub previous: T,
    /// Newly committed state.
    pub current: T,
    /// Number of CAS retries needed under concurrent contention (`0` when uncontended).
    pub retries: u64,
}

/// Outcome of a linearizable pure CAS `modify_pure` call returning `(new_state, output)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CasModifyOutcome<T, R> {
    /// State observed immediately before commit.
    pub previous: T,
    /// Newly committed state.
    pub current: T,
    /// Auxiliary output computed alongside `current`.
    pub output: R,
    /// Number of CAS retries needed under concurrent contention.
    pub retries: u64,
}

/// Outcome of a serialized single-execution `update_effect` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectUpdateOutcome<T> {
    /// State observed when the serialized critical section began.
    pub previous: T,
    /// Newly committed state.
    pub current: T,
}

/// Outcome of a serialized single-execution `modify_effect` call.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EffectModifyOutcome<T, R> {
    /// State observed when the serialized critical section began.
    pub previous: T,
    /// Newly committed state.
    pub current: T,
    /// Output produced by the single serialized invocation.
    pub output: R,
}

/// Bit-exact 64-bit scalar encoding enabling zero-allocation hardware CAS in [`PureRef`].
pub trait ScalarCasWord: Copy + Send + Sync + 'static {
    /// Encodes `self` into canonical 64-bit atomic storage bits.
    fn to_cas_bits(self) -> u64;
    /// Decodes canonical 64-bit atomic storage bits back to `Self`.
    fn from_cas_bits(bits: u64) -> Self;
}

impl ScalarCasWord for u64 {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        self
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        bits
    }
}

impl ScalarCasWord for i64 {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        self.cast_unsigned()
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        bits.cast_signed()
    }
}

impl ScalarCasWord for u32 {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        u64::from(self)
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        bits as u32
    }
}

impl ScalarCasWord for i32 {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        u64::from(self.cast_unsigned())
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        (bits as u32).cast_signed()
    }
}

impl ScalarCasWord for bool {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        u64::from(self)
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        bits != 0
    }
}

impl ScalarCasWord for f64 {
    #[inline]
    fn to_cas_bits(self) -> u64 {
        if self.is_nan() {
            CANON_NAN_BITS
        } else {
            self.to_bits()
        }
    }
    #[inline]
    fn from_cas_bits(bits: u64) -> Self {
        Self::from_bits(bits)
    }
}

struct PureRefInner {
    bits: AtomicU64,
    cas_commits: AtomicU64,
    cas_retries: AtomicU64,
    cap: RefCapabilityGrant,
}

/// Lock-free atomic scalar reference with zero-allocation CAS updates and retry telemetry.
#[derive(Clone)]
pub struct PureRef<T: ScalarCasWord> {
    inner: Arc<PureRefInner>,
    _marker: PhantomData<T>,
}

impl<T: ScalarCasWord> PureRef<T> {
    /// Creates a granted lock-free [`PureRef`] initialized to `initial`.
    #[must_use]
    pub fn new(initial: T) -> Self {
        Self::with_capability(initial, RefCapabilityGrant::granted("pure_ref"))
    }

    /// Creates a capability-scoped lock-free [`PureRef`] initialized to `initial`.
    #[must_use]
    pub fn with_capability(initial: T, cap: RefCapabilityGrant) -> Self {
        Self {
            inner: Arc::new(PureRefInner {
                bits: AtomicU64::new(initial.to_cas_bits()),
                cas_commits: AtomicU64::new(0),
                cas_retries: AtomicU64::new(0),
                cap,
            }),
            _marker: PhantomData,
        }
    }

    /// `O(1)` lock-free, zero-allocation atomic snapshot read.
    #[inline]
    pub fn get_snapshot(&self) -> Result<T, EopRefError> {
        self.inner.cap.check()?;
        Ok(T::from_cas_bits(self.inner.bits.load(Ordering::Acquire)))
    }

    /// Atomically replaces the stored value, returning the previous value (`O(1)`, zero-alloc).
    #[inline]
    pub fn set_pure(&self, contract: UpdaterEffectContract, next: T) -> Result<T, EopRefError> {
        self.inner.cap.check()?;
        contract.require_pure_for_cas()?;
        let prev = self.inner.bits.swap(next.to_cas_bits(), Ordering::AcqRel);
        self.inner.cas_commits.fetch_add(1, Ordering::Relaxed);
        Ok(T::from_cas_bits(prev))
    }

    /// Executes a lock-free CAS loop with pure updater `f`, failing closed if
    /// `contract` is effectful (`readsExternal || writesExternal`).
    #[inline]
    pub fn update_pure<F>(
        &self,
        contract: UpdaterEffectContract,
        mut f: F,
    ) -> Result<CasUpdateOutcome<T>, EopRefError>
    where
        F: FnMut(T) -> T,
    {
        let out = self.modify_pure(contract, |cur| (f(cur), ()))?;
        Ok(CasUpdateOutcome {
            previous: out.previous,
            current: out.current,
            retries: out.retries,
        })
    }

    /// Executes a lock-free CAS loop returning `(new_state, output)` with zero
    /// heap allocations and retry-count telemetry.
    #[inline]
    pub fn modify_pure<R, F>(
        &self,
        contract: UpdaterEffectContract,
        mut f: F,
    ) -> Result<CasModifyOutcome<T, R>, EopRefError>
    where
        F: FnMut(T) -> (T, R),
    {
        self.inner.cap.check()?;
        contract.require_pure_for_cas()?;
        let mut cur_bits = self.inner.bits.load(Ordering::Acquire);
        let mut retries = 0u64;
        loop {
            let previous = T::from_cas_bits(cur_bits);
            let (current, output) = f(previous);
            match self.inner.bits.compare_exchange_weak(
                cur_bits,
                current.to_cas_bits(),
                Ordering::AcqRel,
                Ordering::Acquire,
            ) {
                Ok(_) => {
                    self.inner.cas_commits.fetch_add(1, Ordering::Relaxed);
                    if retries > 0 {
                        self.inner.cas_retries.fetch_add(retries, Ordering::Relaxed);
                    }
                    return Ok(CasModifyOutcome {
                        previous,
                        current,
                        output,
                        retries,
                    });
                }
                Err(observed) => {
                    cur_bits = observed;
                    retries = retries.saturating_add(1);
                    std::hint::spin_loop();
                }
            }
        }
    }

    /// Returns cumulative lock-free CAS commit and retry telemetry (`O(1)`).
    #[inline]
    #[must_use]
    pub fn telemetry(&self) -> RefTelemetry {
        RefTelemetry {
            cas_commits: self.inner.cas_commits.load(Ordering::Relaxed),
            cas_retries: self.inner.cas_retries.load(Ordering::Relaxed),
            effect_commits: 0,
            effect_invocations: 0,
        }
    }
}
