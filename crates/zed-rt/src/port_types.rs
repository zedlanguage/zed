//! Runtime capability port descriptors, stream/overflow/commutation contracts,
//! push acknowledgments, and `mustConsume` / `onAbort` metadata (`R5-01a/port-types`).
//!
//! Aligns with `design/03-06 §§6.1–6.2, 6.6–6.7, 6.9–6.10`, `design/04-04 §4`,
//! and `design/05-06 §4.1`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use thiserror::Error;

pub use crate::port_io_reason::{
    FailureAction, IoReason, IoReasonFault, MonotonicDeadline, PortAck, retry_on_eintr,
    retry_on_eintr_with_clock, retry_on_eintr_with_deadline,
};

/// Output port commit strength governing durability and retry/hedge legality
/// (`design/03-06 §6.1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CommitStrength {
    /// Wave-atomic batches: failed waves remain invisible to external observers (`#transactional`).
    Transactional,
    /// Per-key writes are retry-safe (`#idempotent(key)`).
    Idempotent,
    /// At-least-once streaming sink where emitted prefixes cannot be retracted (`#raw`).
    Raw,
}

impl CommitStrength {
    /// Returns `true` iff `retry` and `hedge` policies may attach to this port.
    ///
    /// Strictly `false` for [`Self::Raw`] (`design/03-06 §6.1`, `design/05-05 §6`).
    #[must_use]
    pub const fn allows_retry_or_hedge(self) -> bool {
        matches!(self, Self::Transactional | Self::Idempotent)
    }

    /// Returns `true` iff unique-constraint remap collisions may discharge via `| #collision`.
    #[must_use]
    pub const fn allows_collision_discharge(self) -> bool {
        matches!(self, Self::Transactional)
    }

    /// Canonical surface atom name without leading `#`.
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::Transactional => "transactional",
            Self::Idempotent => "idempotent",
            Self::Raw => "raw",
        }
    }
}

/// Pure-region kind enclosing a port operation (`design/03-01 §1.5 T-Port`, `design/03-06 §6.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PurityRegionTag {
    /// Family introduction (`fam`).
    Fam,
    /// Key/value reindex (`reindex`).
    Reindex,
    /// Domain filter (`discard`).
    Discard,
    /// Level reduction (`fold`).
    Fold,
    /// Fixpoint evaluation (`fix`).
    Fix,
}

/// Five normative port commutation classes (`design/03-06 §6.6`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CommutesClass {
    /// Any two operations yield identical results and state in either order (`#all`).
    All,
    /// Order-equivalent draws bound to keypath; never CSE'd or merged (`#interchangeable`).
    Interchangeable,
    /// Writes ordered deterministically by write keypath over ordered levels (`#keypath`).
    Keypath,
    /// Reads commute; writes commute when keys are proved distinct (`#distinctKeys`).
    DistinctKeys,
    /// No two operations commute (`#none`, default for user ports and stateful FFI).
    None,
}

impl CommutesClass {
    /// Canonical surface atom name without leading `#`.
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::All => "all",
            Self::Interchangeable => "interchangeable",
            Self::Keypath => "keypath",
            Self::DistinctKeys => "distinctKeys",
            Self::None => "none",
        }
    }

    /// Checks whether a port with this commutation class may execute inside
    /// pure region `region` (`design/03-06 §6.6`, matching `zed-kernel::port_policy`).
    #[must_use]
    pub const fn allows_in_pure_region(
        self,
        region: PurityRegionTag,
        is_push: bool,
        is_log: bool,
    ) -> bool {
        match region {
            PurityRegionTag::Fam | PurityRegionTag::Reindex | PurityRegionTag::Discard => {
                (is_push && is_log)
                    || matches!(
                        self,
                        Self::All | Self::Keypath | Self::Interchangeable | Self::DistinctKeys
                    )
            }
            PurityRegionTag::Fold | PurityRegionTag::Fix => {
                if is_push {
                    is_log || matches!(self, Self::All)
                } else {
                    matches!(self, Self::All | Self::DistinctKeys | Self::Keypath)
                }
            }
        }
    }
}

/// Port buffer overflow policy (`design/03-06 §6.9`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum OverflowPolicy {
    /// Threadlessly suspend producer until buffer space opens (`#block`).
    Block,
    /// Evict oldest unread entry (`#dropOldest`, push ports only).
    DropOldest,
    /// Drop the incoming entry (`#dropNewest`, push ports only).
    DropNewest,
    /// Reject the push immediately with `#full` acknowledgment (`#full`).
    Full,
}

impl OverflowPolicy {
    /// Returns `true` iff this policy may suspend the caller (`#block`).
    #[must_use]
    pub const fn is_blocking(self) -> bool {
        matches!(self, Self::Block)
    }

    /// Canonical surface atom name without leading `#`.
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::Block => "block",
            Self::DropOldest => "dropOldest",
            Self::DropNewest => "dropNewest",
            Self::Full => "full",
        }
    }
}

/// Six normative port buffer kinds from the `design/03-06 §6.9` overflow policy table.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortKind {
    /// Pausable input (`stdin`, `files`, child `stdout`/`stderr`, socket `input`).
    PausableInput,
    /// Inbound connection listener (`listen`).
    Listen,
    /// Output sink (`stdout`, `stderr`, file write, child `stdin`, socket `output`, `log`).
    Output,
    /// Demand-driven call port (store, FFI, peer, `randomBytes`).
    Call,
    /// Non-pausing external source (`clock`, input devices, datagram socket).
    NonPausingSource,
    /// Process signal stream (`m.signals`, fixed 1 unread slot per signal).
    Signals,
}

impl PortKind {
    /// Default overflow policy declared by this port kind (`None` when explicit
    /// policy/coalesce is mandatory or fixed by the runtime).
    #[must_use]
    pub const fn default_overflow(self) -> Option<OverflowPolicy> {
        match self {
            Self::PausableInput | Self::Listen | Self::Output | Self::Call => {
                Some(OverflowPolicy::Block)
            }
            Self::NonPausingSource | Self::Signals => None,
        }
    }

    /// Returns `true` iff `policy` is allowed for this port kind (`design/03-06 §6.9`).
    #[must_use]
    pub const fn permits_overflow(self, policy: OverflowPolicy) -> bool {
        match self {
            Self::PausableInput => matches!(
                policy,
                OverflowPolicy::Block | OverflowPolicy::DropOldest | OverflowPolicy::DropNewest
            ),
            Self::Listen => matches!(policy, OverflowPolicy::Block | OverflowPolicy::DropNewest),
            Self::Output => true,
            Self::Call => matches!(policy, OverflowPolicy::Block | OverflowPolicy::Full),
            Self::NonPausingSource => {
                matches!(
                    policy,
                    OverflowPolicy::DropOldest | OverflowPolicy::DropNewest
                )
            }
            Self::Signals => false,
        }
    }

    /// Returns `true` iff `with coalesce(...)` is permitted for this port kind.
    #[must_use]
    pub const fn permits_coalesce(self) -> bool {
        matches!(
            self,
            Self::PausableInput | Self::Listen | Self::NonPausingSource
        )
    }
}

/// Structural direction and interaction mode of a capability port (`design/03-06 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PortDirection {
    /// Push input stream (`Stream(T)`).
    InStream,
    /// Push output stream (`out <- v`).
    OutStream,
    /// Demand-driven pull port (`main::files`, `now()`, `randomBytes(n)`).
    Pull,
    /// Declarative stored collection (`with store(...)`).
    Store,
}

impl PortDirection {
    /// Returns `true` iff this direction represents a push-driven input stream.
    #[must_use]
    pub const fn is_push_input(self) -> bool {
        matches!(self, Self::InStream)
    }

    /// Returns `true` iff this direction accepts `port <- v` push statements.
    #[must_use]
    pub const fn accepts_push(self) -> bool {
        matches!(self, Self::OutStream | Self::Store)
    }
}

/// Validation errors for [`StreamDescriptor`] and [`PortDescriptor`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PortDescriptorError {
    /// Declared `overflow` policy is disallowed for the port's [`PortKind`].
    #[error("overflow policy `{policy:?}` is not permitted for port kind `{kind:?}`")]
    DisallowedOverflowPolicy {
        /// Port kind being validated.
        kind: PortKind,
        /// Rejected overflow policy.
        policy: OverflowPolicy,
    },
    /// Non-pausing source omitted both an explicit overflow policy and `coalesce`.
    #[error("non-pausing source `{kind:?}` must declare an explicit overflow policy or `coalesce`")]
    MissingNonPausingPolicy {
        /// Non-pausing port kind missing a policy.
        kind: PortKind,
    },
    /// `@nonblocking` port uses `#block` overflow policy (explicitly or via default).
    #[error("`@nonblocking` port cannot use blocking overflow policy `#block`")]
    BlockingInNonblockingPort,
    /// Push-only `coalesce` modifier attached to a non-push port kind/direction.
    #[error("`coalesce` event class applies only to push input streams")]
    CoalesceOnNonPushPort,
    /// Zero `concurrency(0)` bound is invalid.
    #[error("`concurrency(k)` requires `k >= 1`")]
    ZeroConcurrency,
    /// Zero buffer `bound(0)` is invalid.
    #[error("`bound(n)` requires `n >= 1`")]
    ZeroBound,
}

/// Stream/buffer configuration for an `InStream`, `OutStream`, `Pull`, or `Store` port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct StreamDescriptor {
    /// Structural direction (`InStream`, `OutStream`, `Pull`, `Store`).
    pub direction: PortDirection,
    /// Buffer/overflow classification from the `design/03-06 §6.9` table.
    pub kind: PortKind,
    /// Optional explicit buffer bound (`None` = compiler-derived `bound(#window)`).
    pub bound: Option<u64>,
    /// Optional explicit overflow policy (`None` = `kind.default_overflow()`).
    pub overflow: Option<OverflowPolicy>,
    /// Whether the push port declares `with coalesce(...)`.
    pub has_coalesce: bool,
    /// Whether the port declares `@timeout(d)`.
    pub has_timeout: bool,
    /// Whether the port is marked `@nonblocking`.
    pub nonblocking: bool,
}

impl StreamDescriptor {
    /// Resolves the effective overflow policy (`self.overflow` or `self.kind.default_overflow()`).
    #[must_use]
    pub const fn effective_overflow(self) -> Option<OverflowPolicy> {
        match self.overflow {
            Some(p) => Some(p),
            None => self.kind.default_overflow(),
        }
    }

    /// Validates overflow, `coalesce`, `@nonblocking`, and bound invariants.
    pub const fn validate(self) -> Result<(), PortDescriptorError> {
        if matches!(self.bound, Some(0)) {
            return Err(PortDescriptorError::ZeroBound);
        }
        if self.has_coalesce && (!self.direction.is_push_input() || !self.kind.permits_coalesce()) {
            return Err(PortDescriptorError::CoalesceOnNonPushPort);
        }
        if let Some(policy) = self.overflow
            && !self.kind.permits_overflow(policy)
        {
            return Err(PortDescriptorError::DisallowedOverflowPolicy {
                kind: self.kind,
                policy,
            });
        }
        if matches!(self.kind, PortKind::NonPausingSource)
            && self.overflow.is_none()
            && !self.has_coalesce
        {
            return Err(PortDescriptorError::MissingNonPausingPolicy { kind: self.kind });
        }
        if self.nonblocking && matches!(self.effective_overflow(), Some(OverflowPolicy::Block)) {
            return Err(PortDescriptorError::BlockingInNonblockingPort);
        }
        Ok(())
    }
}

/// Complete runtime descriptor for a capability port (`design/03-06`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct PortDescriptor {
    /// Human-readable port identifier (e.g. `"stdout"`, `"files"`, `"orders"`).
    pub name: &'static str,
    /// Stream direction, buffer kind, overflow policy, timeout, and `@nonblocking` flag.
    pub stream: StreamDescriptor,
    /// Output durability and retry/hedge legality.
    pub commit_strength: CommitStrength,
    /// Normative commutation class for pure-region admission.
    pub commutes: CommutesClass,
    /// Unread failing acknowledgment behavior (`Bubble` vs `AbortWave`).
    pub failure_action: FailureAction,
    /// `true` iff this descriptor represents the structured `log` port.
    pub is_log: bool,
    /// Optional `with concurrency(k)` bound (`k >= 1`).
    pub concurrency: Option<u32>,
}

impl PortDescriptor {
    /// Validates all stream, overflow, nonblocking, and concurrency invariants.
    pub const fn validate(self) -> Result<(), PortDescriptorError> {
        if matches!(self.concurrency, Some(0)) {
            return Err(PortDescriptorError::ZeroConcurrency);
        }
        self.stream.validate()
    }

    /// Returns `true` iff `retry` or `hedge` is permitted on this port.
    #[must_use]
    pub const fn allows_retry_or_hedge(self) -> bool {
        self.commit_strength.allows_retry_or_hedge()
    }

    /// Returns `true` iff `ack` can legally be produced by pushing to this port
    /// (`design/03-01 §1.5 T-Port`).
    #[must_use]
    pub const fn admits_ack(self, ack: PortAck) -> bool {
        match ack {
            PortAck::Ok | PortAck::IoError(_) => true,
            PortAck::Timeout => self.stream.has_timeout,
            PortAck::Full => matches!(self.stream.effective_overflow(), Some(OverflowPolicy::Full)),
        }
    }

    /// Returns `true` iff operations on this port are permitted inside `region`.
    #[must_use]
    pub const fn allows_in_pure_region(self, region: PurityRegionTag, is_push: bool) -> bool {
        self.commutes
            .allows_in_pure_region(region, is_push, self.is_log)
    }
}

/// Validation errors for [`ResourceConsumeContract`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ResourceContractError {
    /// `mustConsume(by: [...])` requires at least one explicit consumer name.
    #[error("`mustConsume` contract for `{type_name}` must list at least one consumer")]
    EmptyConsumers {
        /// Name of the linear resource type.
        type_name: String,
    },
    /// Consumer list contains a duplicate function name.
    #[error("`mustConsume` contract for `{type_name}` lists duplicate consumer `{consumer}`")]
    DuplicateConsumer {
        /// Name of the linear resource type.
        type_name: String,
        /// Duplicated consumer name.
        consumer: String,
    },
    /// `mustConsume(..., else: "...")` requires a non-empty remediation message.
    #[error("`mustConsume` contract for `{type_name}` requires a non-empty `else:` message")]
    EmptyElseMessage {
        /// Name of the linear resource type.
        type_name: String,
    },
}

/// Runtime metadata describing a linear `with mustConsume(by:, else:)` resource
/// token contract plus optional Step-2 `with onAbort(fn)` abnormal teardown
/// (`design/04-04 §4`, `design/05-06 §4.1`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResourceConsumeContract {
    /// Resource type name (e.g. `"StoreTxn"`).
    pub type_name: String,
    /// Closed list of authorized consuming transition names (e.g. `["commit", "rollback"]`).
    pub consumers: Vec<String>,
    /// Author's remediation text surfaced by `E_UNCONSUMED_RESOURCE`.
    pub else_msg: String,
    /// Optional Step-2 abnormal stop-release handler (`with onAbort(fn)`).
    ///
    /// Strictly invoked during abnormal Step-2 stop-release unwinding; never
    /// satisfies normal control-flow consumption.
    pub on_abort: Option<String>,
}

impl ResourceConsumeContract {
    /// Constructs and validates a [`ResourceConsumeContract`].
    pub fn new(
        type_name: impl Into<String>,
        consumers: Vec<String>,
        else_msg: impl Into<String>,
        on_abort: Option<String>,
    ) -> Result<Self, ResourceContractError> {
        let type_name = type_name.into();
        let else_msg = else_msg.into();
        if consumers.is_empty() {
            return Err(ResourceContractError::EmptyConsumers { type_name });
        }
        let mut seen = BTreeSet::new();
        for c in &consumers {
            if !seen.insert(c.as_str()) {
                return Err(ResourceContractError::DuplicateConsumer {
                    type_name,
                    consumer: c.clone(),
                });
            }
        }
        if else_msg.trim().is_empty() {
            return Err(ResourceContractError::EmptyElseMessage { type_name });
        }
        Ok(Self {
            type_name,
            consumers,
            else_msg,
            on_abort,
        })
    }

    /// Returns `true` iff `name` is an authorized normal consumer in `by: [...]`.
    #[must_use]
    pub fn is_valid_consumer(&self, name: &str) -> bool {
        self.consumers.iter().any(|c| c == name)
    }

    /// Returns `false` unconditionally: neither normal scope exit nor an attached
    /// `with onAbort(fn)` handler satisfies `mustConsume(by:)` (`design/05-06 §4.1`).
    #[must_use]
    pub const fn satisfies_normal_drop(&self) -> bool {
        false
    }

    /// Returns the optional Step-2 abnormal stop-release handler name.
    #[must_use]
    pub fn abort_handler(&self) -> Option<&str> {
        self.on_abort.as_deref()
    }
}
