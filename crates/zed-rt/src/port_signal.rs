//! Deterministic scoped/mockable POSIX `Signal` port double (`docs/TODO.md §10.2`).
//!
//! Enables `test with` harnesses and [`crate::MockPortHost`] to deterministically queue and
//! deliver POSIX-style signal events (`#sigInt`, `#sigTerm`, `#sigHup`, `#sigUsr1`, `#sigPipe`)
//! with automatic [`crate::cancel_group::CancelToken`] propagation for graceful shutdown testing
//! and zero ambient OS signal-handler state.

#![forbid(unsafe_code)]

use std::collections::{BTreeSet, VecDeque};

use crate::cancel_group::CancelToken;

/// Canonical POSIX-style signal atoms supported by the deterministic `Signal` port.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SignalKind {
    /// Interactive interrupt (`SIGINT`, `#sigInt`, POSIX 2).
    SigInt,
    /// Graceful termination request (`SIGTERM`, `#sigTerm`, POSIX 15).
    SigTerm,
    /// Hangup / config reload (`SIGHUP`, `#sigHup`, POSIX 1).
    SigHup,
    /// User-defined signal 1 (`SIGUSR1`, `#sigUsr1`, POSIX 10).
    SigUsr1,
    /// Broken pipe notification (`SIGPIPE`, `#sigPipe`, POSIX 13).
    SigPipe,
}

impl SignalKind {
    /// All supported signal variants in canonical order.
    pub const ALL: [Self; 5] = [
        Self::SigInt,
        Self::SigTerm,
        Self::SigHup,
        Self::SigUsr1,
        Self::SigPipe,
    ];

    /// Canonical Zed atom name without leading `#`.
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::SigInt => "sigInt",
            Self::SigTerm => "sigTerm",
            Self::SigHup => "sigHup",
            Self::SigUsr1 => "sigUsr1",
            Self::SigPipe => "sigPipe",
        }
    }

    /// Standard POSIX signal number.
    #[must_use]
    pub const fn posix_number(self) -> i32 {
        match self {
            Self::SigHup => 1,
            Self::SigInt => 2,
            Self::SigUsr1 => 10,
            Self::SigPipe => 13,
            Self::SigTerm => 15,
        }
    }

    /// Parses a Zed atom name (`"sigInt"` or `"#sigInt"`) into a [`SignalKind`].
    #[must_use]
    pub fn from_atom_name(raw: &str) -> Option<Self> {
        let trimmed = raw.strip_prefix('#').unwrap_or(raw);
        match trimmed {
            "sigInt" => Some(Self::SigInt),
            "sigTerm" => Some(Self::SigTerm),
            "sigHup" => Some(Self::SigHup),
            "sigUsr1" => Some(Self::SigUsr1),
            "sigPipe" => Some(Self::SigPipe),
            _ => None,
        }
    }

    /// Returns `true` for graceful shutdown signals (`#sigInt` or `#sigTerm`).
    #[must_use]
    pub const fn is_shutdown_signal(self) -> bool {
        matches!(self, Self::SigInt | Self::SigTerm)
    }
}

/// One deterministically timestamped signal delivery event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignalEvent {
    /// Delivered signal kind.
    pub kind: SignalKind,
    /// Strictly increasing 0-based delivery sequence number.
    pub seq: u64,
    /// Virtual monotonic timestamp (nanoseconds) when queued.
    pub monotonic_ns: u64,
}

/// Deterministic in-memory `Signal` port double for `test with` and [`crate::MockPortHost`].
///
/// Contains zero global or OS signal-handler state. Supports explicit per-signal subscription
/// filtering and optional [`CancelToken`] hooks that fire deterministically on delivery.
#[derive(Clone, Debug)]
pub struct MockSignalPort {
    subscribed: BTreeSet<SignalKind>,
    queue: VecDeque<SignalEvent>,
    delivered: Vec<SignalEvent>,
    cancel_hooks: Vec<(SignalKind, CancelToken)>,
    next_seq: u64,
}

impl Default for MockSignalPort {
    fn default() -> Self {
        Self::new()
    }
}

impl MockSignalPort {
    /// Creates a deterministic signal double subscribed to all five standard POSIX signals.
    #[must_use]
    pub fn new() -> Self {
        Self {
            subscribed: SignalKind::ALL.into_iter().collect(),
            queue: VecDeque::new(),
            delivered: Vec::new(),
            cancel_hooks: Vec::new(),
            next_seq: 0,
        }
    }

    /// Replaces active subscriptions with exactly `kinds`.
    pub fn subscribe_only(&mut self, kinds: &[SignalKind]) {
        self.subscribed.clear();
        for &k in kinds {
            self.subscribed.insert(k);
        }
    }

    /// Subscribes to `kind` so queued events of that kind are delivered by [`Self::poll_signal`].
    pub fn subscribe(&mut self, kind: SignalKind) {
        self.subscribed.insert(kind);
    }

    /// Unsubscribes from `kind`; queued events of that kind are ignored and skipped on poll.
    pub fn unsubscribe(&mut self, kind: SignalKind) {
        self.subscribed.remove(&kind);
    }

    /// Returns `true` iff `kind` is currently subscribed.
    #[must_use]
    pub fn is_subscribed(&self, kind: SignalKind) -> bool {
        self.subscribed.contains(&kind)
    }

    /// Active subscribed signal set.
    #[must_use]
    pub const fn subscriptions(&self) -> &BTreeSet<SignalKind> {
        &self.subscribed
    }

    /// Registers a [`CancelToken`] to cancel automatically whenever `kind` is delivered.
    pub fn attach_cancel_on(&mut self, kind: SignalKind, token: CancelToken) {
        self.cancel_hooks.push((kind, token));
    }

    /// Registers `token` for both graceful shutdown signals (`#sigInt` and `#sigTerm`).
    pub fn attach_shutdown_cancel(&mut self, token: CancelToken) {
        self.cancel_hooks.push((SignalKind::SigInt, token.clone()));
        self.cancel_hooks.push((SignalKind::SigTerm, token));
    }

    /// Enqueues one deterministic signal event at `monotonic_ns`.
    pub fn queue_signal(&mut self, kind: SignalKind, monotonic_ns: u64) -> SignalEvent {
        let ev = SignalEvent {
            kind,
            seq: self.next_seq,
            monotonic_ns,
        };
        self.next_seq = self.next_seq.saturating_add(1);
        self.queue.push_back(ev);
        ev
    }

    /// Polls the next queued subscribed signal, firing any matching [`CancelToken`] hooks.
    ///
    /// Unsubscribed queued signals are dropped without triggering hooks or delivery records.
    pub fn poll_signal(&mut self) -> Option<SignalEvent> {
        while let Some(ev) = self.queue.pop_front() {
            if !self.subscribed.contains(&ev.kind) {
                continue;
            }
            for (hook_kind, token) in &self.cancel_hooks {
                if *hook_kind == ev.kind {
                    token.cancel();
                }
            }
            self.delivered.push(ev);
            return Some(ev);
        }
        None
    }

    /// Number of queued signals not yet polled.
    #[must_use]
    pub fn pending_count(&self) -> usize {
        self.queue.len()
    }

    /// Ordered log of all signals delivered via [`Self::poll_signal`].
    #[must_use]
    pub fn delivered_log(&self) -> &[SignalEvent] {
        &self.delivered
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::cancel_group::CancelGroup;
    use crate::port_mock::MockPortHost;
    use crate::ports::PortCaps;
    use crate::resource::{ResourceRegistry, ResourceSpec};

    struct DummyConnSpec;
    impl ResourceSpec<u64, u64, ()> for DummyConnSpec {
        const TYPE_NAME: &'static str = "sig_test_conn";
        fn init(cfg: u64) -> Result<u64, ()> {
            Ok(cfg)
        }
        fn close(_resource: u64) {}
    }
    use crate::stack::RtContext;

    #[test]
    fn signal_kind_roundtrip_and_shutdown_classification() {
        for kind in SignalKind::ALL {
            assert_eq!(SignalKind::from_atom_name(kind.atom_name()), Some(kind));
            assert_eq!(
                SignalKind::from_atom_name(&format!("#{}", kind.atom_name())),
                Some(kind)
            );
            assert!(kind.posix_number() > 0);
        }
        assert!(SignalKind::SigInt.is_shutdown_signal());
        assert!(SignalKind::SigTerm.is_shutdown_signal());
        assert!(!SignalKind::SigHup.is_shutdown_signal());
        assert!(!SignalKind::SigUsr1.is_shutdown_signal());
        assert!(!SignalKind::SigPipe.is_shutdown_signal());
        assert_eq!(SignalKind::from_atom_name("#sigUnknown"), None);
    }

    #[test]
    fn mock_signal_port_filters_subscriptions_and_triggers_cancel_group() {
        let mut port = MockSignalPort::new();
        port.unsubscribe(SignalKind::SigPipe);

        let group = CancelGroup::new(2);
        port.attach_shutdown_cancel(group.root_token().clone());

        port.queue_signal(SignalKind::SigPipe, 10);
        port.queue_signal(SignalKind::SigHup, 20);
        port.queue_signal(SignalKind::SigTerm, 30);

        // SigPipe is unsubscribed -> skipped; SigHup delivered without cancelling shutdown group.
        let ev1 = port.poll_signal();
        assert_eq!(ev1.map(|e| (e.kind, e.seq)), Some((SignalKind::SigHup, 1)));
        assert!(!group.is_cancelled());
        assert!(!group.is_lane_cancelled(0));
        assert!(!group.is_lane_cancelled(1));

        // SigTerm delivered -> cancels root and propagates to all child lanes in CancelGroup.
        let ev2 = port.poll_signal();
        assert_eq!(ev2.map(|e| (e.kind, e.seq)), Some((SignalKind::SigTerm, 2)));
        assert!(group.is_cancelled());
        assert!(group.is_lane_cancelled(0));
        assert!(group.is_lane_cancelled(1));
        assert_eq!(port.poll_signal(), None);
        assert_eq!(port.delivered_log().len(), 2);
    }

    #[test]
    fn graceful_shutdown_with_mock_signal_leaves_zero_live_objects_and_resources() {
        let caps = PortCaps::deny_all().with_signal(true);
        let group = CancelGroup::new(2);
        let mut host = MockPortHost::new(caps).with_signal(SignalKind::SigInt);
        host.signal_mut()
            .attach_shutdown_cancel(group.root_token().clone());
        let mut ctx = RtContext::new(64).with_ports(Box::new(host));

        let scope = ResourceRegistry::new();
        {
            let conn = scope.acquire::<u64, u64, (), DummyConnSpec>(42);
            assert!(conn.is_ok());
            assert_eq!(scope.open_resources(), 1);
            let r = ctx.heap.alloc_rope_str_owned("in-flight-request").ok();
            assert!(r.is_some());
            let polled = ctx.ports_mut().and_then(|p| p.signal_poll().ok()).flatten();
            assert_eq!(polled.map(|e| e.kind), Some(SignalKind::SigInt));
            assert!(group.is_cancelled());
            assert!(group.is_lane_cancelled(0));
            if let Some(owned) = r {
                assert!(ctx.heap.release(owned).is_ok());
            }
        }
        assert_eq!(ctx.heap.live_objects(), 0);
        assert_eq!(scope.open_resources(), 0);
        assert!(ctx.ports().is_some_and(|p| p.caps().check_signal().is_ok()));
    }

    #[test]
    fn mock_signal_port_subscription_helpers_and_attach_cancel_on() {
        let mut port = MockSignalPort::default();
        assert_eq!(port.pending_count(), 0);
        assert!(port.is_subscribed(SignalKind::SigInt));
        assert_eq!(port.subscriptions().len(), 5);

        port.subscribe_only(&[SignalKind::SigUsr1]);
        assert!(!port.is_subscribed(SignalKind::SigInt));
        assert!(port.is_subscribed(SignalKind::SigUsr1));
        port.subscribe(SignalKind::SigHup);
        assert!(port.is_subscribed(SignalKind::SigHup));

        let tok = CancelToken::new();
        port.attach_cancel_on(SignalKind::SigUsr1, tok.clone());
        port.queue_signal(SignalKind::SigUsr1, 99);
        assert_eq!(port.pending_count(), 1);
        let ev = port.poll_signal();
        assert_eq!(
            ev.map(|e| (e.kind, e.monotonic_ns)),
            Some((SignalKind::SigUsr1, 99))
        );
        assert!(tok.is_cancelled());
        assert_eq!(port.pending_count(), 0);
    }
}
