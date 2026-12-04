//! Deterministic in-flight read coalescing and consistent multi-endpoint peer
//! routing (`peers(list, assign:)` in `design/05-05 §6.2`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::port_policy::{PolicyError, splitmix64};

/// Role returned by [`InFlightCoalescer::join`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CoalesceJoin {
    /// First caller for this key; must issue the upstream read port call.
    Leader {
        /// Unique waiter identifier assigned to this caller.
        waiter_id: u64,
    },
    /// Subsequent concurrent caller collapsed onto the active upstream request.
    Follower {
        /// Unique waiter identifier to receive the fanned-out answer.
        waiter_id: u64,
    },
}

/// Deterministic in-flight request coalescer collapsing identical concurrent reads.
#[derive(Clone, Debug, Default)]
pub struct InFlightCoalescer<K: Ord> {
    active: BTreeMap<K, Vec<u64>>,
    next_waiter_id: u64,
}

impl<K: Ord> InFlightCoalescer<K> {
    /// Creates an empty in-flight coalescer.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            active: BTreeMap::new(),
            next_waiter_id: 1,
        }
    }

    /// Number of distinct upstream requests currently in flight.
    #[must_use]
    pub fn active_requests(&self) -> usize {
        self.active.len()
    }

    /// Joins an in-flight read for `key`, becoming `Leader` if none is active
    /// or `Follower` if an identical request is already running.
    pub fn join(&mut self, key: K) -> CoalesceJoin {
        let waiter_id = self.next_waiter_id;
        self.next_waiter_id = self.next_waiter_id.saturating_add(1);
        if let Some(waiters) = self.active.get_mut(&key) {
            waiters.push(waiter_id);
            CoalesceJoin::Follower { waiter_id }
        } else {
            self.active.insert(key, vec![waiter_id]);
            CoalesceJoin::Leader { waiter_id }
        }
    }

    /// Completes the upstream request for `key`, returning all waiters in arrival order.
    pub fn complete(&mut self, key: &K) -> Option<Vec<u64>> {
        self.active.remove(key)
    }

    /// Cancels a single waiter (e.g. on `@timeout`); removes the key if empty.
    pub fn cancel_waiter(&mut self, key: &K, waiter_id: u64) -> bool {
        let Some(waiters) = self.active.get_mut(key) else {
            return false;
        };
        let Some(pos) = waiters.iter().position(|&id| id == waiter_id) else {
            return false;
        };
        waiters.remove(pos);
        if waiters.is_empty() {
            self.active.remove(key);
        }
        true
    }
}

/// Assignment strategy for [`PeerRouter`] (`peers(list, assign:)` in `design/05-05 §6.2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeerAssignMode {
    /// Exact-integer Jump Consistent Hash over keys (zero heap allocation).
    ConsistentHash,
    /// Direct modulo routing over an explicit user-supplied `assign:` key.
    KeyedMod,
}

/// Deterministic multi-endpoint router (`peers(list, assign:)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PeerRouter {
    peers: Vec<String>,
    mode: PeerAssignMode,
}

impl PeerRouter {
    /// Creates a peer router over a non-empty list of unique endpoint names.
    pub fn new(peers: Vec<String>, mode: PeerAssignMode) -> Result<Self, PolicyError> {
        if peers.is_empty() {
            return Err(PolicyError::NoPeers);
        }
        let mut seen = BTreeSet::new();
        for peer in &peers {
            if peer.is_empty() {
                return Err(PolicyError::InvalidConfig {
                    detail: "peer endpoint name cannot be empty",
                });
            }
            if !seen.insert(peer.as_str()) {
                return Err(PolicyError::InvalidConfig {
                    detail: "duplicate peer endpoint in peer list",
                });
            }
        }
        Ok(Self { peers, mode })
    }

    /// Configured routing mode.
    #[must_use]
    pub const fn mode(&self) -> PeerAssignMode {
        self.mode
    }

    /// Ordered slice of configured peer endpoint names.
    #[must_use]
    pub fn peers(&self) -> &[String] {
        &self.peers
    }

    /// Selects a deterministic peer for raw byte key `key` with zero allocation.
    #[must_use]
    pub fn select_by_bytes(&self, key: &[u8]) -> &str {
        self.select_by_key(fnv1a_64(key))
    }

    /// Selects a deterministic peer for an explicit numeric `assign_key` with zero allocation.
    #[must_use]
    pub fn select_by_key(&self, assign_key: u64) -> &str {
        let idx = match self.mode {
            PeerAssignMode::ConsistentHash => jump_consistent_hash(assign_key, self.peers.len()),
            PeerAssignMode::KeyedMod => (assign_key % (self.peers.len() as u64)) as usize,
        };
        &self.peers[idx]
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x0100_0000_01b3);
    }
    splitmix64(hash)
}

/// Exact-integer Lamping–Veach jump consistent hash (`O(ln(num_buckets))`, zero alloc).
fn jump_consistent_hash(mut key: u64, num_buckets: usize) -> usize {
    let buckets = num_buckets as u128;
    let mut b: u128 = 0;
    let mut j: u128 = 0;
    while j < buckets {
        b = j;
        key = key.wrapping_mul(2_862_933_555_777_941_757).wrapping_add(1);
        let denom = u128::from(key >> 33) + 1;
        j = ((b + 1) << 31) / denom;
    }
    b as usize
}
