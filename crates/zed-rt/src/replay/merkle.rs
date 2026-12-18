//! Optional tamper-evident BLAKE3 Merkle hash-chaining for `ZEDRLOG3` replay
//! evidence bundles (`design/03-06 §6.6`, `R9-02c/verification-hardening`).

#![forbid(unsafe_code)]

use thiserror::Error;

use crate::port_mock::codec_v3::encode_v3_event;
use crate::port_mock::wire::{push_bytes, push_opt_bytes, push_tag_pair};
use crate::replay_codec::{ReplayEvent, ReplayLog};

/// Canonical magic header identifying `ZEDRLOG3` Merkle-chained replay bundles.
pub const REPLAY_MERKLE_MAGIC_V3: [u8; 8] = *b"ZEDRLOG3";

const DOMAIN_GENESIS: &[u8] = b"ZEDRLOG3:GENESIS:";
const DOMAIN_CHAIN: &[u8] = b"ZEDRLOG3:CHAIN:";
const DOMAIN_LEAF: &[u8] = b"ZEDRLOG3:LEAF:";
const DOMAIN_NODE: &[u8] = b"ZEDRLOG3:NODE:";

const TAG_STDIN_READ: u8 = 1;
const TAG_FILE_READ: u8 = 2;
const TAG_CLOCK_NOW: u8 = 3;
const TAG_STDOUT_WRITE: u8 = 4;
const TAG_STDERR_WRITE: u8 = 5;
const TAG_FILE_WRITE: u8 = 6;
const TAG_PORT_ERROR: u8 = 7;
const TAG_BUDGET_EXCEEDED: u8 = 8;
const TAG_WRITE_ERROR: u8 = 9;
const TAG_PERMISSION_ERROR: u8 = 10;

const ENTRY_WIRE_BYTES: usize = 8 + 32 + 32;
const HEADER_WIRE_BYTES: usize = 8 + 8 + 32 * 3;

/// One cryptographically chained replay record binding event `seq` to `prev_hash` and `step_hash`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ReplayMerkleEntry {
    /// Zero-based monotonically increasing event sequence number.
    pub seq: u64,
    /// 32-byte BLAKE3 digest of the preceding chain tip (or genesis digest at `seq == 0`).
    pub prev_hash: [u8; 32],
    /// 32-byte BLAKE3 digest binding `prev_hash`, `seq`, and the canonical event frame.
    pub step_hash: [u8; 32],
}

/// Tamper-evident `ZEDRLOG3` BLAKE3 Merkle hash-chain attached to a [`ReplayLog`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReplayMerkleChain {
    /// Protocol magic (`*b"ZEDRLOG3"`).
    pub magic: [u8; 8],
    /// Declared number of chained replay events.
    pub event_count: u64,
    /// Domain-separated genesis digest anchored to `initial_monotonic_ns`.
    pub genesis_hash: [u8; 32],
    /// Final sequential chain tip digest (`genesis_hash` when empty).
    pub chain_tip: [u8; 32],
    /// Balanced binary Merkle root over all domain-separated step-hash leaves.
    pub merkle_root: [u8; 32],
    /// Per-event chained hash entries in exact event order.
    pub entries: Vec<ReplayMerkleEntry>,
}

/// Fail-closed verification and wire-decoding errors for [`ReplayMerkleChain`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ReplayMerkleError {
    /// Header magic did not equal `ZEDRLOG3`.
    #[error("invalid ZEDRLOG3 Merkle chain magic: {found:?}")]
    InvalidMagic {
        /// Bytes observed in the magic header slot.
        found: [u8; 8],
    },
    /// Header `event_count` disagreed with `entries.len()`.
    #[error("Merkle chain event_count mismatch: header declares {declared}, found {actual}")]
    EventCountMismatch {
        /// Count recorded in the chain header.
        declared: u64,
        /// Actual number of entries stored.
        actual: usize,
    },
    /// Chain entry count disagreed with the replay log's event count.
    #[error("replay log length mismatch: chain has {chain_events} events, log has {log_events}")]
    LogLengthMismatch {
        /// Entry count inside the chain.
        chain_events: usize,
        /// Event count inside the replay log.
        log_events: usize,
    },
    /// Genesis digest disagreed with the log's monotonic anchor or verification key.
    #[error("ZEDRLOG3 Merkle chain genesis digest mismatch")]
    GenesisMismatch,
    /// Entry sequence index was out of order or did not equal its slot index.
    #[error("Merkle chain sequence mismatch at index {index}: expected {expected}, found {found}")]
    SequenceMismatch {
        /// Zero-based offending slot index.
        index: usize,
        /// Expected zero-based sequence number.
        expected: u64,
        /// Stored sequence number.
        found: u64,
    },
    /// Entry `prev_hash` did not match the preceding verified `step_hash`.
    #[error("Merkle chain link break at event index {index}")]
    ChainLinkBreak {
        /// Zero-based offending event index.
        index: usize,
    },
    /// Recomputed `step_hash` disagreed with the stored entry (1-bit tamper or reordering).
    #[error("Merkle chain step digest tampered at event index {index}")]
    StepHashMismatch {
        /// Zero-based offending event index.
        index: usize,
    },
    /// Final chain tip header disagreed with the last verified step hash.
    #[error("Merkle chain tip digest mismatch")]
    ChainTipMismatch,
    /// Recomputed Merkle root disagreed with the chain header's `merkle_root`.
    #[error("Merkle root digest mismatch")]
    MerkleRootMismatch,
    /// Binary wire encoding was truncated, oversized, or contained trailing bytes.
    #[error("corrupt Merkle chain wire encoding at byte {offset}: {detail}")]
    WireCorrupt {
        /// Byte offset where decoding failed.
        offset: usize,
        /// Static diagnostic detail.
        detail: &'static str,
    },
}

#[inline]
fn new_hasher(key: Option<&[u8; 32]>) -> blake3::Hasher {
    match key {
        Some(k) => blake3::Hasher::new_keyed(k),
        None => blake3::Hasher::new(),
    }
}

/// Computes the canonical domain-separated `ZEDRLOG3` genesis digest binding
/// `initial_monotonic_ns` and optional 32-byte MAC `key`.
#[must_use]
pub fn compute_replay_genesis(
    initial_monotonic_ns: Option<u64>,
    key: Option<&[u8; 32]>,
) -> [u8; 32] {
    let mut h = new_hasher(key);
    h.update(DOMAIN_GENESIS);
    if let Some(ns) = initial_monotonic_ns {
        h.update(&[1]);
        h.update(&ns.to_le_bytes());
    } else {
        h.update(&[0]);
    }
    *h.finalize().as_bytes()
}

#[inline]
fn hash_merkle_leaf(leaf: &[u8; 32], key: Option<&[u8; 32]>) -> [u8; 32] {
    let mut h = new_hasher(key);
    h.update(DOMAIN_LEAF);
    h.update(leaf);
    *h.finalize().as_bytes()
}

fn fold_merkle_layer_in_place(cur: &mut Vec<[u8; 32]>, key: Option<&[u8; 32]>) -> [u8; 32] {
    if cur.is_empty() {
        return compute_replay_genesis(None, key);
    }
    while cur.len() > 1 {
        let len = cur.len();
        let mut out = 0;
        for idx in (0..len).step_by(2) {
            let mut h = new_hasher(key);
            h.update(DOMAIN_NODE);
            h.update(&cur[idx]);
            h.update(&cur[(idx + 1).min(len - 1)]);
            cur[out] = *h.finalize().as_bytes();
            out += 1;
        }
        cur.truncate(out);
    }
    cur[0]
}

/// Computes the domain-separated balanced binary BLAKE3 Merkle root over `leaves`
/// in strictly iterative `O(N)` time and `O(N)` in-place scratch space.
#[must_use]
pub fn compute_replay_merkle_root(leaves: &[[u8; 32]], key: Option<&[u8; 32]>) -> [u8; 32] {
    if leaves.is_empty() {
        return compute_replay_genesis(None, key);
    }
    let mut cur = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        cur.push(hash_merkle_leaf(leaf, key));
    }
    fold_merkle_layer_in_place(&mut cur, key)
}

fn encode_event_canonical(out: &mut Vec<u8>, ev: &ReplayEvent) {
    match ev {
        ReplayEvent::StdinRead { line } => {
            out.push(TAG_STDIN_READ);
            push_opt_bytes(out, line.as_deref().map(str::as_bytes));
        }
        ReplayEvent::FileRead { path, content } => {
            out.push(TAG_FILE_READ);
            push_bytes(out, path.as_bytes());
            push_opt_bytes(out, content.as_deref());
        }
        ReplayEvent::ClockNow(r) => {
            out.push(TAG_CLOCK_NOW);
            out.extend_from_slice(&r.wall_ns.to_le_bytes());
            out.extend_from_slice(&r.monotonic_ns.to_le_bytes());
        }
        ReplayEvent::StdoutWrite { bytes } => {
            out.push(TAG_STDOUT_WRITE);
            push_bytes(out, bytes);
        }
        ReplayEvent::StderrWrite { bytes } => {
            out.push(TAG_STDERR_WRITE);
            push_bytes(out, bytes);
        }
        ReplayEvent::FileWrite { path, bytes } => {
            push_tag_pair(out, TAG_FILE_WRITE, path.as_bytes(), bytes);
        }
        ReplayEvent::PortError {
            op,
            target,
            kind,
            detail,
        } => {
            push_tag_pair(out, TAG_PORT_ERROR, op.as_bytes(), target.as_bytes());
            out.push(*kind);
            push_bytes(out, detail.as_bytes());
        }
        ReplayEvent::BudgetExceeded {
            op,
            target,
            bytes,
            limit,
        } => {
            push_tag_pair(out, TAG_BUDGET_EXCEEDED, op.as_bytes(), target.as_bytes());
            out.extend_from_slice(&bytes.to_le_bytes());
            out.extend_from_slice(&limit.to_le_bytes());
        }
        ReplayEvent::WriteError {
            op,
            target,
            bytes,
            kind,
            capability,
            detail,
        } => encode_write_err(out, op, target, bytes, *kind, capability, detail),
        ReplayEvent::PermissionError {
            op,
            capability,
            target,
        } => {
            push_tag_pair(
                out,
                TAG_PERMISSION_ERROR,
                op.as_bytes(),
                capability.as_bytes(),
            );
            push_bytes(out, target.as_bytes());
        }
        ev @ (ReplayEvent::WaveBoundary { .. }
        | ReplayEvent::FsDir(_)
        | ReplayEvent::Net(_)
        | ReplayEvent::Proc(_)
        | ReplayEvent::Store(_)
        | ReplayEvent::Log(_)
        | ReplayEvent::Random(_)
        | ReplayEvent::Policy(_)) => encode_v3_event(out, ev),
    }
}

fn encode_write_err(
    out: &mut Vec<u8>,
    op: &str,
    target: &str,
    bytes: &[u8],
    kind: u8,
    capability: &str,
    detail: &str,
) {
    push_tag_pair(out, TAG_WRITE_ERROR, op.as_bytes(), target.as_bytes());
    push_bytes(out, bytes);
    out.push(kind);
    push_bytes(out, capability.as_bytes());
    push_bytes(out, detail.as_bytes());
}

fn compute_step_digest(
    prev_hash: &[u8; 32],
    seq: u64,
    event: &ReplayEvent,
    key: Option<&[u8; 32]>,
    scratch: &mut Vec<u8>,
) -> [u8; 32] {
    scratch.clear();
    encode_event_canonical(scratch, event);
    let mut h = new_hasher(key);
    h.update(DOMAIN_CHAIN);
    h.update(prev_hash);
    h.update(&seq.to_le_bytes());
    h.update(&(scratch.len() as u64).to_le_bytes());
    h.update(scratch);
    *h.finalize().as_bytes()
}

/// Verifies every header field, chain link, canonical event payload digest, chain
/// tip, and balanced binary Merkle root of `chain` against `log` in `O(N)` time.
pub fn verify_replay_merkle_chain(
    log: &ReplayLog,
    chain: &ReplayMerkleChain,
    key: Option<&[u8; 32]>,
) -> Result<(), ReplayMerkleError> {
    if chain.magic != REPLAY_MERKLE_MAGIC_V3 {
        return Err(ReplayMerkleError::InvalidMagic { found: chain.magic });
    }
    if usize::try_from(chain.event_count).ok() != Some(chain.entries.len()) {
        return Err(ReplayMerkleError::EventCountMismatch {
            declared: chain.event_count,
            actual: chain.entries.len(),
        });
    }
    let events = log.events();
    if chain.entries.len() != events.len() {
        return Err(ReplayMerkleError::LogLengthMismatch {
            chain_events: chain.entries.len(),
            log_events: events.len(),
        });
    }
    let expected_genesis = compute_replay_genesis(log.initial_monotonic_ns(), key);
    if chain.genesis_hash != expected_genesis {
        return Err(ReplayMerkleError::GenesisMismatch);
    }
    let mut expected_prev = expected_genesis;
    let mut leaves = Vec::with_capacity(events.len());
    let mut scratch = Vec::with_capacity(128);
    for (idx, (ev, entry)) in events.iter().zip(&chain.entries).enumerate() {
        let seq = idx as u64;
        if entry.seq != seq {
            return Err(ReplayMerkleError::SequenceMismatch {
                index: idx,
                expected: seq,
                found: entry.seq,
            });
        }
        if entry.prev_hash != expected_prev {
            return Err(ReplayMerkleError::ChainLinkBreak { index: idx });
        }
        let step = compute_step_digest(&expected_prev, seq, ev, key, &mut scratch);
        if step != entry.step_hash {
            return Err(ReplayMerkleError::StepHashMismatch { index: idx });
        }
        expected_prev = step;
        leaves.push(hash_merkle_leaf(&step, key));
    }
    if expected_prev != chain.chain_tip {
        return Err(ReplayMerkleError::ChainTipMismatch);
    }
    if fold_merkle_layer_in_place(&mut leaves, key) != chain.merkle_root {
        return Err(ReplayMerkleError::MerkleRootMismatch);
    }
    Ok(())
}

/// Encodes a 32-byte BLAKE3 digest as lowercase 64-character hex.
#[must_use]
pub fn digest_hex(digest: &[u8; 32]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut buf = [0u8; 64];
    for (i, &b) in digest.iter().enumerate() {
        buf[i * 2] = HEX[(b >> 4) as usize];
        buf[i * 2 + 1] = HEX[(b & 0x0f) as usize];
    }
    String::from_utf8(buf.to_vec()).unwrap_or_default()
}

impl ReplayMerkleChain {
    /// Builds a tamper-evident `ZEDRLOG3` BLAKE3 Merkle hash-chain over `log` in `O(N)`.
    #[must_use]
    pub fn build(log: &ReplayLog, key: Option<&[u8; 32]>) -> Self {
        let events = log.events();
        let genesis_hash = compute_replay_genesis(log.initial_monotonic_ns(), key);
        let mut prev_hash = genesis_hash;
        let mut entries = Vec::with_capacity(events.len());
        let mut leaves = Vec::with_capacity(events.len());
        let mut scratch = Vec::with_capacity(128);
        for (idx, ev) in events.iter().enumerate() {
            let seq = idx as u64;
            let step_hash = compute_step_digest(&prev_hash, seq, ev, key, &mut scratch);
            entries.push(ReplayMerkleEntry {
                seq,
                prev_hash,
                step_hash,
            });
            leaves.push(hash_merkle_leaf(&step_hash, key));
            prev_hash = step_hash;
        }
        let merkle_root = fold_merkle_layer_in_place(&mut leaves, key);
        Self {
            magic: REPLAY_MERKLE_MAGIC_V3,
            event_count: events.len() as u64,
            genesis_hash,
            chain_tip: prev_hash,
            merkle_root,
            entries,
        }
    }

    /// Verifies `self` against `log` and optional `key`.
    pub fn verify(&self, log: &ReplayLog, key: Option<&[u8; 32]>) -> Result<(), ReplayMerkleError> {
        verify_replay_merkle_chain(log, self, key)
    }

    /// Returns the lowercase 64-hex-character Merkle root digest.
    #[must_use]
    pub fn merkle_root_hex(&self) -> String {
        digest_hex(&self.merkle_root)
    }

    /// Returns the lowercase 64-hex-character chain tip digest.
    #[must_use]
    pub fn chain_tip_hex(&self) -> String {
        digest_hex(&self.chain_tip)
    }

    /// Serializes this Merkle chain into a deterministic lossless binary bundle.
    #[must_use]
    pub fn encode(&self) -> Vec<u8> {
        let cap = HEADER_WIRE_BYTES + self.entries.len().saturating_mul(ENTRY_WIRE_BYTES);
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(&self.magic);
        out.extend_from_slice(&self.event_count.to_le_bytes());
        out.extend_from_slice(&self.genesis_hash);
        out.extend_from_slice(&self.chain_tip);
        out.extend_from_slice(&self.merkle_root);
        for e in &self.entries {
            out.extend_from_slice(&e.seq.to_le_bytes());
            out.extend_from_slice(&e.prev_hash);
            out.extend_from_slice(&e.step_hash);
        }
        out
    }

    /// Decodes a binary Merkle chain with strict bounds and anti-OOM validation.
    pub fn decode(bytes: &[u8]) -> Result<Self, ReplayMerkleError> {
        if bytes.len() < HEADER_WIRE_BYTES {
            return Err(ReplayMerkleError::WireCorrupt {
                offset: bytes.len(),
                detail: "truncated header",
            });
        }
        let magic: [u8; 8] = read_arr(bytes, 0)?;
        if magic != REPLAY_MERKLE_MAGIC_V3 {
            return Err(ReplayMerkleError::InvalidMagic { found: magic });
        }
        let event_count = u64::from_le_bytes(read_arr::<8>(bytes, 8)?);
        let rem = bytes.len() - HEADER_WIRE_BYTES;
        let count = match usize::try_from(event_count) {
            Ok(c) if c.checked_mul(ENTRY_WIRE_BYTES) == Some(rem) => c,
            _ => {
                return Err(ReplayMerkleError::WireCorrupt {
                    offset: HEADER_WIRE_BYTES,
                    detail: "entry count mismatches wire length",
                });
            }
        };
        let mut entries = Vec::with_capacity(count);
        for i in 0..count {
            let p = HEADER_WIRE_BYTES + i * ENTRY_WIRE_BYTES;
            entries.push(ReplayMerkleEntry {
                seq: u64::from_le_bytes(read_arr::<8>(bytes, p)?),
                prev_hash: read_arr(bytes, p + 8)?,
                step_hash: read_arr(bytes, p + 40)?,
            });
        }
        Ok(Self {
            magic,
            event_count,
            genesis_hash: read_arr(bytes, 16)?,
            chain_tip: read_arr(bytes, 48)?,
            merkle_root: read_arr(bytes, 80)?,
            entries,
        })
    }
}

fn read_arr<const N: usize>(bytes: &[u8], offset: usize) -> Result<[u8; N], ReplayMerkleError> {
    let mut out = [0u8; N];
    let slice = offset
        .checked_add(N)
        .and_then(|end| bytes.get(offset..end))
        .ok_or(ReplayMerkleError::WireCorrupt {
            offset,
            detail: "buffer truncated",
        })?;
    out.copy_from_slice(slice);
    Ok(out)
}
