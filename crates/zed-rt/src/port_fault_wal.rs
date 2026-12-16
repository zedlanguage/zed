//! Durable-vs-pending torn-write WAL VFS double (`WalVfs`), deterministic SplitMix64
//! PRNG (`FaultPrng`), event fault bitmasks (`FaultMask`), and CRC32 WAL recovery (`TODO.md §10.2`).

#![forbid(unsafe_code)]

use std::collections::{BTreeMap, BTreeSet};

use crate::port_types::CommitStrength;
use crate::vfs::crc32_ieee;

/// SplitMix64 additive Weyl constant.
pub const SPLITMIX_GAMMA: u64 = 0x9E37_79B9_7F4A_7C15;
const SPLITMIX_MUL_A: u64 = 0xBF58_476D_1CE4_E5B9;
const SPLITMIX_MUL_B: u64 = 0x94D0_49BB_1331_11EB;
const SPLITMIX_SHIFT_A: u32 = 30;
const SPLITMIX_SHIFT_B: u32 = 27;
const SPLITMIX_SHIFT_C: u32 = 31;

/// Parts-per-million denominator (`1_000_000`) for deterministic fault probabilities.
pub const FAULT_PPM_SCALE: u32 = 1_000_000;
/// WAL frame magic prefix (`ZWAL`).
pub const WAL_FRAME_MAGIC: [u8; 4] = *b"ZWAL";
/// WAL record header size: magic(4)+flags(1)+strength(1)+seq(8)+tx(8)+klen(4)+plen(4).
pub const WAL_HEADER_BYTES: usize = 30;
/// WAL record CRC32 trailer size in bytes.
pub const WAL_CRC_BYTES: usize = 4;
/// Flag bit marking a WAL record as the commit barrier of its transaction (`tx_id`).
pub const WAL_FLAG_COMMIT: u8 = 0x01;
const WAL_STRENGTH_TX: u8 = 1;
const WAL_STRENGTH_IDEM: u8 = 2;
const WAL_STRENGTH_RAW: u8 = 3;

/// Fault bitmask constants for all nine canonical deterministic fault kinds.
pub const FAULT_BIT_IO_TIMEOUT: u32 = 1 << 0;
/// Fault bitmask constant for `#eintr`.
pub const FAULT_BIT_EINTR: u32 = 1 << 1;
/// Fault bitmask constant for `#tornWrite`.
pub const FAULT_BIT_TORN_WRITE: u32 = 1 << 2;
/// Fault bitmask constant for `#fsyncDrop`.
pub const FAULT_BIT_FSYNC_DROP: u32 = 1 << 3;
/// Fault bitmask constant for `#reorderPending`.
pub const FAULT_BIT_REORDER_PENDING: u32 = 1 << 4;
/// Fault bitmask constant for `#permissionDenied`.
pub const FAULT_BIT_PERMISSION_DENIED: u32 = 1 << 5;
/// Fault bitmask constant for `#diskFull`.
pub const FAULT_BIT_DISK_FULL: u32 = 1 << 6;
/// Fault bitmask constant for `#clockSkew`.
pub const FAULT_BIT_CLOCK_SKEW: u32 = 1 << 7;
/// Fault bitmask constant for `#crashStop`.
pub const FAULT_BIT_CRASH_STOP: u32 = 1 << 8;

/// All nine canonical deterministic fault kinds in bit-index order.
pub const ALL_FAULT_KINDS: [FaultKind; 9] = [
    FaultKind::IoTimeout,
    FaultKind::Eintr,
    FaultKind::TornWrite,
    FaultKind::FsyncDrop,
    FaultKind::ReorderPending,
    FaultKind::PermissionDenied,
    FaultKind::DiskFull,
    FaultKind::ClockSkew,
    FaultKind::CrashStop,
];

/// Canonical injectable fault event kinds matching Zed surface `#atom` names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FaultKind {
    /// I/O operation timed out (`#ioTimeout`).
    IoTimeout,
    /// Interrupted system call (`#eintr`).
    Eintr,
    /// Partial prefix write persisted before crash (`#tornWrite`).
    TornWrite,
    /// Unflushed write silently dropped on crash (`#fsyncDrop`).
    FsyncDrop,
    /// Pending writes flushed out of program order (`#reorderPending`).
    ReorderPending,
    /// Capability or OS permission denial (`#permissionDenied`).
    PermissionDenied,
    /// Storage quota or disk space exhausted (`#diskFull`).
    DiskFull,
    /// Wall-clock skew step injected (`#clockSkew`).
    ClockSkew,
    /// Abrupt process crash-stop (`#crashStop`).
    CrashStop,
}
impl FaultKind {
    /// Returns the single-bit mask identifying this fault kind.
    #[must_use]
    pub const fn bit(self) -> u32 {
        1u32 << (self as u32)
    }
    /// Returns the canonical Zed surface atom name (without leading `#`).
    #[must_use]
    pub const fn atom_name(self) -> &'static str {
        match self {
            Self::IoTimeout => "ioTimeout",
            Self::Eintr => "eintr",
            Self::TornWrite => "tornWrite",
            Self::FsyncDrop => "fsyncDrop",
            Self::ReorderPending => "reorderPending",
            Self::PermissionDenied => "permissionDenied",
            Self::DiskFull => "diskFull",
            Self::ClockSkew => "clockSkew",
            Self::CrashStop => "crashStop",
        }
    }
}

/// Bitmask selecting which [`FaultKind`] events may be injected during simulation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct FaultMask(pub u32);
impl FaultMask {
    /// Empty mask injecting zero faults.
    pub const NONE: Self = Self(0);
    /// Mask enabling all nine canonical fault kinds.
    pub const ALL: Self = Self((1 << 9) - 1);
    /// Creates a mask from a single [`FaultKind`].
    #[must_use]
    pub const fn of(kind: FaultKind) -> Self {
        Self(kind.bit())
    }
    /// Returns the bitwise union of `self` and `other`.
    #[must_use]
    pub const fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }
    /// Returns `true` iff `kind` is enabled in this mask.
    #[must_use]
    pub const fn contains(self, kind: FaultKind) -> bool {
        (self.0 & kind.bit()) != 0
    }
    /// Returns `true` iff no fault bits are set.
    #[must_use]
    pub const fn is_empty(self) -> bool {
        self.0 == 0
    }
}

/// Deterministic SplitMix64 PRNG with zero OS entropy or ambient state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FaultPrng {
    state: u64,
}
impl FaultPrng {
    /// Initializes a PRNG from `seed`.
    #[must_use]
    pub const fn new(seed: u64) -> Self {
        Self { state: seed }
    }
    /// Returns the current internal 64-bit state.
    #[must_use]
    pub const fn state(self) -> u64 {
        self.state
    }
    /// Advances state and returns the next deterministic `u64`.
    pub const fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(SPLITMIX_GAMMA);
        let mut z = self.state;
        z = (z ^ (z >> SPLITMIX_SHIFT_A)).wrapping_mul(SPLITMIX_MUL_A);
        z = (z ^ (z >> SPLITMIX_SHIFT_B)).wrapping_mul(SPLITMIX_MUL_B);
        z ^ (z >> SPLITMIX_SHIFT_C)
    }
    /// Returns a deterministic integer in `0..bound` (or `0` when `bound == 0`).
    pub const fn next_range(&mut self, bound: u64) -> u64 {
        if bound == 0 {
            0
        } else {
            self.next_u64() % bound
        }
    }
    /// Returns `true` with probability `ppm / FAULT_PPM_SCALE`.
    pub const fn next_bool_ppm(&mut self, ppm: u32) -> bool {
        if ppm == 0 {
            false
        } else if ppm >= FAULT_PPM_SCALE {
            true
        } else {
            self.next_range(FAULT_PPM_SCALE as u64) < (ppm as u64)
        }
    }
}

/// One CRC32-protected write-ahead log record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WalRecord {
    /// Monotonic sequence number within the WAL stream.
    pub seq: u64,
    /// Transaction identifier for `#transactional` all-or-nothing grouping.
    pub tx_id: u64,
    /// Commit durability contract (`#transactional`, `#idempotent(key)`, or `#raw`).
    pub strength: CommitStrength,
    /// Marks this record as the atomic commit barrier of `tx_id`.
    pub is_commit: bool,
    /// Idempotency key for `#idempotent(key)` retry deduplication.
    pub idem_key: String,
    /// Raw record payload bytes.
    pub payload: Vec<u8>,
}

/// Result of scanning and recovering a WAL byte image after crash or torn write.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WalRecovery {
    /// Number of valid CRC32-verified prefix bytes decoded.
    pub valid_bytes: usize,
    /// Number of trailing torn/corrupt bytes discarded.
    pub discarded_tail_bytes: usize,
    /// Committed `#transactional` records (all-or-nothing per `tx_id`).
    pub committed_tx: Vec<WalRecord>,
    /// Rolled-back uncommitted `#transactional` record count.
    pub rolled_back_tx_records: usize,
    /// Deduplicated `#idempotent(key)` records in deterministic key order.
    pub idempotent_entries: BTreeMap<String, Vec<u8>>,
    /// Count of duplicate `#idempotent(key)` retry records absorbed.
    pub deduplicated_retries: usize,
    /// `#raw` records decoded from the valid prefix.
    pub raw_records: Vec<WalRecord>,
}

/// Summary of state transitions applied during [`WalVfs::simulate_crash`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct CrashSummary {
    /// Number of paths whose unflushed pending writes were dropped.
    pub dropped_paths: usize,
    /// Number of paths that received a strict-prefix torn write into durable storage.
    pub torn_paths: usize,
    /// Number of pending writes flushed out of order before crash.
    pub reordered_writes: usize,
    /// Number of open virtual handles reclaimed on crash-stop.
    pub closed_handles: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct PendingWrite {
    path: String,
    bytes: Vec<u8>,
}

/// Encodes one [`WalRecord`] into a self-framing CRC32-protected byte buffer.
#[must_use]
pub fn encode_wal_record(rec: &WalRecord) -> Vec<u8> {
    let kbytes = rec.idem_key.as_bytes();
    let total = WAL_HEADER_BYTES + kbytes.len() + rec.payload.len() + WAL_CRC_BYTES;
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(&WAL_FRAME_MAGIC);
    out.push(if rec.is_commit { WAL_FLAG_COMMIT } else { 0 });
    out.push(match rec.strength {
        CommitStrength::Transactional => WAL_STRENGTH_TX,
        CommitStrength::Idempotent => WAL_STRENGTH_IDEM,
        CommitStrength::Raw => WAL_STRENGTH_RAW,
    });
    out.extend_from_slice(&rec.seq.to_le_bytes());
    out.extend_from_slice(&rec.tx_id.to_le_bytes());
    out.extend_from_slice(
        &u32::try_from(kbytes.len())
            .unwrap_or(u32::MAX)
            .to_le_bytes(),
    );
    out.extend_from_slice(
        &u32::try_from(rec.payload.len())
            .unwrap_or(u32::MAX)
            .to_le_bytes(),
    );
    out.extend_from_slice(kbytes);
    out.extend_from_slice(&rec.payload);
    out.extend_from_slice(&crc32_ieee(&out).to_le_bytes());
    out
}

fn decode_one_wal_record(buf: &[u8]) -> Option<(WalRecord, usize)> {
    if buf.len() < WAL_HEADER_BYTES + WAL_CRC_BYTES || buf[..4] != WAL_FRAME_MAGIC {
        return None;
    }
    let is_commit = (buf[4] & WAL_FLAG_COMMIT) != 0;
    let strength = match buf[5] {
        WAL_STRENGTH_TX => CommitStrength::Transactional,
        WAL_STRENGTH_IDEM => CommitStrength::Idempotent,
        WAL_STRENGTH_RAW => CommitStrength::Raw,
        _ => return None,
    };
    let seq = u64::from_le_bytes(buf[6..14].try_into().ok()?);
    let tx_id = u64::from_le_bytes(buf[14..22].try_into().ok()?);
    let klen = usize::try_from(u32::from_le_bytes(buf[22..26].try_into().ok()?)).ok()?;
    let plen = usize::try_from(u32::from_le_bytes(buf[26..30].try_into().ok()?)).ok()?;
    let body_end = WAL_HEADER_BYTES.checked_add(klen)?.checked_add(plen)?;
    let frame_end = body_end.checked_add(WAL_CRC_BYTES)?;
    if frame_end > buf.len() {
        return None;
    }
    let stored_crc = u32::from_le_bytes(buf[body_end..frame_end].try_into().ok()?);
    if crc32_ieee(&buf[..body_end]) != stored_crc {
        return None;
    }
    let idem_key = std::str::from_utf8(&buf[WAL_HEADER_BYTES..WAL_HEADER_BYTES + klen])
        .ok()?
        .to_owned();
    let payload = buf[WAL_HEADER_BYTES + klen..body_end].to_vec();
    Some((
        WalRecord {
            seq,
            tx_id,
            strength,
            is_commit,
            idem_key,
            payload,
        },
        frame_end,
    ))
}

/// Decodes the longest valid CRC32-verified prefix of WAL records from `bytes`
/// and classifies `#transactional` commits vs `#idempotent(key)` deduplicated entries.
#[must_use]
pub fn recover_wal_bytes(bytes: &[u8]) -> WalRecovery {
    let mut rec = WalRecovery::default();
    let mut offset = 0usize;
    let mut pending_tx: BTreeMap<u64, Vec<WalRecord>> = BTreeMap::new();
    while let Some((entry, consumed)) = decode_one_wal_record(&bytes[offset..]) {
        offset += consumed;
        match entry.strength {
            CommitStrength::Transactional => {
                let (tx_id, commit) = (entry.tx_id, entry.is_commit);
                pending_tx.entry(tx_id).or_default().push(entry);
                if commit && let Some(batch) = pending_tx.remove(&tx_id) {
                    rec.committed_tx.extend(batch);
                }
            }
            CommitStrength::Idempotent => match rec.idempotent_entries.entry(entry.idem_key) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(entry.payload);
                }
                std::collections::btree_map::Entry::Occupied(_) => {
                    rec.deduplicated_retries += 1;
                }
            },
            CommitStrength::Raw => rec.raw_records.push(entry),
        }
    }
    rec.rolled_back_tx_records = pending_tx.values().map(Vec::len).sum();
    rec.valid_bytes = offset;
    rec.discarded_tail_bytes = bytes.len().saturating_sub(offset);
    rec
}

/// Dual durable-vs-pending virtual filesystem double for torn-write & WAL crash testing.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct WalVfs {
    durable: BTreeMap<String, Vec<u8>>,
    pending: BTreeMap<String, Vec<u8>>,
    pending_log: Vec<PendingWrite>,
    open_handles: BTreeSet<u64>,
    next_handle: u64,
}
impl WalVfs {
    /// Creates an empty [`WalVfs`] with zero files and zero open handles.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }
    /// Opens a tracked virtual file handle, returning its unique handle ID.
    pub fn open_handle(&mut self) -> u64 {
        self.next_handle = self.next_handle.wrapping_add(1);
        self.open_handles.insert(self.next_handle);
        self.next_handle
    }
    /// Closes a previously opened virtual handle, returning `true` if it was open.
    pub fn close_handle(&mut self, handle: u64) -> bool {
        self.open_handles.remove(&handle)
    }
    /// Returns the number of currently open virtual file handles.
    #[must_use]
    pub fn open_resources(&self) -> u64 {
        u64::try_from(self.open_handles.len()).unwrap_or(u64::MAX)
    }
    /// Writes `bytes` into the buffered (`pending`) layer for `path` without fsyncing.
    pub fn write_pending(&mut self, path: &str, bytes: Vec<u8>) {
        self.pending.insert(path.to_owned(), bytes.clone());
        self.pending_log.push(PendingWrite {
            path: path.to_owned(),
            bytes,
        });
    }
    /// Appends one CRC32-framed [`WalRecord`] to the pending WAL image at `path`.
    pub fn append_wal_record(&mut self, path: &str, record: &WalRecord) {
        let mut buf = self
            .read_visible(path)
            .map_or_else(Vec::new, <[u8]>::to_vec);
        buf.extend_from_slice(&encode_wal_record(record));
        self.write_pending(path, buf);
    }
    /// Flushes the buffered (`pending`) image of `path` to `durable` storage.
    pub fn fsync(&mut self, path: &str) -> bool {
        let Some(bytes) = self.pending.get(path).cloned() else {
            return false;
        };
        self.durable.insert(path.to_owned(), bytes);
        self.pending_log.retain(|w| w.path != path);
        true
    }
    /// Persists a strict prefix of `bytes` directly into `durable` and syncs `pending`.
    pub fn write_torn_prefix(&mut self, path: &str, bytes: &[u8], prefix_len: usize) {
        let torn = bytes[..prefix_len.min(bytes.len())].to_vec();
        self.durable.insert(path.to_owned(), torn.clone());
        self.pending.insert(path.to_owned(), torn);
        self.pending_log.retain(|w| w.path != path);
    }
    /// Returns the visible bytes for `path` (`pending` if present, else `durable`).
    #[must_use]
    pub fn read_visible(&self, path: &str) -> Option<&[u8]> {
        self.pending
            .get(path)
            .or_else(|| self.durable.get(path))
            .map(Vec::as_slice)
    }
    /// Returns the fsynced `durable` bytes for `path`.
    #[must_use]
    pub fn read_durable(&self, path: &str) -> Option<&[u8]> {
        self.durable.get(path).map(Vec::as_slice)
    }
    /// Lists all known paths in sorted order.
    #[must_use]
    pub fn paths(&self) -> Vec<String> {
        self.durable
            .keys()
            .chain(self.pending.keys())
            .cloned()
            .collect::<BTreeSet<_>>()
            .into_iter()
            .collect()
    }
    /// Returns total pending bytes across all paths.
    #[must_use]
    pub fn total_bytes(&self) -> usize {
        self.pending.values().map(Vec::len).sum()
    }
    /// Simulates an abrupt power-loss / `#crashStop` using deterministic `seed` and `mask`.
    pub fn simulate_crash(&mut self, seed: u64, mask: FaultMask) -> CrashSummary {
        let mut prng = FaultPrng::new(seed);
        let mut summary = CrashSummary {
            closed_handles: self.open_resources(),
            ..CrashSummary::default()
        };
        self.open_handles.clear();
        if mask.contains(FaultKind::ReorderPending) && self.pending_log.len() > 1 {
            let pick = usize::try_from(prng.next_range(self.pending_log.len() as u64)).unwrap_or(0);
            let chosen = self.pending_log[pick].clone();
            self.durable.insert(chosen.path, chosen.bytes);
            summary.reordered_writes = 1;
        }
        let dirty: Vec<String> = self
            .pending
            .iter()
            .filter(|(k, v)| self.durable.get(*k) != Some(*v))
            .map(|(k, _)| k.clone())
            .collect();
        for path in dirty {
            if mask.contains(FaultKind::TornWrite)
                && let Some(pb) = self.pending.get(&path)
                && pb.len() > 1
            {
                let cut = 1 + usize::try_from(prng.next_range((pb.len() - 1) as u64)).unwrap_or(0);
                self.durable.insert(path.clone(), pb[..cut].to_vec());
                summary.torn_paths += 1;
            } else {
                summary.dropped_paths += 1;
            }
        }
        self.pending_log.clear();
        self.pending = self.durable.clone();
        summary
    }
    /// Recovers WAL records from the `durable` image at `path`.
    #[must_use]
    pub fn recover_wal(&self, path: &str) -> WalRecovery {
        self.durable
            .get(path)
            .map_or_else(WalRecovery::default, |b| recover_wal_bytes(b))
    }
}

/// One deterministic scheduled fault injection at operation index `step`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct FaultScheduleEntry {
    /// Zero-based port operation step index.
    pub step: usize,
    /// Injected fault kind.
    pub kind: FaultKind,
    /// Deterministic auxiliary parameter (e.g., torn-write cut seed or skew ns).
    pub param: u64,
}
