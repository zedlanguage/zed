//! Fail-closed untrusted PGO profile loader, schema, and advisory-only heuristic queries.
//!
//! An [`UntrustedPgoProfile`] is strictly advisory: it can ONLY guide branch-probability,
//! inlining-priority, and hot-block-layout heuristics. It can NEVER mutate ZIR semantics,
//! strip verification guards, or bypass `zed-verify`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;

/// Magic header for binary untrusted PGO profiles (`b"ZPGO"`).
pub const PGO_MAGIC: &[u8; 4] = b"ZPGO";
/// Current binary PGO schema version.
pub const PGO_VERSION: u16 = 1;
/// Maximum permitted function records in one untrusted PGO profile.
pub const MAX_PGO_FUNCTIONS: usize = 65_536;
/// Maximum permitted edge-weight entries per function record.
pub const MAX_PGO_EDGES_PER_FN: usize = 65_536;
/// Maximum permitted raw binary/text input bytes (`4 MiB`).
pub const MAX_PGO_BYTES: usize = 4 * 1024 * 1024;
/// Fixed-point per-mille threshold above which a branch is marked `LikelyTrue`.
pub const BRANCH_LIKELY_THRESHOLD_PM: u32 = 600;
/// Fixed-point per-mille threshold below which a branch is marked `LikelyFalse`.
pub const BRANCH_UNLIKELY_THRESHOLD_PM: u32 = 400;

/// Fail-closed error returned when parsing an untrusted binary or text PGO profile.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PgoLoadError {
    /// Input exceeded [`MAX_PGO_BYTES`] `(actual_len, max_len)`.
    InputTooLarge(usize, usize),
    /// Binary header was truncated or had invalid magic bytes.
    InvalidMagic,
    /// Schema version is unsupported.
    UnsupportedVersion(u16),
    /// Binary checksum did not match payload bytes `(expected, actual)`.
    ChecksumMismatch(u64, u64),
    /// Binary stream ended prematurely or had trailing garbage.
    TruncatedOrTrailing,
    /// Record count exceeded safety cap `(kind, count)`.
    CountLimitExceeded(&'static str, usize),
    /// Text profile line was malformed `(line_no, detail)`.
    MalformedTextLine(usize, &'static str),
}

impl fmt::Display for PgoLoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InputTooLarge(len, max) => write!(f, "PGO input too large ({len} > {max})"),
            Self::InvalidMagic => write!(f, "invalid PGO magic header"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported PGO schema version {v}"),
            Self::ChecksumMismatch(exp, act) => {
                write!(f, "PGO checksum mismatch: expected {exp:#x}, got {act:#x}")
            }
            Self::TruncatedOrTrailing => write!(f, "truncated or trailing bytes in PGO payload"),
            Self::CountLimitExceeded(k, n) => write!(f, "PGO {k} count {n} exceeds safety cap"),
            Self::MalformedTextLine(ln, d) => write!(f, "malformed PGO text at line {ln}: {d}"),
        }
    }
}

impl std::error::Error for PgoLoadError {}

/// Per-function untrusted execution counts and edge weights.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct PgoFnProfile {
    /// Function identifier.
    pub fn_id: u32,
    /// Total observed function entry count.
    pub entry_count: u64,
    /// Directed CFG edge execution counts `(src_node, dst_node) -> count`.
    pub edge_weights: BTreeMap<(u32, u32), u64>,
    /// Call-site execution counts `call_site_node -> count`.
    pub call_counts: BTreeMap<u32, u64>,
}

/// Untrusted PGO profile containing strictly advisory execution weights.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct UntrustedPgoProfile {
    /// Per-function profiles keyed deterministically by `fn_id`.
    pub functions: BTreeMap<u32, PgoFnProfile>,
}

/// Advisory branch-prediction hint in fixed-point per-mille (`0..=1000`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BranchHint {
    /// True branch is predicted taken with the given per-mille probability (`600..=1000`).
    LikelyTrue(u32),
    /// False branch is predicted taken (true probability `0..=400`).
    LikelyFalse(u32),
    /// No strong profile bias; fall back to static compiler heuristics.
    Neutral,
}

/// Advisory inlining priority hint (never overrides recursion, purity, or size safety caps).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InlineDecision {
    /// Hot call site eligible for raised inline priority.
    BoostInline,
    /// Use default static inline policy.
    DefaultPolicy,
    /// Cold call site; defer inlining to preserve I-cache locality.
    ColdDefer,
}

/// Outcome of fail-closed loading via [`load_untrusted_pgo_or_empty`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PgoLoadOutcome {
    /// Loaded profile, or [`UntrustedPgoProfile::empty`] when rejected.
    pub profile: UntrustedPgoProfile,
    /// `true` when untrusted input was rejected and safely replaced with an empty profile.
    pub rejected: bool,
    /// Rejection reason if `rejected` is `true`.
    pub error: Option<PgoLoadError>,
}

/// Read-only advisory heuristic plan derived from an [`UntrustedPgoProfile`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PgoAdvisoryPlan {
    /// Advisory branch hints keyed by `(fn_id, src_node)`.
    pub branch_hints: BTreeMap<(u32, u32), BranchHint>,
    /// Advisory inline decisions keyed by `(fn_id, call_site)`.
    pub inline_decisions: BTreeMap<(u32, u32), InlineDecision>,
    /// Deterministic hot-first function ordering (highest `entry_count` first, tie-broken by `fn_id`).
    pub hot_fn_order: Vec<u32>,
}

impl UntrustedPgoProfile {
    /// Creates an empty advisory profile (no hints).
    #[must_use]
    pub fn empty() -> Self {
        Self::default()
    }

    fn fn_mut(&mut self, fn_id: u32) -> &mut PgoFnProfile {
        self.functions.entry(fn_id).or_insert_with(|| PgoFnProfile {
            fn_id,
            ..PgoFnProfile::default()
        })
    }

    /// Inserts or merges a function entry count saturating at `u64::MAX`.
    pub fn record_entry(&mut self, fn_id: u32, count: u64) {
        let fp = self.fn_mut(fn_id);
        fp.entry_count = fp.entry_count.saturating_add(count);
    }

    /// Inserts or merges a directed CFG edge weight `(src, dst)`.
    pub fn record_edge(&mut self, fn_id: u32, src: u32, dst: u32, weight: u64) {
        let slot = self
            .fn_mut(fn_id)
            .edge_weights
            .entry((src, dst))
            .or_insert(0);
        *slot = slot.saturating_add(weight);
    }

    /// Inserts or merges a call-site execution count.
    pub fn record_call(&mut self, fn_id: u32, call_site: u32, count: u64) {
        let slot = self.fn_mut(fn_id).call_counts.entry(call_site).or_insert(0);
        *slot = slot.saturating_add(count);
    }

    /// Queries an advisory branch hint in fixed-point per-mille (`0..=1000`).
    #[must_use]
    pub fn branch_probability(
        &self,
        fn_id: u32,
        src_node: u32,
        true_dst: u32,
        false_dst: u32,
    ) -> BranchHint {
        let Some(fp) = self.functions.get(&fn_id) else {
            return BranchHint::Neutral;
        };
        let t = fp
            .edge_weights
            .get(&(src_node, true_dst))
            .copied()
            .unwrap_or(0);
        let f = fp
            .edge_weights
            .get(&(src_node, false_dst))
            .copied()
            .unwrap_or(0);
        let total = t.saturating_add(f);
        if total == 0 {
            return BranchHint::Neutral;
        }
        let pm = u32::try_from((u128::from(t) * 1000) / u128::from(total)).unwrap_or(500);
        if pm >= BRANCH_LIKELY_THRESHOLD_PM {
            BranchHint::LikelyTrue(pm)
        } else if pm <= BRANCH_UNLIKELY_THRESHOLD_PM {
            BranchHint::LikelyFalse(pm)
        } else {
            BranchHint::Neutral
        }
    }

    /// Queries an advisory inline decision without ever bypassing static node caps.
    #[must_use]
    pub fn inline_priority(
        &self,
        fn_id: u32,
        call_site: u32,
        callee_nodes: usize,
        max_inline_nodes: usize,
        hot_threshold: u64,
    ) -> InlineDecision {
        if callee_nodes > max_inline_nodes {
            return InlineDecision::ColdDefer;
        }
        let Some(fp) = self.functions.get(&fn_id) else {
            return InlineDecision::DefaultPolicy;
        };
        let count = fp.call_counts.get(&call_site).copied().unwrap_or(0);
        if count >= hot_threshold && hot_threshold > 0 {
            InlineDecision::BoostInline
        } else if fp.entry_count >= hot_threshold && count == 0 {
            InlineDecision::ColdDefer
        } else {
            InlineDecision::DefaultPolicy
        }
    }

    /// Returns a deterministic hot-first permutation of `blocks` (always an exact bijection).
    #[must_use]
    pub fn layout_hot_order(&self, fn_id: u32, blocks: &[u32]) -> Vec<u32> {
        let Some(fp) = self.functions.get(&fn_id) else {
            return blocks.to_vec();
        };
        let mut incoming: BTreeMap<u32, u64> = BTreeMap::new();
        for (&(_, dst), &w) in &fp.edge_weights {
            let slot = incoming.entry(dst).or_insert(0);
            *slot = slot.saturating_add(w);
        }
        let mut indexed: Vec<(usize, u32, u64)> = blocks
            .iter()
            .enumerate()
            .map(|(idx, &b)| (idx, b, incoming.get(&b).copied().unwrap_or(0)))
            .collect();
        indexed.sort_by(|a, b| b.2.cmp(&a.2).then_with(|| a.0.cmp(&b.0)));
        indexed.into_iter().map(|(_, b, _)| b).collect()
    }
}

/// Computes deterministic 64-bit FNV-1a checksum over `bytes`.
#[must_use]
pub fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

/// Encodes an [`UntrustedPgoProfile`] into the deterministic binary `ZPGO` wire format.
#[must_use]
pub fn encode_pgo_binary(profile: &UntrustedPgoProfile) -> Vec<u8> {
    let mut payload = Vec::new();
    let fn_count = u32::try_from(profile.functions.len()).unwrap_or(u32::MAX);
    payload.extend_from_slice(&fn_count.to_le_bytes());
    for fp in profile.functions.values() {
        payload.extend_from_slice(&fp.fn_id.to_le_bytes());
        payload.extend_from_slice(&fp.entry_count.to_le_bytes());
        let ec = u32::try_from(fp.edge_weights.len()).unwrap_or(u32::MAX);
        payload.extend_from_slice(&ec.to_le_bytes());
        for (&(src, dst), &w) in &fp.edge_weights {
            payload.extend_from_slice(&src.to_le_bytes());
            payload.extend_from_slice(&dst.to_le_bytes());
            payload.extend_from_slice(&w.to_le_bytes());
        }
        let cc = u32::try_from(fp.call_counts.len()).unwrap_or(u32::MAX);
        payload.extend_from_slice(&cc.to_le_bytes());
        for (&site, &cnt) in &fp.call_counts {
            payload.extend_from_slice(&site.to_le_bytes());
            payload.extend_from_slice(&cnt.to_le_bytes());
        }
    }
    let checksum = fnv1a_64(&payload);
    let mut out = Vec::with_capacity(16 + payload.len());
    out.extend_from_slice(PGO_MAGIC);
    out.extend_from_slice(&PGO_VERSION.to_le_bytes());
    out.extend_from_slice(&0u16.to_le_bytes());
    out.extend_from_slice(&checksum.to_le_bytes());
    out.extend_from_slice(&payload);
    out
}

fn read_bytes<const N: usize>(buf: &[u8], pos: &mut usize) -> Result<[u8; N], PgoLoadError> {
    let end = pos
        .checked_add(N)
        .ok_or(PgoLoadError::TruncatedOrTrailing)?;
    let s = buf
        .get(*pos..end)
        .ok_or(PgoLoadError::TruncatedOrTrailing)?;
    *pos = end;
    s.try_into().map_err(|_| PgoLoadError::TruncatedOrTrailing)
}

fn read_u32(buf: &[u8], pos: &mut usize) -> Result<u32, PgoLoadError> {
    Ok(u32::from_le_bytes(read_bytes::<4>(buf, pos)?))
}

fn read_u64(buf: &[u8], pos: &mut usize) -> Result<u64, PgoLoadError> {
    Ok(u64::from_le_bytes(read_bytes::<8>(buf, pos)?))
}

/// Fail-closed parser for untrusted binary `ZPGO` profiles.
pub fn parse_untrusted_pgo_binary(bytes: &[u8]) -> Result<UntrustedPgoProfile, PgoLoadError> {
    if bytes.len() > MAX_PGO_BYTES {
        return Err(PgoLoadError::InputTooLarge(bytes.len(), MAX_PGO_BYTES));
    }
    if bytes.len() < 16 || &bytes[0..4] != PGO_MAGIC {
        return Err(PgoLoadError::InvalidMagic);
    }
    let version = u16::from_le_bytes([bytes[4], bytes[5]]);
    if version != PGO_VERSION {
        return Err(PgoLoadError::UnsupportedVersion(version));
    }
    let expected = u64::from_le_bytes(
        bytes[8..16]
            .try_into()
            .map_err(|_| PgoLoadError::InvalidMagic)?,
    );
    let payload = &bytes[16..];
    let actual = fnv1a_64(payload);
    if expected != actual {
        return Err(PgoLoadError::ChecksumMismatch(expected, actual));
    }
    parse_pgo_binary_payload(payload)
}

fn parse_pgo_binary_payload(payload: &[u8]) -> Result<UntrustedPgoProfile, PgoLoadError> {
    let mut pos = 0usize;
    let fn_count = read_u32(payload, &mut pos)? as usize;
    if fn_count > MAX_PGO_FUNCTIONS {
        return Err(PgoLoadError::CountLimitExceeded("functions", fn_count));
    }
    let mut funcs = Vec::with_capacity(fn_count);
    for _ in 0..fn_count {
        let fn_id = read_u32(payload, &mut pos)?;
        let entry_count = read_u64(payload, &mut pos)?;
        let edge_count = read_u32(payload, &mut pos)? as usize;
        if edge_count > MAX_PGO_EDGES_PER_FN {
            return Err(PgoLoadError::CountLimitExceeded("edges", edge_count));
        }
        let mut edges = Vec::with_capacity(edge_count);
        for _ in 0..edge_count {
            let src = read_u32(payload, &mut pos)?;
            let dst = read_u32(payload, &mut pos)?;
            edges.push(((src, dst), read_u64(payload, &mut pos)?));
        }
        let call_count = read_u32(payload, &mut pos)? as usize;
        if call_count > MAX_PGO_EDGES_PER_FN {
            return Err(PgoLoadError::CountLimitExceeded("calls", call_count));
        }
        let mut calls = Vec::with_capacity(call_count);
        for _ in 0..call_count {
            let site = read_u32(payload, &mut pos)?;
            calls.push((site, read_u64(payload, &mut pos)?));
        }
        funcs.push((
            fn_id,
            PgoFnProfile {
                fn_id,
                entry_count,
                edge_weights: edges.into_iter().collect(),
                call_counts: calls.into_iter().collect(),
            },
        ));
    }
    let prof = UntrustedPgoProfile {
        functions: funcs.into_iter().collect(),
    };
    if pos != payload.len() {
        return Err(PgoLoadError::TruncatedOrTrailing);
    }
    Ok(prof)
}

/// Encodes an [`UntrustedPgoProfile`] into a deterministic line-oriented text format.
#[must_use]
pub fn encode_pgo_text(profile: &UntrustedPgoProfile) -> String {
    let mut out = String::from("ZPGO v1\n");
    for fp in profile.functions.values() {
        out.push_str(&format!("fn {} {}\n", fp.fn_id, fp.entry_count));
        for (&(src, dst), &w) in &fp.edge_weights {
            out.push_str(&format!("edge {} {} {} {}\n", fp.fn_id, src, dst, w));
        }
        for (&site, &cnt) in &fp.call_counts {
            out.push_str(&format!("call {} {} {}\n", fp.fn_id, site, cnt));
        }
    }
    out
}

/// Fail-closed parser for untrusted text `ZPGO v1` profiles.
pub fn parse_untrusted_pgo_text(text: &str) -> Result<UntrustedPgoProfile, PgoLoadError> {
    if text.len() > MAX_PGO_BYTES {
        return Err(PgoLoadError::InputTooLarge(text.len(), MAX_PGO_BYTES));
    }
    let mut lines = text.lines().enumerate();
    let Some((_, hdr)) = lines.next() else {
        return Err(PgoLoadError::InvalidMagic);
    };
    if hdr.trim() != "ZPGO v1" {
        return Err(PgoLoadError::InvalidMagic);
    }
    let mut prof = UntrustedPgoProfile::empty();
    for (idx, raw) in lines {
        let trimmed = raw.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        parse_pgo_text_record(&mut prof, idx + 1, trimmed)?;
    }
    Ok(prof)
}

fn parse_pgo_text_record(
    prof: &mut UntrustedPgoProfile,
    line: usize,
    trimmed: &str,
) -> Result<(), PgoLoadError> {
    let parts: Vec<&str> = trimmed.split_whitespace().collect();
    let pu32 = |s: &str| {
        s.parse::<u32>()
            .map_err(|_| PgoLoadError::MalformedTextLine(line, "invalid u32"))
    };
    let pu64 = |s: &str| {
        s.parse::<u64>()
            .map_err(|_| PgoLoadError::MalformedTextLine(line, "invalid u64"))
    };
    match parts.as_slice() {
        ["fn", fid, cnt] => prof.record_entry(pu32(fid)?, pu64(cnt)?),
        ["edge", fid, src, dst, w] => {
            prof.record_edge(pu32(fid)?, pu32(src)?, pu32(dst)?, pu64(w)?)
        }
        ["call", fid, site, cnt] => prof.record_call(pu32(fid)?, pu32(site)?, pu64(cnt)?),
        _ => return Err(PgoLoadError::MalformedTextLine(line, "unknown record")),
    }
    Ok(())
}

/// Fail-closed loader: any corrupted/adversarial binary profile falls back to an empty profile.
#[must_use]
pub fn load_untrusted_pgo_or_empty(bytes: &[u8]) -> PgoLoadOutcome {
    match parse_untrusted_pgo_binary(bytes) {
        Ok(profile) => PgoLoadOutcome {
            profile,
            rejected: false,
            error: None,
        },
        Err(err) => PgoLoadOutcome {
            profile: UntrustedPgoProfile::empty(),
            rejected: true,
            error: Some(err),
        },
    }
}

/// Computes an advisory-only [`PgoAdvisoryPlan`] from a profile and branch/call query lists.
///
/// Takes immutable inputs only: untrusted PGO cannot alter ZIR semantics or bypass verification.
#[must_use]
pub fn build_pgo_advisory_plan(
    profile: &UntrustedPgoProfile,
    branch_queries: &[(u32, u32, u32, u32)],
    call_queries: &[(u32, u32, usize)],
    max_inline_nodes: usize,
    hot_threshold: u64,
) -> PgoAdvisoryPlan {
    let mut branch_hints = BTreeMap::new();
    for &(fid, src, t_dst, f_dst) in branch_queries {
        branch_hints.insert(
            (fid, src),
            profile.branch_probability(fid, src, t_dst, f_dst),
        );
    }
    let mut inline_decisions = BTreeMap::new();
    for &(fid, site, callee_nodes) in call_queries {
        let dec = profile.inline_priority(fid, site, callee_nodes, max_inline_nodes, hot_threshold);
        inline_decisions.insert((fid, site), dec);
    }
    let mut ranked: Vec<(u32, u64)> = profile
        .functions
        .values()
        .map(|f| (f.fn_id, f.entry_count))
        .collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let hot_fn_order = ranked.into_iter().map(|(fid, _)| fid).collect();
    PgoAdvisoryPlan {
        branch_hints,
        inline_decisions,
        hot_fn_order,
    }
}
