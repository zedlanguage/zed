//! Deterministic `.zedi` α-content-addressed unit interface summary codec (`§9.2` / `§10.2`).
//!
//! Encodes and verifies each compiled unit's public interface digest (`interface_hash`),
//! private implementation digest (`body_hash`), canonical dependency `(unit, interface_hash)`
//! table, serialized `S0` ZIR/check summary payload, and trailing BLAKE3 integrity tag.
//! Private-body edits change `body_hash` while preserving `interface_hash` bit-identically,
//! enabling `O(edited_units)` incremental rebuild cutoffs with fail-closed integrity checks.

use std::collections::BTreeMap;
use std::error::Error;
use std::fmt;

use zed_hash::{Digest, Domain, Hasher};

/// Four-byte `.zedi` wire magic header (`"ZEDI"`).
pub const ZEDI_MAGIC: [u8; 4] = *b"ZEDI";
/// Current `.zedi` wire format version (`1`).
pub const ZEDI_FORMAT_VERSION: u32 = 1;
/// Default compiler ABI tag baked into `.zedi` interface and body digests.
pub const ZEDI_ABI_TAG: &str = "zedi.abi.v1";
/// Maximum accepted `.zedi` frame length in bytes (`64 MiB`).
pub const ZEDI_MAX_FRAME_BYTES: usize = 64 * 1024 * 1024;
/// Byte width of a BLAKE3-256 digest in `.zedi` frames.
pub const ZEDI_DIGEST_BYTES: usize = 32;
/// Fixed header byte width (`magic[4] + version[4]`).
const ZEDI_HEADER_BYTES: usize = 8;
/// Width of a little-endian `u32` length field.
const U32_BYTES: usize = 4;
/// Sub-tag separating interface exports from dependencies in `Domain::Module`.
const TAG_IFACE_ROOT: u8 = 0x11;
/// Sub-tag for each public export item.
const TAG_EXPORT_ITEM: u8 = 0x12;
/// Sub-tag for each dependency interface digest.
const TAG_DEP_ITEM: u8 = 0x13;
/// Sub-tag for private body hashing in `Domain::Source`.
const TAG_BODY_ROOT: u8 = 0x21;
/// Sub-tag for `.zedi` frame integrity verification in `Domain::Cert`.
const TAG_INTEGRITY_ROOT: u8 = 0x31;

/// Public exported declaration metadata hashed into a unit's `interface_hash`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZediExportItem {
    /// Exported symbol name.
    pub name: String,
    /// Public type/function signature (α-normalized before hashing).
    pub signature: String,
    /// Declared effect labels (sorted canonically before hashing).
    pub effects: Vec<String>,
    /// Declared capability port names (sorted canonically before hashing).
    pub caps: Vec<String>,
}

/// Canonical `(unit, interface_hash)` dependency entry recorded in a `.zedi` summary.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZediDepDigest {
    /// Canonical dependency unit path.
    pub unit: String,
    /// Dependency's α-normalized public `interface_hash`.
    pub interface_hash: Digest,
}

/// Inputs required to construct a deterministic [`ZediSummary`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZediUnitInput {
    /// Canonical unit path (e.g. `"app/math"`).
    pub unit_path: String,
    /// Compiler ABI/version tag.
    pub abi_tag: String,
    /// Public exported items (order-independent; sorted by `name` during hashing).
    pub exports: Vec<ZediExportItem>,
    /// Private implementation body source/IR text (excluded from `interface_hash`).
    pub private_body: String,
    /// Upstream dependency `(unit, interface_hash)` pairs (order-independent).
    pub deps: Vec<ZediDepDigest>,
    /// Serialized `S0` ZIR / check summary payload bytes.
    pub s0_payload: Vec<u8>,
}

/// Verified `.zedi` interface and build summary for one compiled unit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ZediSummary {
    /// Canonical unit path.
    pub unit_path: String,
    /// Compiler ABI/version tag.
    pub abi_tag: String,
    /// α-normalized public interface BLAKE3 digest (cutoff key for downstream dependents).
    pub interface_hash: Digest,
    /// Private implementation + payload BLAKE3 digest.
    pub body_hash: Digest,
    /// Canonically sorted dependency `(unit, interface_hash)` table.
    pub deps: Vec<ZediDepDigest>,
    /// Serialized `S0` ZIR / check summary payload bytes.
    pub s0_payload: Vec<u8>,
    /// Trailing BLAKE3 integrity tag over the entire framed summary.
    pub integrity_tag: Digest,
}

/// Fail-closed decode/verification errors for `.zedi` frames.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZediCodecError {
    /// Frame does not start with [`ZEDI_MAGIC`].
    BadMagic,
    /// Frame version does not match [`ZEDI_FORMAT_VERSION`].
    UnsupportedVersion(u32),
    /// Frame ended unexpectedly while decoding a field.
    Truncated,
    /// Extra unconsumed bytes remained after the integrity tag.
    TrailingBytes(usize),
    /// Recomputed BLAKE3 integrity tag did not match the stored tag.
    DigestMismatch,
    /// A length-prefixed string field contained invalid UTF-8.
    InvalidUtf8,
    /// Frame exceeded [`ZEDI_MAX_FRAME_BYTES`].
    FrameTooLarge(usize),
}

impl fmt::Display for ZediCodecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadMagic => write!(f, "invalid .zedi magic header"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported .zedi format version {v}"),
            Self::Truncated => write!(f, "truncated .zedi frame"),
            Self::TrailingBytes(n) => write!(f, "unexpected {n} trailing byte(s) in .zedi frame"),
            Self::DigestMismatch => write!(f, ".zedi BLAKE3 integrity tag mismatch"),
            Self::InvalidUtf8 => write!(f, "invalid UTF-8 in .zedi string field"),
            Self::FrameTooLarge(n) => write!(f, ".zedi frame size {n} exceeds limit"),
        }
    }
}

impl Error for ZediCodecError {}

/// Canonicalizes a public signature string so α-equivalent parameter renamings and
/// formatting differences hash identically.
///
/// Inside parameter lists `(...)`, each `param_name: Type` binding is rewritten to
/// `$i:Type` (0-indexed), and redundant ASCII whitespace is stripped.
pub fn alpha_normalize_signature(sig: &str) -> String {
    let compact: String = sig.chars().filter(|c| !c.is_ascii_whitespace()).collect();
    let Some(open) = compact.find('(') else {
        return compact;
    };
    let Some(close) = find_matching_paren(&compact, open) else {
        return compact;
    };
    let params = &compact[open + 1..close];
    let mut out = String::with_capacity(compact.len());
    out.push_str(&compact[..=open]);
    if !params.is_empty() {
        for (idx, raw) in split_top_level_params(params).into_iter().enumerate() {
            if idx > 0 {
                out.push(',');
            }
            if let Some(colon) = raw.find(':') {
                let ty = &raw[colon + 1..];
                out.push('$');
                out.push_str(&idx.to_string());
                out.push(':');
                out.push_str(ty);
            } else {
                out.push_str(raw);
            }
        }
    }
    out.push_str(&compact[close..]);
    out
}

fn find_matching_paren(s: &str, open: usize) -> Option<usize> {
    let mut depth = 0usize;
    for (idx, ch) in s[open..].char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => {
                depth = depth.saturating_sub(1);
                if depth == 0 {
                    return (ch == ')').then_some(open + idx);
                }
            }
            _ => {}
        }
    }
    None
}

fn split_top_level_params(params: &str) -> Vec<&str> {
    let mut parts = Vec::new();
    let (mut depth, mut start) = (0usize, 0usize);
    for (idx, ch) in params.char_indices() {
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = depth.saturating_sub(1),
            ',' if depth == 0 => {
                parts.push(&params[start..idx]);
                start = idx + 1;
            }
            _ => {}
        }
    }
    parts.push(&params[start..]);
    parts
}

/// Computes the canonical α-normalized public `interface_hash` for a unit.
///
/// Independent of export declaration order, dependency order, private body text,
/// and α-equivalent parameter binder names.
pub fn compute_interface_hash(
    unit_path: &str,
    abi_tag: &str,
    exports: &[ZediExportItem],
    deps: &[ZediDepDigest],
) -> Digest {
    let mut sorted_exports: Vec<&ZediExportItem> = exports.iter().collect();
    sorted_exports.sort_by(|a, b| a.name.cmp(&b.name));
    let mut sorted_deps: Vec<&ZediDepDigest> = deps.iter().collect();
    sorted_deps.sort_by(|a, b| a.unit.cmp(&b.unit));

    let mut h = Hasher::new(Domain::Module);
    h.write_tag(TAG_IFACE_ROOT);
    h.write_str(unit_path);
    h.write_str(abi_tag);
    h.write_u32(sorted_exports.len() as u32);
    for item in sorted_exports {
        h.write_tag(TAG_EXPORT_ITEM);
        h.write_str(&item.name);
        h.write_str(&alpha_normalize_signature(&item.signature));
        let mut effs = item.effects.clone();
        effs.sort();
        h.write_u32(effs.len() as u32);
        for e in &effs {
            h.write_str(e);
        }
        let mut caps = item.caps.clone();
        caps.sort();
        h.write_u32(caps.len() as u32);
        for c in &caps {
            h.write_str(c);
        }
    }
    h.write_u32(sorted_deps.len() as u32);
    for dep in sorted_deps {
        h.write_tag(TAG_DEP_ITEM);
        h.write_str(&dep.unit);
        h.write_digest(dep.interface_hash);
    }
    h.finish()
}

/// Computes the implementation `body_hash` covering private body text and `S0` payload.
pub fn compute_body_hash(
    unit_path: &str,
    abi_tag: &str,
    interface_hash: Digest,
    private_body: &str,
    s0_payload: &[u8],
) -> Digest {
    let mut h = Hasher::new(Domain::Source);
    h.write_tag(TAG_BODY_ROOT);
    h.write_str(unit_path);
    h.write_str(abi_tag);
    h.write_digest(interface_hash);
    h.write_str(private_body);
    h.write_bytes(s0_payload);
    h.finish()
}

/// Computes the BLAKE3 integrity tag over the serialized `.zedi` frame body.
fn compute_integrity_tag(frame_body: &[u8]) -> Digest {
    let mut h = Hasher::new(Domain::Cert);
    h.write_tag(TAG_INTEGRITY_ROOT);
    h.write_bytes(frame_body);
    h.finish()
}

/// Builds a canonical, integrity-tagged [`ZediSummary`] from [`ZediUnitInput`].
pub fn build_zedi_summary(input: &ZediUnitInput) -> ZediSummary {
    let mut deps = input.deps.clone();
    deps.sort_by(|a, b| a.unit.cmp(&b.unit));
    let interface_hash =
        compute_interface_hash(&input.unit_path, &input.abi_tag, &input.exports, &deps);
    let body_hash = compute_body_hash(
        &input.unit_path,
        &input.abi_tag,
        interface_hash,
        &input.private_body,
        &input.s0_payload,
    );
    let mut summary = ZediSummary {
        unit_path: input.unit_path.clone(),
        abi_tag: input.abi_tag.clone(),
        interface_hash,
        body_hash,
        deps,
        s0_payload: input.s0_payload.clone(),
        integrity_tag: Digest::ZERO,
    };
    let body = encode_zedi_body(&summary);
    summary.integrity_tag = compute_integrity_tag(&body);
    summary
}

/// Serializes the unsigned `.zedi` frame body (everything preceding the 32-byte tag).
fn encode_zedi_body(summary: &ZediSummary) -> Vec<u8> {
    let est = ZEDI_HEADER_BYTES
        + U32_BYTES * 4
        + summary.unit_path.len()
        + summary.abi_tag.len()
        + ZEDI_DIGEST_BYTES * 2
        + summary.deps.len() * (U32_BYTES + ZEDI_DIGEST_BYTES + 16)
        + summary.s0_payload.len();
    let mut out = Vec::with_capacity(est);
    out.extend_from_slice(&ZEDI_MAGIC);
    out.extend_from_slice(&ZEDI_FORMAT_VERSION.to_le_bytes());
    write_lp_bytes(&mut out, summary.unit_path.as_bytes());
    write_lp_bytes(&mut out, summary.abi_tag.as_bytes());
    out.extend_from_slice(summary.interface_hash.as_bytes());
    out.extend_from_slice(summary.body_hash.as_bytes());
    out.extend_from_slice(&(summary.deps.len() as u32).to_le_bytes());
    for dep in &summary.deps {
        write_lp_bytes(&mut out, dep.unit.as_bytes());
        out.extend_from_slice(dep.interface_hash.as_bytes());
    }
    write_lp_bytes(&mut out, &summary.s0_payload);
    out
}

/// Encodes a [`ZediSummary`] into a self-verifying binary `.zedi` frame.
pub fn encode_zedi(summary: &ZediSummary) -> Vec<u8> {
    let mut frame = encode_zedi_body(summary);
    let tag = compute_integrity_tag(&frame);
    frame.extend_from_slice(tag.as_bytes());
    frame
}

/// Decodes and fail-closed verifies a binary `.zedi` frame.
///
/// Rejects corrupt, truncated, wrong-magic, wrong-version, trailing-byte, invalid-UTF-8,
/// oversized, or BLAKE3-mismatched payloads.
pub fn decode_zedi(bytes: &[u8]) -> Result<ZediSummary, ZediCodecError> {
    if bytes.len() > ZEDI_MAX_FRAME_BYTES {
        return Err(ZediCodecError::FrameTooLarge(bytes.len()));
    }
    if bytes.len() < ZEDI_HEADER_BYTES + ZEDI_DIGEST_BYTES {
        return Err(ZediCodecError::Truncated);
    }
    if bytes[..4] != ZEDI_MAGIC {
        return Err(ZediCodecError::BadMagic);
    }
    let version = read_u32_le(bytes, 4)?;
    if version != ZEDI_FORMAT_VERSION {
        return Err(ZediCodecError::UnsupportedVersion(version));
    }

    let body_end = bytes.len() - ZEDI_DIGEST_BYTES;
    let body = &bytes[..body_end];
    let stored_tag = read_digest(bytes, body_end)?;
    let expected_tag = compute_integrity_tag(body);
    if stored_tag != expected_tag {
        return Err(ZediCodecError::DigestMismatch);
    }

    let mut pos = ZEDI_HEADER_BYTES;
    let unit_path = read_lp_str(body, &mut pos)?;
    let abi_tag = read_lp_str(body, &mut pos)?;
    let interface_hash = read_digest_advance(body, &mut pos)?;
    let body_hash = read_digest_advance(body, &mut pos)?;
    let dep_count = read_u32_advance(body, &mut pos)? as usize;
    let mut deps = Vec::with_capacity(dep_count.min(1024));
    for _ in 0..dep_count {
        let unit = read_lp_str(body, &mut pos)?;
        let dep_hash = read_digest_advance(body, &mut pos)?;
        deps.push(ZediDepDigest {
            unit,
            interface_hash: dep_hash,
        });
    }
    let s0_payload = read_lp_bytes(body, &mut pos)?.to_vec();
    if pos != body.len() {
        return Err(ZediCodecError::TrailingBytes(body.len() - pos));
    }

    Ok(ZediSummary {
        unit_path,
        abi_tag,
        interface_hash,
        body_hash,
        deps,
        s0_payload,
        integrity_tag: stored_tag,
    })
}

/// Returns `true` when `next` preserves the exact public `interface_hash` of `prev`,
/// allowing incremental compilation to cut off before recompiling downstream dependents.
pub fn interface_cutoff_unchanged(prev: &ZediSummary, next: &ZediSummary) -> bool {
    prev.interface_hash == next.interface_hash
}

/// Returns `true` when every recorded dependency `(unit, interface_hash)` in `summary`
/// matches the live workspace interface table.
pub fn deps_match_interfaces(
    summary: &ZediSummary,
    live_interfaces: &BTreeMap<String, Digest>,
) -> bool {
    summary
        .deps
        .iter()
        .all(|d| live_interfaces.get(&d.unit) == Some(&d.interface_hash))
}

fn write_lp_bytes(out: &mut Vec<u8>, data: &[u8]) {
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(data);
}

fn read_u32_le(buf: &[u8], offset: usize) -> Result<u32, ZediCodecError> {
    let end = offset
        .checked_add(U32_BYTES)
        .ok_or(ZediCodecError::Truncated)?;
    if end > buf.len() {
        return Err(ZediCodecError::Truncated);
    }
    Ok(u32::from_le_bytes([
        buf[offset],
        buf[offset + 1],
        buf[offset + 2],
        buf[offset + 3],
    ]))
}

fn read_u32_advance(buf: &[u8], pos: &mut usize) -> Result<u32, ZediCodecError> {
    let val = read_u32_le(buf, *pos)?;
    *pos += U32_BYTES;
    Ok(val)
}

fn read_digest(buf: &[u8], offset: usize) -> Result<Digest, ZediCodecError> {
    let end = offset
        .checked_add(ZEDI_DIGEST_BYTES)
        .ok_or(ZediCodecError::Truncated)?;
    if end > buf.len() {
        return Err(ZediCodecError::Truncated);
    }
    let mut raw = [0u8; ZEDI_DIGEST_BYTES];
    raw.copy_from_slice(&buf[offset..end]);
    Ok(Digest(raw))
}

fn read_digest_advance(buf: &[u8], pos: &mut usize) -> Result<Digest, ZediCodecError> {
    let d = read_digest(buf, *pos)?;
    *pos += ZEDI_DIGEST_BYTES;
    Ok(d)
}

fn read_lp_bytes<'a>(buf: &'a [u8], pos: &mut usize) -> Result<&'a [u8], ZediCodecError> {
    let len = read_u32_advance(buf, pos)? as usize;
    let end = pos.checked_add(len).ok_or(ZediCodecError::Truncated)?;
    if end > buf.len() {
        return Err(ZediCodecError::Truncated);
    }
    let slice = &buf[*pos..end];
    *pos = end;
    Ok(slice)
}

fn read_lp_str(buf: &[u8], pos: &mut usize) -> Result<String, ZediCodecError> {
    let bytes = read_lp_bytes(buf, pos)?;
    std::str::from_utf8(bytes)
        .map(str::to_owned)
        .map_err(|_| ZediCodecError::InvalidUtf8)
}
