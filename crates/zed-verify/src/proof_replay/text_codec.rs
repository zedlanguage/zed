//! Deterministic canonical text codec for `zed.proof` artifacts and strict
//! `zed.pins` `proof <blake3> <pkg>` pin parsing, formatting, and verification.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use zed_hash::Digest;

use super::codec::proof_artifact_digest;
use super::types::{
    ProofCacheKey, ProofPinLine, ProofSubjectBinding, ReplayError, WitnessBlock, WitnessKind,
    ZedProofArtifact,
};
use super::{
    MAX_KEY_DIGESTS, MAX_PIN_PACKAGE_BYTES, MAX_PROOF_SUBJECTS, MAX_PROOF_WITNESSES,
    MAX_WITNESS_PAYLOAD_BYTES, PROOF_ARTIFACT_TEXT_HEADER,
};

const HEX_LOWER: &[u8; 16] = b"0123456789abcdef";

/// Encodes `artifact` into its deterministic canonical text `zed.proof` format.
#[must_use]
pub fn encode_proof_artifact_text(artifact: &ZedProofArtifact) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{PROOF_ARTIFACT_TEXT_HEADER} kernel={} subjects={} witnesses={}",
        artifact.kernel_version,
        artifact.subjects.len(),
        artifact.witnesses.len()
    );
    for w in &artifact.witnesses {
        let _ = writeln!(
            out,
            "witness {} {} {}",
            w.kind.as_str(),
            w.witness_digest,
            encode_lower_hex(&w.payload)
        );
    }
    for s in &artifact.subjects {
        let _ = writeln!(
            out,
            "subject {} {} {} decides=[{}] interfaces=[{}] -> {}",
            s.subject_digest,
            s.cache_key.obligation_hash,
            s.cache_key.proof_kernel_version,
            join_digests(&s.cache_key.decides_digests),
            join_digests(&s.cache_key.interface_digests),
            s.witness_digest
        );
    }
    out
}

/// Parses a canonical text `zed.proof` artifact losslessly.
///
/// # Errors
/// Returns [`ReplayError::TextParse`] on any malformed header, wrong line count,
/// non-lowercase hex, unknown witness kind, or trailing text.
pub fn decode_proof_artifact_text(text: &str) -> Result<ZedProofArtifact, ReplayError> {
    let mut lines = text.lines().enumerate();
    let Some((_, header)) = lines.next() else {
        return Err(text_err(1, "empty zed.proof artifact"));
    };
    let (kernel_version, expected_subjects, expected_witnesses) = parse_text_header(header)?;
    let body_bytes = text.len().saturating_sub(header.len());
    if expected_witnesses > body_bytes / 64 {
        return Err(text_err(1, "declared witness count exceeds text size"));
    }
    if expected_subjects > body_bytes / 128 {
        return Err(text_err(1, "declared subject count exceeds text size"));
    }
    let mut witnesses = Vec::with_capacity(expected_witnesses);
    for _ in 0..expected_witnesses {
        let Some((idx, line)) = lines.next() else {
            return Err(text_err(
                witnesses.len() + 2,
                "truncated zed.proof witness table",
            ));
        };
        witnesses.push(parse_witness_line(idx + 1, line)?);
    }
    let mut subjects = Vec::with_capacity(expected_subjects);
    for _ in 0..expected_subjects {
        let Some((idx, line)) = lines.next() else {
            return Err(text_err(
                expected_witnesses + subjects.len() + 2,
                "truncated zed.proof subject table",
            ));
        };
        subjects.push(parse_subject_line(idx + 1, line)?);
    }
    if let Some((idx, _)) = lines.next() {
        return Err(text_err(idx + 1, "unexpected trailing line in zed.proof"));
    }
    Ok(ZedProofArtifact {
        kernel_version,
        subjects,
        witnesses,
    })
}

fn parse_text_header(line: &str) -> Result<(u32, usize, usize), ReplayError> {
    let Some(rest) = line.strip_prefix(PROOF_ARTIFACT_TEXT_HEADER) else {
        return Err(text_err(1, "missing `zed.proof v1` header"));
    };
    let parts: Vec<&str> = rest.split_ascii_whitespace().collect();
    if parts.len() != 3 {
        return Err(text_err(
            1,
            "expected `kernel=<v> subjects=<n> witnesses=<m>`",
        ));
    }
    let kernel = parse_kv_u32(parts[0], "kernel=", 1)?;
    let subj = parse_kv_usize(parts[1], "subjects=", MAX_PROOF_SUBJECTS, 1)?;
    let wit = parse_kv_usize(parts[2], "witnesses=", MAX_PROOF_WITNESSES, 1)?;
    Ok((kernel, subj, wit))
}

fn parse_witness_line(line_no: usize, line: &str) -> Result<WitnessBlock, ReplayError> {
    let mut parts = line.split(' ');
    let (Some("witness"), Some(kind_s), Some(dig_s), Some(hex_s), None) = (
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
        parts.next(),
    ) else {
        return Err(text_err(
            line_no,
            "expected `witness <kind> <digest> <hex-payload>`",
        ));
    };
    let Some(kind) = WitnessKind::parse_str(kind_s) else {
        return Err(text_err(
            line_no,
            format!("unknown witness kind `{kind_s}`"),
        ));
    };
    let Some(witness_digest) = parse_lower_digest(dig_s) else {
        return Err(text_err(
            line_no,
            "invalid 64-char lowercase witness digest",
        ));
    };
    let Some(payload) = decode_lower_hex(hex_s, MAX_WITNESS_PAYLOAD_BYTES) else {
        return Err(text_err(
            line_no,
            "invalid or oversized lowercase hex witness payload",
        ));
    };
    Ok(WitnessBlock {
        witness_digest,
        kind,
        payload,
    })
}

fn parse_subject_line(line_no: usize, line: &str) -> Result<ProofSubjectBinding, ReplayError> {
    let parts: Vec<&str> = line.split(' ').collect();
    if parts.len() != 8 || parts[0] != "subject" || parts[6] != "->" {
        return Err(text_err(
            line_no,
            "expected `subject <subj> <obl> <kv> decides=[...] interfaces=[...] -> <wit>`",
        ));
    }
    let Some(subject_digest) = parse_lower_digest(parts[1]) else {
        return Err(text_err(line_no, "invalid subject digest"));
    };
    let Some(obligation_hash) = parse_lower_digest(parts[2]) else {
        return Err(text_err(line_no, "invalid obligation digest"));
    };
    let Ok(proof_kernel_version) = parts[3].parse::<u32>() else {
        return Err(text_err(line_no, "invalid kernel version in subject line"));
    };
    let decides_digests = parse_bracket_digests(parts[4], "decides=", line_no)?;
    let interface_digests = parse_bracket_digests(parts[5], "interfaces=", line_no)?;
    let Some(witness_digest) = parse_lower_digest(parts[7]) else {
        return Err(text_err(line_no, "invalid target witness digest"));
    };
    Ok(ProofSubjectBinding {
        subject_digest,
        cache_key: ProofCacheKey {
            obligation_hash,
            proof_kernel_version,
            decides_digests,
            interface_digests,
        },
        witness_digest,
    })
}

fn parse_bracket_digests(
    token: &str,
    prefix: &str,
    line_no: usize,
) -> Result<Vec<Digest>, ReplayError> {
    let Some(rest) = token.strip_prefix(prefix) else {
        return Err(text_err(line_no, format!("expected `{prefix}[...]`")));
    };
    let Some(inner) = rest.strip_prefix('[').and_then(|s| s.strip_suffix(']')) else {
        return Err(text_err(line_no, format!("unclosed `{prefix}[...]`")));
    };
    if inner.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for item in inner.split(',') {
        if out.len() >= MAX_KEY_DIGESTS {
            return Err(text_err(line_no, "digest list exceeds MAX_KEY_DIGESTS"));
        }
        let Some(d) = parse_lower_digest(item) else {
            return Err(text_err(line_no, "invalid lowercase digest in list"));
        };
        out.push(d);
    }
    Ok(out)
}

/// Formats a canonical `zed.pins` line: `proof <64-lowercase-hex> <pkg>`.
///
/// # Errors
/// Returns [`ReplayError::InvalidPinFormat`] if `package` is empty, exceeds
/// [`MAX_PIN_PACKAGE_BYTES`], or contains whitespace / non-ASCII control chars.
pub fn format_proof_pin(digest: Digest, package: &str) -> Result<String, ReplayError> {
    validate_package_name(package)?;
    Ok(format!("proof {digest} {package}"))
}

/// Parses a single `zed.pins` `proof <64-lowercase-hex> <pkg>` line strictly.
///
/// # Errors
/// Returns [`ReplayError::InvalidPinFormat`] on malformed kind, non-lowercase
/// digest, wrong token count, or invalid package identifier.
pub fn parse_proof_pin(line: &str) -> Result<ProofPinLine, ReplayError> {
    let trimmed = line.strip_suffix('\n').unwrap_or(line);
    let mut parts = trimmed.split(' ');
    let (Some("proof"), Some(dig_s), Some(pkg), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        return Err(ReplayError::InvalidPinFormat {
            detail: "expected `proof <64-lowercase-hex> <pkg>`".to_owned(),
        });
    };
    let Some(digest) = parse_lower_digest(dig_s) else {
        return Err(ReplayError::InvalidPinFormat {
            detail: "pin digest must be 64 lowercase hex characters".to_owned(),
        });
    };
    validate_package_name(pkg)?;
    Ok(ProofPinLine {
        digest,
        package: pkg.to_owned(),
    })
}

/// Verifies that `artifact`'s canonical BLAKE3 digest matches `pin_line`
/// (`proof <blake3> <pkg>`).
///
/// # Errors
/// Returns [`ReplayError::InvalidPinFormat`] or [`ReplayError::PinMismatch`].
pub fn verify_proof_pin(
    artifact: &ZedProofArtifact,
    pin_line: &str,
) -> Result<ProofPinLine, ReplayError> {
    let parsed = parse_proof_pin(pin_line)?;
    let actual = proof_artifact_digest(artifact);
    if actual != parsed.digest {
        return Err(ReplayError::PinMismatch {
            package: parsed.package,
            expected: parsed.digest,
            found: actual,
        });
    }
    Ok(parsed)
}

fn validate_package_name(pkg: &str) -> Result<(), ReplayError> {
    if pkg.is_empty()
        || pkg.len() > MAX_PIN_PACKAGE_BYTES
        || !pkg
            .bytes()
            .all(|b| b.is_ascii_graphic() && !b.is_ascii_whitespace())
    {
        return Err(ReplayError::InvalidPinFormat {
            detail: "package name must be 1..=256 printable non-whitespace ASCII bytes".to_owned(),
        });
    }
    Ok(())
}

fn parse_lower_digest(s: &str) -> Option<Digest> {
    if s.len() != Digest::HEX_LEN || !s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f')) {
        return None;
    }
    Digest::from_hex(s).ok()
}

fn encode_lower_hex(bytes: &[u8]) -> String {
    let mut out = String::with_capacity(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX_LOWER[usize::from(b >> 4)] as char);
        out.push(HEX_LOWER[usize::from(b & 0x0f)] as char);
    }
    out
}

fn decode_lower_hex(hex: &str, max_bytes: usize) -> Option<Vec<u8>> {
    let raw = hex.as_bytes();
    let (pairs, rem) = raw.as_chunks::<2>();
    if !rem.is_empty() || pairs.len() > max_bytes {
        return None;
    }
    let mut out = Vec::with_capacity(pairs.len());
    for pair in pairs {
        let hi = lower_nibble(pair[0])?;
        let lo = lower_nibble(pair[1])?;
        out.push((hi << 4) | lo);
    }
    Some(out)
}

const fn lower_nibble(b: u8) -> Option<u8> {
    match b {
        b'0'..=b'9' => Some(b - b'0'),
        b'a'..=b'f' => Some(b - b'a' + 10),
        _ => None,
    }
}

fn join_digests(digests: &[Digest]) -> String {
    let mut out = String::new();
    for (idx, d) in digests.iter().enumerate() {
        if idx > 0 {
            out.push(',');
        }
        let _ = write!(out, "{d}");
    }
    out
}

fn parse_kv_u32(tok: &str, key: &str, line: usize) -> Result<u32, ReplayError> {
    let Some(val) = tok.strip_prefix(key) else {
        return Err(text_err(line, format!("expected `{key}<u32>`")));
    };
    let Ok(parsed) = val.parse::<u32>() else {
        return Err(text_err(line, format!("invalid u32 for `{key}`")));
    };
    Ok(parsed)
}

fn parse_kv_usize(tok: &str, key: &str, max: usize, line: usize) -> Result<usize, ReplayError> {
    let Some(val) = tok.strip_prefix(key) else {
        return Err(text_err(line, format!("expected `{key}<usize>`")));
    };
    let Ok(parsed) = val.parse::<usize>() else {
        return Err(text_err(line, format!("invalid count for `{key}`")));
    };
    if parsed > max {
        return Err(text_err(line, format!("`{key}` exceeds ceiling {max}")));
    }
    Ok(parsed)
}

fn text_err(line: usize, detail: impl Into<String>) -> ReplayError {
    ReplayError::TextParse {
        line,
        detail: detail.into(),
    }
}
