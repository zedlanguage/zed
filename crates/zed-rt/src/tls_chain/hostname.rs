//! Zero-allocation RFC 6125 DNS SAN, single-label wildcard, and IP SAN hostname
//! verification (`R9-02c/ring2-crypto`).

#![forbid(unsafe_code)]

use std::net::IpAddr;

use crate::tls_chain::TlsChainError;

/// Maximum length of a valid DNS hostname (RFC 1035).
const MAX_DNS_NAME_LEN: usize = 253;
/// Maximum length of a single DNS label (RFC 1035).
const MAX_DNS_LABEL_LEN: usize = 63;

/// Validates one non-wildcard DNS label (`1..=63` ASCII `[A-Za-z0-9-]`, no leading/trailing `-`).
#[inline]
fn is_valid_dns_label(label: &[u8]) -> bool {
    if label.is_empty() || label.len() > MAX_DNS_LABEL_LEN {
        return false;
    }
    if label[0] == b'-' || label[label.len() - 1] == b'-' {
        return false;
    }
    label
        .iter()
        .all(|&b| b.is_ascii_alphanumeric() || b == b'-')
}

/// Validates a non-wildcard DNS hostname and rejects IP literals or all-numeric TLDs.
#[must_use]
pub fn is_valid_dns_hostname(host: &str) -> bool {
    let bytes = host.as_bytes();
    if bytes.is_empty() || bytes.len() > MAX_DNS_NAME_LEN || host.parse::<IpAddr>().is_ok() {
        return false;
    }
    let mut last_label: &[u8] = &[];
    for label in bytes.split(|&b| b == b'.') {
        if !is_valid_dns_label(label) {
            return false;
        }
        last_label = label;
    }
    // Reject all-numeric final labels (prevents IPv4 / decimal-IP confusion with DNS names).
    !last_label.iter().all(u8::is_ascii_digit)
}

/// Zero-allocation RFC 6125 DNS hostname pattern matcher (`O(len)` time, `0 B` heap).
///
/// Enforces:
/// - Exact ASCII case-insensitive matching for non-wildcard patterns;
/// - Leftmost full-label-only wildcard (`*.example.com`) covering at least two trailing
///   domain labels (`*.com` is rejected);
/// - Fail-closed rejection of partial wildcards (`f*.example.com`, `*a.example.com`),
///   multi-label wildcards (`*.*.example.com`), apex matches (`example.com` vs `*.example.com`),
///   multi-level subdomains (`a.b.example.com` vs `*.example.com`), and IP literals.
#[must_use]
pub fn match_dns_pattern(pattern: &str, host: &str) -> bool {
    if !is_valid_dns_hostname(host) {
        return false;
    }
    let pat = pattern.as_bytes();
    if pat.is_empty() || pat.len() > MAX_DNS_NAME_LEN {
        return false;
    }
    if !pat.contains(&b'*') {
        return is_valid_dns_hostname(pattern) && pattern.eq_ignore_ascii_case(host);
    }
    // Wildcard MUST be exclusively a full leftmost label `*.` with >= 2 remaining valid labels.
    let Some(suffix) = pattern.strip_prefix("*.") else {
        return false;
    };
    if suffix.as_bytes().contains(&b'*')
        || !suffix.as_bytes().contains(&b'.')
        || !is_valid_dns_hostname(suffix)
    {
        return false;
    }
    let Some(dot_pos) = host.as_bytes().iter().position(|&b| b == b'.') else {
        return false;
    };
    let host_left = &host.as_bytes()[..dot_pos];
    let host_suffix = &host[dot_pos + 1..];
    is_valid_dns_label(host_left) && host_suffix.eq_ignore_ascii_case(suffix)
}

/// Verifies `expected_host` against a certificate's SANs (and CN only when SANs are absent)
/// per RFC 6125 §6.4, strictly preventing IP-vs-DNS confusion.
pub fn verify_cert_hostname(
    dns_sans: &[String],
    ip_sans: &[IpAddr],
    subject_cn: Option<&str>,
    expected_host: &str,
) -> Result<(), TlsChainError> {
    if expected_host.is_empty() {
        return Err(TlsChainError::HostnameMismatch {
            expected: String::new(),
        });
    }
    if let Ok(ip) = expected_host.parse::<IpAddr>() {
        return if ip_sans.contains(&ip) {
            Ok(())
        } else {
            Err(TlsChainError::HostnameMismatch {
                expected: expected_host.to_owned(),
            })
        };
    }
    if !is_valid_dns_hostname(expected_host) {
        return Err(TlsChainError::HostnameMismatch {
            expected: expected_host.to_owned(),
        });
    }
    if !dns_sans.is_empty() || !ip_sans.is_empty() {
        if dns_sans.iter().any(|p| match_dns_pattern(p, expected_host)) {
            return Ok(());
        }
        return Err(TlsChainError::HostnameMismatch {
            expected: expected_host.to_owned(),
        });
    }
    if subject_cn.is_some_and(|cn| match_dns_pattern(cn, expected_host)) {
        return Ok(());
    }
    Err(TlsChainError::HostnameMismatch {
        expected: expected_host.to_owned(),
    })
}
