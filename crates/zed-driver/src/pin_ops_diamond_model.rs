//! Validated types, purity classification, zero-allocation `O(1)` lookup index,
//! and typed fail-closed error model for hash-scoped diamond `zed.pins`.

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fmt;
use std::path::Path;

use thiserror::Error;
use zed_hash::{Digest, FastHashMap};
use zed_resolve::{PackageByteEntry, PinFile, PinKind, PinParseError, hash_package_byte_entries};

use crate::pin_ops::compute_package_bytes_digest;

/// Exact lowercase hexadecimal prefix length required in `<pkg>@<hash8>` keys.
pub const HASH_QUALIFIER_LEN: usize = 8;

/// Validated `<pkg>@<hash8>` hash-scoped dependency pin key.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct HashScopedPinKey {
    package: String,
    hash8: String,
}

impl HashScopedPinKey {
    /// Parses and validates a `<pkg>@<hash8>` pin key at the boundary.
    pub fn parse(raw: &str) -> Result<Self, DiamondPinError> {
        let Some((pkg, hash8)) = raw.split_once('@') else {
            return Err(invalid_qual(raw, "missing `@<hash8>` qualifier"));
        };
        if hash8.contains('@') {
            return Err(invalid_qual(raw, "multiple `@` separators not permitted"));
        }
        validate_package_name(pkg, raw)?;
        validate_hash8(hash8, raw)?;
        Ok(Self {
            package: pkg.to_owned(),
            hash8: hash8.to_owned(),
        })
    }

    /// Constructs a canonical `<pkg>@<hash8>` key from a package name and full digest.
    pub fn from_package_and_digest(package: &str, digest: Digest) -> Result<Self, DiamondPinError> {
        validate_package_name(package, package)?;
        Ok(Self {
            package: package.to_owned(),
            hash8: digest_prefix8(digest),
        })
    }

    /// Returns the base dotted package name without `@<hash8>`.
    #[inline]
    #[must_use]
    pub fn package(&self) -> &str {
        &self.package
    }

    /// Returns the validated 8-character lowercase hex digest prefix.
    #[inline]
    #[must_use]
    pub fn hash8(&self) -> &str {
        &self.hash8
    }

    /// Formats the canonical `<pkg>@<hash8>` lockfile key.
    #[must_use]
    pub fn canonical_key(&self) -> String {
        format!("{}@{}", self.package, self.hash8)
    }

    /// Zero-allocation `O(1)` check that `self.hash8` matches the leading 8 hex digits of `digest`.
    #[inline]
    #[must_use]
    pub fn matches_digest(&self, digest: Digest) -> bool {
        let (bytes, hb) = (digest.as_bytes(), self.hash8.as_bytes());
        if hb.len() != HASH_QUALIFIER_LEN {
            return false;
        }
        const HEX: &[u8; 16] = b"0123456789abcdef";
        (0..4).all(|i| {
            let b = bytes[i];
            hb[i * 2] == HEX[usize::from(b >> 4)] && hb[i * 2 + 1] == HEX[usize::from(b & 0x0f)]
        })
    }
}

impl fmt::Display for HashScopedPinKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}@{}", self.package, self.hash8)
    }
}

/// Purity classification of a transitive dependency node.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DepPurity {
    /// Strictly pure package (`PortCaps = []`, zero C-FFI libraries or ambient ports/stores).
    Pure,
    /// Package requires ambient capabilities or C-FFI libraries (forbids diamond coexistence).
    AmbientCapabilities {
        /// Non-pure capability grant names (`foreign(c)`, `store(...)`, `port(...)`).
        grants: Vec<String>,
        /// Whether the package declares C-FFI `libraries` symbols.
        has_ffi_libraries: bool,
    },
}

impl DepPurity {
    /// Returns `true` iff this dependency is strictly pure and eligible for diamond coexistence.
    #[inline]
    #[must_use]
    pub const fn is_pure(&self) -> bool {
        matches!(self, Self::Pure)
    }

    pub(crate) fn merge(&mut self, other: &Self) {
        match (self, other) {
            (
                Self::AmbientCapabilities {
                    grants,
                    has_ffi_libraries,
                },
                Self::AmbientCapabilities {
                    grants: og,
                    has_ffi_libraries: of,
                },
            ) => {
                for g in og {
                    if !grants.contains(g) {
                        grants.push(g.clone());
                    }
                }
                grants.sort();
                *has_ffi_libraries |= *of;
            }
            (slot @ Self::Pure, Self::AmbientCapabilities { .. }) => *slot = other.clone(),
            (_, Self::Pure) => {}
        }
    }

    pub(crate) fn capability_labels(&self) -> Vec<String> {
        match self {
            Self::Pure => Vec::new(),
            Self::AmbientCapabilities {
                grants,
                has_ffi_libraries,
            } => {
                let mut labels = grants.clone();
                if *has_ffi_libraries {
                    labels.push("ffi:libraries".to_owned());
                }
                if labels.is_empty() {
                    labels.push("ambient".to_owned());
                }
                labels.sort();
                labels.dedup();
                labels
            }
        }
    }
}

/// Transitive dependency node supplied to diamond pin emission or verification.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiamondDepSpec {
    /// Logical dotted package name (`"foo"` or `"vendor.util"`).
    pub package: String,
    /// Framed BLAKE3-256 package byte-tree digest.
    pub digest: Digest,
    /// Purity / ambient-capability classification.
    pub purity: DepPurity,
}

impl DiamondDepSpec {
    /// Computes the framed BLAKE3-256 digest from in-memory package entries.
    #[must_use]
    pub fn from_entries(
        package: impl Into<String>,
        entries: &[PackageByteEntry],
        purity: DepPurity,
    ) -> Self {
        Self {
            package: package.into(),
            digest: hash_package_byte_entries(entries),
            purity,
        }
    }

    /// Computes the framed BLAKE3-256 digest from an on-disk dependency root directory.
    pub fn from_dir(
        package: impl Into<String>,
        root: &Path,
        purity: DepPurity,
    ) -> Result<Self, DiamondPinError> {
        let digest =
            compute_package_bytes_digest(root).map_err(|e| DiamondPinError::Io(e.to_string()))?;
        Ok(Self {
            package: package.into(),
            digest,
            purity,
        })
    }
}

/// Single verified dependency entry in a resolved diamond lockfile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResolvedDiamondPin {
    /// Validated `<pkg>@<hash8>` hash-scoped key.
    pub scoped_key: HashScopedPinKey,
    /// Verified full 256-bit BLAKE3 byte-tree digest.
    pub digest: Digest,
    /// Canonical lockfile key matched (`<pkg>@<hash8>` or unscoped `<pkg>`).
    pub matched_lockfile_key: String,
    /// Whether this package has `>= 2` coexisting pure versions in the diamond graph.
    pub is_coexisting_diamond: bool,
}

/// Complete deterministic resolution result across all transitive dependencies.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DiamondPinResolution {
    /// Canonically sorted verified dependency pins.
    pub resolved: Vec<ResolvedDiamondPin>,
    /// Packages with `>= 2` coexisting pure hash-scoped versions.
    pub coexisting_packages: BTreeMap<String, Vec<String>>,
}

/// Fail-closed typed error enum for hash-scoped `zed.pins` and diamond resolution.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum DiamondPinError {
    /// Underlying `zed.pins` syntax, duplicate-entry, or digest parse failure.
    #[error("zed.pins parse failed with {} error(s)", .0.len())]
    PinParse(Vec<PinParseError>),
    /// Malformed, truncated, uppercase, or invalid `@<hash8>` key qualifier.
    #[error("invalid hash-scoped pin key `{key}`: {detail}")]
    InvalidHashQualifier {
        /// Offending lockfile key.
        key: String,
        /// Concise validation reason.
        detail: &'static str,
    },
    /// `<pkg>@<hash8>` qualifier disagrees with the leading 8 hex digits of the pinned digest.
    #[error("hash qualifier mismatch for `{key}`: `{actual_prefix}` != `{expected_prefix}`")]
    QualifierDigestMismatch {
        /// Offending lockfile key.
        key: String,
        /// Expected 8-hex digest prefix.
        expected_prefix: String,
        /// Observed 8-hex qualifier prefix.
        actual_prefix: String,
    },
    /// Computed dependency byte-tree digest disagrees with the pinned `zed.pins` digest.
    #[error("digest mismatch for `{key}`: expected {expected}, actual {actual}")]
    DigestMismatch {
        /// Scoped or unscoped lockfile key.
        key: String,
        /// Expected pinned digest.
        expected: Digest,
        /// Actual computed digest.
        actual: Digest,
    },
    /// Required transitive dependency has no matching `bytes` entry in `zed.pins`.
    #[error("unpinned transitive dependency `{key}`")]
    UnpinnedDependency {
        /// Missing `<pkg>@<hash8>` key.
        key: String,
    },
    /// Non-pure or C-FFI diamond conflict preventing dual-version coexistence.
    #[error("ambient-capability diamond conflict for `{package}`: [{}] ({})", versions.join(", "), capabilities.join(", "))]
    AmbientCapabilityDiamondConflict {
        /// Conflicting logical package name.
        package: String,
        /// Sorted conflicting `<pkg>@<hash8>` keys.
        versions: Vec<String>,
        /// Sorted ambient capabilities or FFI markers blocking coexistence.
        capabilities: Vec<String>,
    },
    /// Filesystem I/O failure while hashing dependency directories.
    #[error("diamond pin I/O error: {0}")]
    Io(String),
}

/// Lookup-only `O(1)` zero-allocation index over validated `bytes` pins in `zed.pins`.
#[derive(Clone, Debug, Default)]
pub struct DiamondPinIndex {
    bytes_by_key: FastHashMap<String, Digest>,
}

impl DiamondPinIndex {
    /// Builds an `O(1)` lookup index from a validated [`PinFile`] in `O(N)` time.
    #[must_use]
    pub fn from_pin_file(pf: &PinFile) -> Self {
        let mut bytes_by_key = FastHashMap::default();
        bytes_by_key.reserve(pf.entries.len());
        for entry in &pf.entries {
            if entry.kind == PinKind::Bytes {
                bytes_by_key.insert(entry.key.clone(), entry.digest);
            }
        }
        Self { bytes_by_key }
    }

    /// Returns the count of indexed `bytes` entries.
    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.bytes_by_key.len()
    }

    /// Returns `true` when zero `bytes` entries are indexed.
    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bytes_by_key.is_empty()
    }

    /// Zero-allocation `O(1)` lookup of a `bytes` digest by canonical key.
    #[inline]
    #[must_use]
    pub fn lookup_bytes(&self, canonical_key: &str) -> Option<Digest> {
        self.bytes_by_key.get(canonical_key).copied()
    }

    /// Zero-allocation `O(1)` verification comparing `actual` against the pinned digest.
    #[inline]
    #[must_use]
    pub fn verify_digest_fast(&self, canonical_key: &str, actual: Digest) -> bool {
        self.bytes_by_key.get(canonical_key) == Some(&actual)
    }
}

pub(crate) fn invalid_qual(key: &str, detail: &'static str) -> DiamondPinError {
    DiamondPinError::InvalidHashQualifier {
        key: key.to_owned(),
        detail,
    }
}

pub(crate) fn validate_package_name(pkg: &str, full_key: &str) -> Result<(), DiamondPinError> {
    let ok = !pkg.is_empty()
        && pkg.split('.').all(|seg| {
            !seg.is_empty()
                && seg
                    .bytes()
                    .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        });
    if ok {
        Ok(())
    } else {
        Err(invalid_qual(
            full_key,
            "package name must use non-empty ASCII segments",
        ))
    }
}

fn validate_hash8(hash8: &str, full_key: &str) -> Result<(), DiamondPinError> {
    let ok = hash8.len() == HASH_QUALIFIER_LEN
        && hash8
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b));
    if ok {
        Ok(())
    } else {
        Err(invalid_qual(
            full_key,
            "qualifier after `@` must be 8 lowercase hex chars",
        ))
    }
}

pub(crate) fn digest_prefix8(digest: Digest) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(HASH_QUALIFIER_LEN);
    for &byte in &digest.as_bytes()[..4] {
        out.push(HEX[usize::from(byte >> 4)] as char);
        out.push(HEX[usize::from(byte & 0x0f)] as char);
    }
    out
}
