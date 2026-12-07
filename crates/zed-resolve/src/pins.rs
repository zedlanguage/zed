//! Canonical `zed.pins` lockfile parser/serializer and framed BLAKE3 dependency
//! byte-tree hashing (`R2-03`).
//!
//! Each line of `zed.pins` has the exact format `<kind> <64-lowercase-hex> <key>\n`
//! separated by single ASCII spaces. Unknown pin kinds are preserved verbatim on
//! round-trip for forward compatibility.

use std::fmt;

use thiserror::Error;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_span::{BytePos, FileId, Span};

/// Structured error returned when parsing a [`PinKind`] token fails.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
#[error("invalid pin kind `{0}`")]
pub struct InvalidPinKind(pub String);

/// Kind tag for a line in `zed.pins`.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PinKind {
    /// Export content address of an imported unit (`unit`).
    Unit,
    /// Export content address of the package's configured prelude unit (`prelude`).
    Prelude,
    /// Whole-package byte tree hash of a dependency (`bytes`).
    Bytes,
    /// Build-time input file content hash (`file`).
    File,
    /// Unknown forward-compatible pin kind preserved verbatim on round-trip.
    Unknown(String),
}

impl PinKind {
    /// Returns the canonical ASCII tag string written in `zed.pins`.
    #[must_use]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Unit => "unit",
            Self::Prelude => "prelude",
            Self::Bytes => "bytes",
            Self::File => "file",
            Self::Unknown(raw) => raw.as_str(),
        }
    }

    /// Parses a pin kind token (preserving unknown alphanumeric tokens verbatim).
    pub fn parse(raw: &str) -> Result<Self, InvalidPinKind> {
        if raw.is_empty()
            || !raw
                .bytes()
                .all(|b| b.is_ascii_alphanumeric() || b == b'_' || b == b'-')
        {
            return Err(InvalidPinKind(raw.to_owned()));
        }
        Ok(match raw {
            "unit" => Self::Unit,
            "prelude" => Self::Prelude,
            "bytes" => Self::Bytes,
            "file" => Self::File,
            other => Self::Unknown(other.to_owned()),
        })
    }
}

impl fmt::Display for PinKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// Single parsed line in a `zed.pins` lockfile.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinEntry {
    /// Pin category (`unit`, `prelude`, `bytes`, `file`, or preserved unknown kind).
    pub kind: PinKind,
    /// 256-bit BLAKE3 content digest.
    pub digest: Digest,
    /// Target key (dotted unit path, package name, or relative file path).
    pub key: String,
    /// One-based line number in `zed.pins` (`0` for programmatically synthesized entries).
    pub line: usize,
    /// Byte span covering this line in `zed.pins`.
    pub span: Span,
}

/// Structured parse error emitted when reading a malformed `zed.pins` file.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PinParseError {
    /// Line did not match `<kind> <64-lowercase-hex> <key>`.
    #[error("zed.pins:{line}: malformed pin line ({detail})")]
    MalformedLine {
        /// One-based line number.
        line: usize,
        /// Byte span covering the malformed line.
        span: Span,
        /// Human-readable reason.
        detail: String,
    },
    /// Digest field was not 64 lowercase hexadecimal ASCII digits.
    #[error("zed.pins:{line}: invalid 64-char lowercase BLAKE3 hex digest `{raw}`")]
    InvalidDigest {
        /// One-based line number.
        line: usize,
        /// Byte span covering the digest token.
        span: Span,
        /// Offending token text.
        raw: String,
    },
    /// Duplicate `(kind, key)` pin entry in `zed.pins`.
    #[error(
        "zed.pins:{second_line}: duplicate `{kind}` pin for `{key}` (first at line {first_line})"
    )]
    DuplicateEntry {
        /// Duplicated pin kind.
        kind: PinKind,
        /// Duplicated pin key.
        key: String,
        /// Line of the first entry.
        first_line: usize,
        /// Line of the duplicate entry.
        second_line: usize,
        /// Span of the duplicate line.
        span: Span,
    },
}

impl PinParseError {
    /// Returns the source span of this parse error.
    #[must_use]
    pub const fn span(&self) -> Span {
        match self {
            Self::MalformedLine { span, .. }
            | Self::InvalidDigest { span, .. }
            | Self::DuplicateEntry { span, .. } => *span,
        }
    }
}

/// Where a stale or tampered pin originated.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum PinSource {
    /// Inline `import foo.bar @hash("...");` annotation in a `.zed` source file.
    InlineImport,
    /// Entry in the `zed.pins` lockfile.
    PinFile,
}

/// Mismatch or tamper finding comparing a pinned digest against actual content.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PinMismatch {
    /// Pin category (`unit`, `prelude`, `bytes`, `file`).
    pub kind: PinKind,
    /// Target key (`"math"`, `"vendor.geo"`, etc.).
    pub key: String,
    /// Expected pinned digest (`None` when strict verification found an unpinned target).
    pub expected: Option<Digest>,
    /// Actual freshly computed BLAKE3 digest.
    pub actual: Digest,
    /// Source span of the pin (or import statement).
    pub span: Span,
    /// Whether this mismatch came from an inline `@hash` or `zed.pins`.
    pub source: PinSource,
}

/// Lookup-only `O(1)` index over a [`PinFile`] (never iterated).
#[derive(Debug)]
pub struct PinIndex<'a> {
    by_key: FastHashMap<(&'a str, &'a str), &'a PinEntry>,
}

impl<'a> PinIndex<'a> {
    /// Looks up an entry by `(kind, key)` in `O(1)` amortized time.
    #[must_use]
    pub fn get(&self, kind: &PinKind, key: &str) -> Option<&'a PinEntry> {
        self.by_key.get(&(kind.as_str(), key)).copied()
    }

    /// Returns `true` if `(kind, key)` is present in the lockfile.
    #[must_use]
    pub fn contains(&self, kind: &PinKind, key: &str) -> bool {
        self.by_key.contains_key(&(kind.as_str(), key))
    }
}

/// Parsed and canonically serializable `zed.pins` lockfile.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct PinFile {
    /// Entries stored in deterministic `(kind, key)` order.
    pub entries: Vec<PinEntry>,
}

impl PinFile {
    /// Creates an empty lockfile.
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Builds a lookup-only `O(1)` index over all entries in `O(n)` time.
    #[must_use]
    pub fn index(&self) -> PinIndex<'_> {
        let mut by_key = FastHashMap::default();
        by_key.reserve(self.entries.len());
        for entry in &self.entries {
            by_key.insert((entry.kind.as_str(), entry.key.as_str()), entry);
        }
        PinIndex { by_key }
    }

    /// Parses a `zed.pins` file in `O(n)` time, rejecting malformed lines,
    /// non-lowercase or invalid hex digests, and duplicate `(kind, key)` entries.
    pub fn parse(file_id: FileId, text: &str) -> Result<Self, Vec<PinParseError>> {
        let lines: Vec<&str> = text.split('\n').collect();
        let total_lines = lines.len();
        let mut entries = Vec::with_capacity(total_lines);
        let mut errors = Vec::new();
        // Lookup-only deduplication index; never iterated.
        let mut seen: FastHashMap<(&str, &str), usize> = FastHashMap::default();
        seen.reserve(total_lines);
        let mut offset = 0usize;

        for (idx, raw_line) in lines.into_iter().enumerate() {
            let line_no = idx + 1;
            let line = raw_line.strip_suffix('\r').unwrap_or(raw_line);
            let line_start = u32::try_from(offset).unwrap_or(u32::MAX);
            let line_end = u32::try_from(offset + line.len()).unwrap_or(u32::MAX);
            let line_span = Span::new(file_id, BytePos(line_start), BytePos(line_end));
            offset = offset.saturating_add(raw_line.len() + 1);

            if line.is_empty() && line_no == total_lines {
                continue;
            }
            parse_pin_line(
                file_id,
                line,
                line_no,
                line_start,
                line_span,
                &mut seen,
                &mut entries,
                &mut errors,
            );
        }

        if errors.is_empty() {
            Ok(Self { entries })
        } else {
            Err(errors)
        }
    }

    /// Looks up an entry by `(kind, key)`.
    #[must_use]
    pub fn get(&self, kind: &PinKind, key: &str) -> Option<&PinEntry> {
        self.entries
            .iter()
            .find(|e| e.kind == *kind && e.key == key)
    }

    /// Inserts or replaces an entry for `(kind, key)`, maintaining canonical order.
    pub fn upsert(&mut self, kind: PinKind, key: String, digest: Digest) {
        if let Some(existing) = self
            .entries
            .iter_mut()
            .find(|e| e.kind == kind && e.key == key)
        {
            existing.digest = digest;
        } else {
            self.entries.push(PinEntry {
                kind,
                digest,
                key,
                line: 0,
                span: Span::synthetic(),
            });
        }
        self.sort_canonical();
    }

    /// Inserts or replaces a batch of `(kind, key, digest)` entries in
    /// `O((N + M) log(N + M))` using a lookup-only index and a single canonical sort.
    pub fn upsert_many<I>(&mut self, updates: I)
    where
        I: IntoIterator<Item = (PinKind, String, Digest)>,
    {
        let mut by_key: FastHashMap<(String, String), usize> = FastHashMap::default();
        by_key.reserve(self.entries.len());
        for (idx, entry) in self.entries.iter().enumerate() {
            by_key.insert((entry.kind.as_str().to_owned(), entry.key.clone()), idx);
        }
        for (kind, key, digest) in updates {
            let lookup = (kind.as_str().to_owned(), key.clone());
            if let Some(&idx) = by_key.get(&lookup) {
                self.entries[idx].digest = digest;
            } else {
                let idx = self.entries.len();
                by_key.insert(lookup, idx);
                self.entries.push(PinEntry {
                    kind,
                    digest,
                    key,
                    line: 0,
                    span: Span::synthetic(),
                });
            }
        }
        self.sort_canonical();
    }

    /// Removes the entry matching `(kind, key)`, returning `true` if removed.
    pub fn remove(&mut self, kind: &PinKind, key: &str) -> bool {
        let before = self.entries.len();
        self.entries.retain(|e| !(e.kind == *kind && e.key == key));
        self.entries.len() != before
    }

    /// Sorts all entries canonically by `(kind, key)`.
    pub fn sort_canonical(&mut self) {
        self.entries.sort_by(|a, b| {
            (a.kind.as_str(), a.key.as_str()).cmp(&(b.kind.as_str(), b.key.as_str()))
        });
    }

    /// Serializes the lockfile canonically with `\n` line endings.
    #[must_use]
    pub fn format_canonical(&self) -> String {
        use std::fmt::Write as _;
        let mut order: Vec<usize> = (0..self.entries.len()).collect();
        let already_sorted = self.entries.windows(2).all(|w| {
            (w[0].kind.as_str(), w[0].key.as_str()) <= (w[1].kind.as_str(), w[1].key.as_str())
        });
        if !already_sorted {
            order.sort_by(|&a, &b| {
                let ea = &self.entries[a];
                let eb = &self.entries[b];
                (ea.kind.as_str(), ea.key.as_str()).cmp(&(eb.kind.as_str(), eb.key.as_str()))
            });
        }
        let mut out = String::with_capacity(order.len().saturating_mul(84));
        for idx in order {
            let entry = &self.entries[idx];
            let _ = writeln!(
                out,
                "{} {} {}",
                entry.kind.as_str(),
                entry.digest,
                entry.key
            );
        }
        out
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "single-line pin parser updates dedup table, entry list, and error list in place"
)]
fn parse_pin_line<'a>(
    file_id: FileId,
    line: &'a str,
    line_no: usize,
    line_start: u32,
    line_span: Span,
    seen: &mut FastHashMap<(&'a str, &'a str), usize>,
    entries: &mut Vec<PinEntry>,
    errors: &mut Vec<PinParseError>,
) {
    if line.is_empty() {
        errors.push(malformed_line_err(
            line_no,
            line_span,
            "blank lines are not permitted in `zed.pins`",
        ));
        return;
    }
    let mut parts = line.split(' ');
    let (Some(kind_raw), Some(hex_raw), Some(key_raw), None) =
        (parts.next(), parts.next(), parts.next(), parts.next())
    else {
        errors.push(malformed_line_err(line_no, line_span, PIN_LINE_FMT_MSG));
        return;
    };
    if kind_raw.is_empty() || hex_raw.is_empty() || key_raw.is_empty() {
        errors.push(malformed_line_err(line_no, line_span, PIN_LINE_FMT_MSG));
        return;
    }
    let kind = match PinKind::parse(kind_raw) {
        Ok(k) => k,
        Err(err) => {
            errors.push(malformed_line_err(line_no, line_span, &err.to_string()));
            return;
        }
    };
    let hex_start = line_start.saturating_add(u32::try_from(kind_raw.len() + 1).unwrap_or(0));
    let hex_end = hex_start.saturating_add(u32::try_from(hex_raw.len()).unwrap_or(0));
    let hex_span = Span::new(file_id, BytePos(hex_start), BytePos(hex_end));
    let Some(digest) = parse_strict_lowercase_hex(hex_raw) else {
        errors.push(PinParseError::InvalidDigest {
            line: line_no,
            span: hex_span,
            raw: hex_raw.to_owned(),
        });
        return;
    };
    if let Some(&first_line) = seen.get(&(kind_raw, key_raw)) {
        errors.push(PinParseError::DuplicateEntry {
            kind,
            key: key_raw.to_owned(),
            first_line,
            second_line: line_no,
            span: line_span,
        });
        return;
    }
    seen.insert((kind_raw, key_raw), line_no);
    entries.push(PinEntry {
        kind,
        digest,
        key: key_raw.to_owned(),
        line: line_no,
        span: line_span,
    });
}

const PIN_LINE_FMT_MSG: &str =
    "expected `<kind> <64-lowercase-hex> <key>` separated by single spaces";

fn malformed_line_err(line: usize, span: Span, detail: &str) -> PinParseError {
    PinParseError::MalformedLine {
        line,
        span,
        detail: detail.to_owned(),
    }
}

/// Validates and parses a strict 64-character lowercase hexadecimal digest.
#[must_use]
pub fn parse_strict_lowercase_hex(raw: &str) -> Option<Digest> {
    if raw.len() != Digest::HEX_LEN
        || !raw
            .bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
    {
        return None;
    }
    Digest::from_hex(raw).ok()
}

/// Entry kind for whole-package dependency byte pinning.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum ByteEntryKind {
    /// Regular file (`0`).
    File,
    /// Symbolic link (`1`, content is link target text).
    Symlink,
}

/// Single file or symlink entry under a dependency package root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackageByteEntry {
    /// Slash-separated relative path from the package root (`"geometry/shapes.zed"`).
    pub rel_path: String,
    /// Regular file or symbolic link.
    pub kind: ByteEntryKind,
    /// File contents or symbolic link target bytes.
    pub content: Vec<u8>,
}

/// Computes the canonical framed BLAKE3-256 byte-tree digest of a dependency package
/// in `O(b + f log f)` time, independent of filesystem traversal order.
#[must_use]
pub fn hash_package_byte_entries(entries: &[PackageByteEntry]) -> Digest {
    let mut order: Vec<usize> = (0..entries.len()).collect();
    order.sort_unstable_by(|&a, &b| {
        entries[a]
            .rel_path
            .as_bytes()
            .cmp(entries[b].rel_path.as_bytes())
            .then_with(|| entries[a].kind.cmp(&entries[b].kind))
            .then_with(|| entries[a].content.cmp(&entries[b].content))
    });

    let mut hasher = Hasher::new(Domain::Source);
    hasher.write_tag(0xB1);
    hasher.write_u64(u64::try_from(order.len()).unwrap_or(u64::MAX));
    for idx in order {
        let entry = &entries[idx];
        let kind_byte = match entry.kind {
            ByteEntryKind::File => 0u8,
            ByteEntryKind::Symlink => 1u8,
        };
        hasher.write_u8(kind_byte);
        hasher.write_str(&entry.rel_path);
        hasher.write_bytes(&entry.content);
    }
    hasher.finish()
}
