//! Parsing helpers for `zed.manifest` fields (`grants`, `options`, `libraries`,
//! dotted unit names, and Zed string literal unescaping).

use std::collections::{BTreeMap, BTreeSet};

use thiserror::Error;
use zed_intern::{SpellingIndex, StringInterner};
use zed_span::Span;
use zed_syntax::decode_string_literal;

use crate::manifest::{
    Capability, CapabilityParseError, GrantEntry, LibraryEntry, MANIFEST_KEYS, ManifestError,
    PackageManifest,
};

/// Structured error returned when validating a dotted unit path (`a.b.c`).
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PathParseError {
    /// Unit path string was empty or whitespace-only.
    #[error("empty unit path")]
    Empty,
    /// One dot-separated segment was not a valid Zed identifier.
    #[error("invalid unit path segment `{segment}` in `{path}`")]
    InvalidSegment {
        /// Rejected segment text.
        segment: String,
        /// Full trimmed path string.
        path: String,
    },
}

/// Structured error returned when parsing a manifest `grants` specification.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum GrantsParseError {
    /// Grant entry lacked a `:` target/capability separator.
    #[error("missing `:` in grant entry `{0}`")]
    MissingColon(String),
    /// Grant entry had an invalid target unit path.
    #[error(transparent)]
    Path(#[from] PathParseError),
    /// Grant entry contained an invalid capability token.
    #[error(transparent)]
    Capability(#[from] CapabilityParseError),
    /// Grant entry listed zero capabilities after `:`.
    #[error("grant entry for `{0}` lists no capabilities")]
    NoCapabilities(String),
}

pub(crate) fn apply_manifest_field(
    manifest: &mut PackageManifest,
    key: &str,
    value: &str,
    span: Span,
    errors: &mut Vec<ManifestError>,
) {
    match key {
        "prelude" => match parse_dotted_name(value) {
            Ok(segs) => manifest.prelude = Some(segs),
            Err(_) => errors.push(ManifestError::InvalidPrelude {
                value: value.to_owned(),
                span,
            }),
        },
        "grants" => match parse_grants_str(value, span) {
            Ok(entries) => manifest.grants = entries,
            Err(err) => errors.push(ManifestError::InvalidGrant {
                detail: err.to_string(),
                span,
            }),
        },
        "compiler" => manifest.compiler = Some(value.to_owned()),
        "version" => manifest.version = Some(value.to_owned()),
        "options" => match parse_options_str(value) {
            Ok(opts) => manifest.options = opts,
            Err(detail) => errors.push(ManifestError::InvalidOption { detail, span }),
        },
        "cprefix" => {
            if is_valid_cprefix(value) {
                manifest.cprefix = Some(value.to_owned());
            } else {
                errors.push(ManifestError::InvalidCprefix {
                    value: value.to_owned(),
                    span,
                });
            }
        }
        "libraries" => match parse_libraries_str(value, span) {
            Ok(libs) => manifest.libraries = libs,
            Err(detail) => errors.push(ManifestError::InvalidLibrary { detail, span }),
        },
        _ => {}
    }
}

/// Parses a `grants = "pkg.a: stdio, foreign(c); pkg.b: fs;"` string.
pub fn parse_grants_str(input: &str, span: Span) -> Result<Vec<GrantEntry>, GrantsParseError> {
    let mut entries = Vec::new();
    for raw_entry in input.split(';') {
        let entry = raw_entry.trim();
        if entry.is_empty() {
            continue;
        }
        let Some((lhs, rhs)) = entry.split_once(':') else {
            return Err(GrantsParseError::MissingColon(entry.to_owned()));
        };
        let target = parse_dotted_name(lhs.trim())?;
        let mut capabilities = BTreeSet::new();
        for cap_tok in rhs.split(',') {
            let cap = Capability::parse(cap_tok)?;
            capabilities.insert(cap);
        }
        if capabilities.is_empty() {
            return Err(GrantsParseError::NoCapabilities(lhs.trim().to_owned()));
        }
        entries.push(GrantEntry {
            target,
            capabilities,
            span,
        });
    }
    Ok(entries)
}

fn parse_options_str(input: &str) -> Result<Vec<String>, String> {
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    if input.trim().is_empty() {
        return Ok(out);
    }
    for part in input.split(',') {
        let name = part.trim();
        if !is_valid_zed_name(name) {
            return Err(format!("invalid build option name `{name}`"));
        }
        if !seen.insert(name.to_owned()) {
            return Err(format!("duplicate build option `{name}`"));
        }
        out.push(name.to_owned());
    }
    Ok(out)
}

fn parse_libraries_str(input: &str, span: Span) -> Result<Vec<LibraryEntry>, String> {
    let mut entries = Vec::new();
    let mut seen_libs = BTreeSet::new();
    for raw_entry in input.split(';') {
        let entry = raw_entry.trim();
        if entry.is_empty() {
            continue;
        }
        let Some((lhs, rhs)) = entry.split_once(':') else {
            return Err(format!("missing `:` in library entry `{entry}`"));
        };
        let lib_name = lhs.trim();
        if !is_valid_zed_name(lib_name) {
            return Err(format!("invalid library name `{lib_name}`"));
        }
        if lib_name == "c" {
            return Err("library name `c` is reserved for the target C runtime".to_owned());
        }
        if !seen_libs.insert(lib_name) {
            return Err(format!("duplicate library `{lib_name}`"));
        }
        let mut targets = BTreeMap::new();
        for pair in rhs.split(',') {
            let pair = pair.trim();
            let Some((tgt, file)) = pair.split_once('=') else {
                return Err(format!("missing `=` in target mapping `{pair}`"));
            };
            let tgt = tgt.trim();
            let file = file.trim();
            if tgt.is_empty() || file.is_empty() {
                return Err(format!("empty target or library file in `{pair}`"));
            }
            if targets.insert(tgt.to_owned(), file.to_owned()).is_some() {
                return Err(format!("duplicate target `{tgt}` for library `{lib_name}`"));
            }
        }
        entries.push(LibraryEntry {
            name: lib_name.to_owned(),
            targets,
            span,
        });
    }
    Ok(entries)
}

/// Validates a dotted unit path string (`geometry.shapes`).
pub fn parse_dotted_name(raw: &str) -> Result<Vec<String>, PathParseError> {
    let trimmed = raw.trim();
    if trimmed.is_empty() {
        return Err(PathParseError::Empty);
    }
    let mut segs = Vec::new();
    for part in trimmed.split('.') {
        if !is_valid_zed_name(part) {
            return Err(PathParseError::InvalidSegment {
                segment: part.to_owned(),
                path: trimmed.to_owned(),
            });
        }
        segs.push(part.to_owned());
    }
    Ok(segs)
}

/// Returns `true` when `s` is a valid Zed identifier segment (`[a-zA-Z_][a-zA-Z0-9_]*`).
#[must_use]
pub fn is_valid_zed_name(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_ascii_alphabetic() || first == '_')
        && chars.all(|c| c.is_ascii_alphanumeric() || c == '_')
}

/// Unquotes and unescapes a lexed Zed string literal token (`"..."` or `"""..."""`),
/// delegating escape and triple-quote dedent decoding to [`zed_syntax::decode_string_literal`].
pub fn unescape_zed_string(raw: &str) -> Result<String, String> {
    let is_triple = raw.len() >= 6 && raw.starts_with("\"\"\"") && raw.ends_with("\"\"\"");
    let is_quoted = raw.len() >= 2 && raw.starts_with('"') && raw.ends_with('"');
    if !is_triple && !is_quoted {
        return Err(format!("malformed string literal `{raw}`"));
    }
    decode_string_literal(raw)
        .ok_or_else(|| "unterminated escape sequence in string literal".to_owned())
}

fn is_valid_cprefix(s: &str) -> bool {
    let mut bytes = s.bytes();
    let Some(first) = bytes.next() else {
        return false;
    };
    first.is_ascii_lowercase() && bytes.all(|b| b.is_ascii_lowercase() || b.is_ascii_digit())
}

pub(crate) fn suggest_manifest_key(query: &str) -> Option<String> {
    let mut interner = StringInterner::new();
    let mut index = SpellingIndex::new();
    for &key in MANIFEST_KEYS {
        let sym = interner.intern(key);
        let _ = index.insert(&interner, sym);
    }
    index
        .suggest_typos(&interner, query, 1)
        .into_iter()
        .next()
        .and_then(|s| interner.resolve(s.sym).map(str::to_owned))
}
