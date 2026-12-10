//! Error types, construction helpers, and source/content-hash verification for
//! [`PreludeInterface`] (`R2-04` `prelude-load`).

use thiserror::Error;
use zed_hash::{Digest, Domain, FastHashMap, Hasher};
use zed_intern::{StringInterner, SymId};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId};

use crate::prelude_interface::{PreludeDeclInterface, PreludeDeclKind, PreludeInterface};
use crate::prelude_load::{EMBEDDED_PRELUDE_UNITS, LoadedPrelude, compute_prelude_bundle_hash};
use crate::prelude_scan::visit_code_ident_tokens;

/// Fail-closed validation and binary decoding errors for [`PreludeInterface`].
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PreludeInterfaceError {
    /// Binary stream lacked the `ZEDPREL1` magic header.
    #[error("invalid prelude interface magic header")]
    InvalidMagic,
    /// Binary stream declared an unsupported format version.
    #[error("unsupported prelude interface version {found} (expected {expected})")]
    UnsupportedVersion {
        /// Version encoded in the input bytes.
        found: u32,
        /// Supported format version.
        expected: u32,
    },
    /// Input stream ended before a framed field completed.
    #[error("unexpected EOF at byte offset {offset} (needed {needed} bytes)")]
    UnexpectedEof {
        /// Byte offset where truncation was detected.
        offset: usize,
        /// Byte count required to complete the field.
        needed: usize,
    },
    /// Embedded string payload was not valid UTF-8.
    #[error("invalid UTF-8 string at byte offset {offset}")]
    InvalidUtf8 {
        /// Byte offset of the invalid string payload.
        offset: usize,
    },
    /// Enum or boolean tag byte fell outside valid canonical values.
    #[error("invalid binary tag {tag} for `{kind}`")]
    InvalidTag {
        /// Name of the tagged field.
        kind: &'static str,
        /// Offending byte value.
        tag: u8,
    },
    /// Extra unconsumed bytes appeared between payload end and integrity digest.
    #[error("trailing bytes in prelude interface payload ({remaining} byte(s))")]
    TrailingBytes {
        /// Count of unexpected trailing payload bytes.
        remaining: usize,
    },
    /// Trailing BLAKE3-256 integrity tag did not match the frame payload.
    #[error("prelude interface integrity mismatch: expected {expected}, computed {actual}")]
    IntegrityMismatch {
        /// Digest embedded at the end of the binary frame.
        expected: Digest,
        /// Digest recomputed from the payload bytes.
        actual: Digest,
    },
    /// A supposedly strictly sorted table contained unsorted or duplicate entries.
    #[error("unsorted or duplicate entries in `{table}` table")]
    UnsortedTable {
        /// Name of the offending table.
        table: &'static str,
    },
    /// A declaration referenced an out-of-range unit or dependency index.
    #[error("out-of-range `{kind}` index {index} (limit {limit})")]
    InvalidIndex {
        /// Index field name.
        kind: &'static str,
        /// Offending index value.
        index: u32,
        /// Exclusive valid upper bound.
        limit: usize,
    },
    /// A declaration carried an inverted or out-of-bounds UTF-8 byte span.
    #[error("invalid source span {start}..{end} for declaration #{decl_idx}")]
    InvalidSpan {
        /// Zero-based declaration index.
        decl_idx: usize,
        /// Span start offset.
        start: u32,
        /// Span end offset.
        end: u32,
    },
    /// Live prelude unit count differed from the precompiled interface.
    #[error("prelude unit count mismatch: expected {expected}, interface has {actual}")]
    UnitCountMismatch {
        /// Expected unit count from live sources.
        expected: usize,
        /// Unit count stored in the interface.
        actual: usize,
    },
    /// Unit path or dotted name did not match live prelude sources.
    #[error("prelude unit path mismatch: expected `{expected}`, interface has `{actual}`")]
    UnitPathMismatch {
        /// Expected dotted unit name.
        expected: String,
        /// Dotted name stored in the interface.
        actual: String,
    },
    /// Live prelude unit source text differed from the hashed interface snapshot.
    #[error("prelude source digest mismatch for `{dotted}`: expected {expected}, got {actual}")]
    SourceHashMismatch {
        /// Dotted name of the modified unit.
        dotted: String,
        /// Digest stored in the interface.
        expected: Digest,
        /// Digest computed from live source text.
        actual: Digest,
    },
    /// Bundle-level content digest failed verification against live sources.
    #[error("prelude bundle content hash mismatch: expected {expected}, interface has {actual}")]
    ContentHashMismatch {
        /// Recomputed bundle digest.
        expected: Digest,
        /// Digest stored in the interface.
        actual: Digest,
    },
}

/// Verifies `iface` against [`EMBEDDED_PRELUDE_UNITS`] without re-parsing any AST.
pub(crate) fn verify_against_embedded_units(
    iface: &PreludeInterface,
) -> Result<(), PreludeInterfaceError> {
    let specs: Vec<(&[&str], &str, &str)> = EMBEDDED_PRELUDE_UNITS
        .iter()
        .map(|u| (u.path, u.dotted, u.source))
        .collect();
    verify_against_unit_sources(iface, &specs)
}

/// Verifies `iface` against explicit `(path, dotted, source)` prelude unit tuples
/// without re-parsing any AST.
pub(crate) fn verify_against_unit_sources(
    iface: &PreludeInterface,
    specs: &[(&[&str], &str, &str)],
) -> Result<(), PreludeInterfaceError> {
    let units = iface.units();
    if units.len() != specs.len() {
        return Err(PreludeInterfaceError::UnitCountMismatch {
            expected: specs.len(),
            actual: units.len(),
        });
    }
    let mut bundle_entries: Vec<(&str, &str, Digest)> = Vec::with_capacity(specs.len());
    for (unit, &(path, dotted, source)) in units.iter().zip(specs.iter()) {
        let path_ok = unit.path.len() == path.len()
            && unit.path.iter().zip(path.iter()).all(|(a, &b)| a == b);
        if unit.dotted != dotted || !path_ok {
            return Err(PreludeInterfaceError::UnitPathMismatch {
                expected: dotted.to_owned(),
                actual: unit.dotted.clone(),
            });
        }
        let actual_src = Hasher::hash_str(Domain::Source, source);
        if unit.source_hash != actual_src {
            return Err(PreludeInterfaceError::SourceHashMismatch {
                dotted: dotted.to_owned(),
                expected: unit.source_hash,
                actual: actual_src,
            });
        }
        bundle_entries.push((dotted, source, unit.export_address));
    }
    validate_decl_spans(iface.decls(), specs)?;
    let expected_bundle = compute_prelude_bundle_hash(&bundle_entries);
    if iface.content_hash() != expected_bundle {
        return Err(PreludeInterfaceError::ContentHashMismatch {
            expected: expected_bundle,
            actual: iface.content_hash(),
        });
    }
    Ok(())
}

fn validate_decl_spans(
    decls: &[PreludeDeclInterface],
    specs: &[(&[&str], &str, &str)],
) -> Result<(), PreludeInterfaceError> {
    for (idx, decl) in decls.iter().enumerate() {
        let src = specs
            .get(usize::from(decl.unit_idx))
            .map(|s| s.2)
            .ok_or_else(|| PreludeInterfaceError::InvalidIndex {
                kind: "unit_idx",
                index: u32::from(decl.unit_idx),
                limit: specs.len(),
            })?;
        let start = decl.span_start as usize;
        let end = decl.span_end as usize;
        if start > end
            || end > src.len()
            || !src.is_char_boundary(start)
            || !src.is_char_boundary(end)
        {
            return Err(PreludeInterfaceError::InvalidSpan {
                decl_idx: idx,
                start: decl.span_start,
                end: decl.span_end,
            });
        }
    }
    Ok(())
}

pub(crate) fn resolve_sorted_names(syms: &[SymId], interner: &StringInterner) -> Vec<String> {
    let mut out: Vec<String> = syms
        .iter()
        .map(|&s| interner.resolve_or_empty(s).to_owned())
        .collect();
    out.sort();
    out.dedup();
    out
}

pub(crate) fn decl_identities(
    arena: &AstArena,
    raw_id: DeclId,
) -> Vec<(SymId, PreludeDeclKind, bool)> {
    let mut id = raw_id;
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    match arena.decl(id) {
        Some(
            Decl::Function { local, name, .. }
            | Decl::Method { local, name, .. }
            | Decl::Signature { local, name, .. },
        ) => vec![(*name, PreludeDeclKind::Value, *local)],
        Some(Decl::Bind { local, targets, .. }) => targets
            .iter()
            .filter_map(|t| match *t {
                BindTarget::Name(sym) => Some((sym, PreludeDeclKind::Value, *local)),
                BindTarget::Wild => None,
            })
            .collect(),
        Some(Decl::Struct { local, name, .. }) => vec![(*name, PreludeDeclKind::Struct, *local)],
        Some(Decl::TypeAlias { local, name, .. }) => {
            vec![(*name, PreludeDeclKind::TypeAlias, *local)]
        }
        _ => Vec::new(),
    }
}

pub(crate) fn populate_decl_deps(loaded: &LoadedPrelude, decls: &mut [PreludeDeclInterface]) {
    let mut by_name: FastHashMap<String, Vec<u32>> = FastHashMap::default();
    by_name.reserve(decls.len());
    for (idx, decl) in decls.iter().enumerate() {
        if let Ok(id) = u32::try_from(idx) {
            by_name.entry(decl.name.clone()).or_default().push(id);
        }
    }
    for (idx, decl) in decls.iter_mut().enumerate() {
        let Some(unit) = loaded.units.get(usize::from(decl.unit_idx)) else {
            continue;
        };
        let slice = unit
            .source
            .get(decl.span_start as usize..decl.span_end as usize)
            .unwrap_or("");
        let self_id = u32::try_from(idx).unwrap_or(u32::MAX);
        let mut deps = Vec::new();
        visit_code_ident_tokens(slice, |tok, _, _| {
            if let Some(targets) = by_name.get(tok) {
                for &t in targets {
                    if t != self_id {
                        deps.push(t);
                    }
                }
            }
        });
        deps.sort_unstable();
        deps.dedup();
        decl.deps = deps;
    }
}
