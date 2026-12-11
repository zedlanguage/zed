//! Structured [`DiagDoc`] builders for `R2-03` multi-unit loading, manifests,
//! canonical import cycles, capability grant violations, and `@hash`/`zed.pins`
//! verification errors — each carrying verified surface [`RepairOption`]s.

use zed_diag::{DiagBag, DiagDoc, RepairOption, RepairSafety};
use zed_intern::{Interner, SpellingIndex, StringInterner};
use zed_resolve::{
    GrantViolation, ImportCycleReport, ManifestError, PackageManifest, PinMismatch, PinParseError,
    PinSource,
};
use zed_span::{BytePos, FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, Expr, ExprId, InitTarget, Stmt};

use crate::workspace_fs::{find_ident_offset, is_ident_byte, push_valid_edit};

/// Converts a [`ManifestError`] into a structured [`DiagDoc`] with repair hints.
#[must_use]
pub fn manifest_error_to_doc(err: &ManifestError) -> DiagDoc {
    match err {
        ManifestError::Syntax { message, span } => {
            DiagDoc::error("E_MANIFEST_SYNTAX", *span, message.clone())
        }
        ManifestError::NonBindDecl { span } => DiagDoc::error(
            "E_MANIFEST_DECL",
            *span,
            "`zed.manifest` may contain only string literal bindings (`key = \"value\";`)",
        ),
        ManifestError::UnknownKey {
            key,
            span,
            suggestion,
        } => {
            let mut doc = DiagDoc::error(
                "E_MANIFEST_KEY",
                *span,
                format!("unknown manifest key `{key}`"),
            );
            if let Some(sug) = suggestion {
                doc.notes.push(format!("did you mean `{sug}`?"));
            }
            doc
        }
        ManifestError::DuplicateKey { key, first, second } => DiagDoc::error(
            "E_MANIFEST_DUP",
            *second,
            format!("duplicate manifest key `{key}`"),
        )
        .with_secondary_label(*first, format!("`{key}` first bound here")),
        ManifestError::NonStringLiteral { key, span } => DiagDoc::error(
            "E_MANIFEST_TYPE",
            *span,
            format!("manifest key `{key}` must be bound to a string literal"),
        ),
        ManifestError::InvalidGrant { detail, span } => DiagDoc::error(
            "E_MANIFEST_GRANTS",
            *span,
            format!("invalid `grants` entry: {detail}"),
        ),
        ManifestError::InvalidPrelude { value, span } => DiagDoc::error(
            "E_MANIFEST_PRELUDE",
            *span,
            format!("invalid `prelude` unit path `{value}`"),
        ),
        ManifestError::InvalidOption { detail, span } => DiagDoc::error(
            "E_MANIFEST_OPTIONS",
            *span,
            format!("invalid `options` entry: {detail}"),
        ),
        ManifestError::InvalidCprefix { value, span } => DiagDoc::error(
            "E_MANIFEST_CPREFIX",
            *span,
            format!("invalid `cprefix` `{value}`; expected lowercase `[a-z][a-z0-9]*`"),
        ),
        ManifestError::InvalidLibrary { detail, span } => DiagDoc::error(
            "E_MANIFEST_LIBS",
            *span,
            format!("invalid `libraries` entry: {detail}"),
        ),
    }
}

/// Builds a [`DiagDoc`] when an `import` appears with no `zed.manifest` package root.
#[must_use]
pub fn missing_manifest_doc(dotted_import: &str, span: Span) -> DiagDoc {
    let mut doc = DiagDoc::error(
        "E_UNIT_NO_MANIFEST",
        span,
        format!(
            "cannot resolve `import {dotted_import}` without a `zed.manifest` at the package root"
        ),
    );
    doc.notes.push(
        "create a `zed.manifest` file in the package root directory to enable multi-unit imports"
            .to_owned(),
    );
    doc
}

/// Builds a [`DiagDoc`] when an imported unit file cannot be found on disk,
/// attaching deterministic spelling repairs from available package units.
#[must_use]
pub fn missing_unit_file_doc(
    dotted_import: &str,
    expected_path: &str,
    span: Span,
    available_units: &[String],
) -> DiagDoc {
    let mut doc = DiagDoc::error(
        "E_RES_UNKNOWN_UNIT",
        span,
        format!("unknown imported unit `{dotted_import}` (expected file `{expected_path}`)"),
    );
    if !available_units.is_empty() {
        let mut tmp = StringInterner::new();
        let mut idx = SpellingIndex::new();
        for unit_name in available_units {
            let sym = tmp.intern(unit_name);
            let _ = idx.insert(&tmp, sym);
        }
        for sug in idx.suggest_typos(&tmp, dotted_import, 3) {
            if let Some(name) = tmp.resolve(sug.sym) {
                doc.notes.push(format!("did you mean `{name}`?"));
                if !span.is_synthetic() {
                    doc.repairs.push(RepairOption::single(
                        span,
                        format!("import {name};"),
                        format!("replace with `import {name};`"),
                    ));
                }
            }
        }
    }
    doc
}

/// Converts a canonical [`ImportCycleReport`] into a structured [`DiagDoc`] with
/// primary + secondary labels for every import edge along the shortest cycle.
#[must_use]
pub fn import_cycle_to_doc(report: &ImportCycleReport, interner: &Interner) -> DiagDoc {
    let chain = report.format_chain(interner);
    let primary_span = report
        .edge_spans
        .first()
        .copied()
        .unwrap_or_else(Span::synthetic);
    let headline = if report.is_self_import {
        format!("unit imports itself: {chain}")
    } else {
        format!("cyclic unit imports (shortest cycle): {chain}")
    };
    let mut doc = DiagDoc::error("E_RES_CYCLE", primary_span, headline);
    for (idx, &edge_span) in report.edge_spans.iter().enumerate().skip(1) {
        if let (Some(src), Some(dst)) = (report.paths.get(idx), report.paths.get(idx + 1)) {
            let from = zed_resolve::format_dotted_path(src, interner);
            let to = zed_resolve::format_dotted_path(dst, interner);
            doc = doc.with_secondary_label(edge_span, format!("`{from}` imports `{to}` here"));
        }
    }
    doc.notes.push(
        "break the cycle by moving shared declarations into a separate leaf unit imported by both"
            .to_owned(),
    );
    doc
}

/// Converts a [`GrantViolation`] into a structured [`DiagDoc`] naming the unit,
/// capability, call chain, and a verified manifest `grants` repair edit.
#[must_use]
pub fn grant_violation_to_doc(
    violation: &GrantViolation,
    manifest: Option<&PackageManifest>,
    manifest_file_id: Option<FileId>,
    manifest_source: Option<&str>,
) -> DiagDoc {
    let chain = violation.call_chain.join(" -> ");
    let headline = if let Some(denying) = &violation.denying_package {
        format!(
            "unit `{}` uses capability `{}` denied by intermediate manifest `{denying}`",
            violation.unit_path, violation.capability
        )
    } else {
        format!(
            "unit `{}` uses ungranted capability `{}` in `{}`",
            violation.unit_path, violation.capability, violation.decl_name
        )
    };
    let mut doc = DiagDoc::error("E_CAP_UNGRANTED", violation.span, headline);
    doc.notes.push(format!("call path: {chain}"));
    doc.notes.push(format!(
        "add `{}` to `zed.manifest` to grant this capability explicitly",
        violation.suggested_grant_line
    ));
    if violation.denying_package.is_none()
        && let (Some(mfile), Some(msrc)) = (manifest_file_id, manifest_source)
    {
        if let Some(m) = manifest
            && let Some(&grants_span) = m.key_spans.get("grants")
        {
            doc.repairs.push(
                RepairOption::single(
                    grants_span,
                    violation.suggested_grant_line.clone(),
                    format!(
                        "grant `{}` to `{}` in `zed.manifest`",
                        violation.capability, violation.unit_path
                    ),
                )
                .with_safety(RepairSafety::CapabilityOrTargetChanging),
            );
        } else {
            let end = u32::try_from(msrc.len()).unwrap_or(u32::MAX);
            let insert_span = Span::new(mfile, BytePos(end), BytePos(end));
            let prefix = if msrc.is_empty() || msrc.ends_with('\n') {
                ""
            } else {
                "\n"
            };
            doc.repairs.push(
                RepairOption::single(
                    insert_span,
                    format!("{prefix}{}\n", violation.suggested_grant_line),
                    format!("add `{}` to `zed.manifest`", violation.suggested_grant_line),
                )
                .with_safety(RepairSafety::CapabilityOrTargetChanging),
            );
        }
    }
    doc
}

/// Converts a [`PinParseError`] in `zed.pins` into a structured [`DiagDoc`].
#[must_use]
pub fn pin_parse_error_to_doc(err: &PinParseError) -> DiagDoc {
    let code = match err {
        PinParseError::MalformedLine { .. } => "E_PIN_MALFORMED",
        PinParseError::InvalidDigest { .. } => "E_PIN_DIGEST",
        PinParseError::DuplicateEntry { .. } => "E_PIN_DUPLICATE",
    };
    DiagDoc::error(code, err.span(), err.to_string())
}

/// Converts a [`PinMismatch`] into a structured [`DiagDoc`] reporting exact
/// expected vs actual 64-hex BLAKE3 digests and verified re-pin repair options.
#[must_use]
pub fn pin_mismatch_to_doc(mismatch: &PinMismatch) -> DiagDoc {
    let actual_hex = mismatch.actual.to_hex();
    let (code, headline) = match mismatch.expected {
        None => (
            "E_PIN_MISSING",
            format!(
                "missing `{}` pin for `{}` (actual BLAKE3 `{actual_hex}`)",
                mismatch.kind, mismatch.key
            ),
        ),
        Some(expected) => {
            let exp_hex = expected.to_hex();
            let code = if mismatch.kind == zed_resolve::PinKind::Bytes {
                "E_PIN_BYTES_MISMATCH"
            } else {
                "E_PIN_MISMATCH"
            };
            let origin = match mismatch.source {
                PinSource::InlineImport => "inline `@hash` pin",
                PinSource::PinFile => "`zed.pins` entry",
            };
            (
                code,
                format!(
                    "stale or tampered {origin} for {} `{}`: expected `{exp_hex}`, actual `{actual_hex}`",
                    mismatch.kind, mismatch.key
                ),
            )
        }
    };
    let mut doc = DiagDoc::error(code, mismatch.span, headline);
    if let Some(expected) = mismatch.expected {
        doc.notes.push(format!("expected: {}", expected.to_hex()));
    }
    doc.notes.push(format!("actual:   {actual_hex}"));
    doc.notes.push(
        "run `zedc pin --repin` to accept the new digest, or restore the original files".to_owned(),
    );
    if !mismatch.span.is_synthetic() {
        match mismatch.source {
            PinSource::PinFile if mismatch.expected.is_some() => {
                doc.repairs.push(RepairOption::single(
                    mismatch.span,
                    format!("{} {actual_hex} {}", mismatch.kind, mismatch.key),
                    format!(
                        "update `zed.pins` entry for `{}` to actual hash",
                        mismatch.key
                    ),
                ));
            }
            PinSource::InlineImport if mismatch.expected.is_some() => {
                doc.repairs.push(RepairOption::single(
                    mismatch.span,
                    format!("\"{actual_hex}\""),
                    format!("re-pin `@hash` for `{}` to actual hash", mismatch.key),
                ));
            }
            _ => {}
        }
    }
    doc
}

/// Compiler-reserved internal identifier prefix rejected in user declarations.
pub(crate) const RESERVED_IDENT_PREFIX: &str = "__zed_";

/// Checks top-level declarations in a user unit for compiler-reserved `__zed_*`
/// identifiers so user code can never collide with generated linker/test symbols.
pub(crate) fn check_reserved_user_decls(
    arena: &AstArena,
    top_decls: &[DeclId],
    interner: &Interner,
    allow_test_prefix: bool,
    diagnostics: &mut DiagBag,
) {
    for &raw_id in top_decls {
        let mut id = raw_id;
        while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
            id = *decl;
        }
        let span = arena.decl_span(id).unwrap_or_else(Span::synthetic);
        match arena.decl(id) {
            Some(
                Decl::Function { name, .. }
                | Decl::Method { name, .. }
                | Decl::Struct { name, .. }
                | Decl::TypeAlias { name, .. }
                | Decl::Signature { name, .. },
            ) => push_reserved_if_needed(
                interner.resolve_or_empty(*name),
                span,
                allow_test_prefix,
                diagnostics,
            ),
            Some(Decl::Bind { targets, .. }) => {
                for t in targets {
                    if let BindTarget::Name(sym) = t {
                        push_reserved_if_needed(
                            interner.resolve_or_empty(*sym),
                            span,
                            allow_test_prefix,
                            diagnostics,
                        );
                    }
                }
            }
            _ => {}
        }
    }
}

fn push_reserved_if_needed(
    name: &str,
    span: Span,
    allow_test_prefix: bool,
    diagnostics: &mut DiagBag,
) {
    if allow_test_prefix && name.starts_with("__zed_test_") {
        return;
    }
    if name.starts_with(RESERVED_IDENT_PREFIX) {
        let mut doc = DiagDoc::error(
            "E_RES_RESERVED",
            span,
            format!("identifier `{name}` uses compiler-reserved prefix `{RESERVED_IDENT_PREFIX}`"),
        );
        doc.notes.push(
            "identifiers beginning with `__zed_` are reserved for internal linking and test harnesses"
                .to_owned(),
        );
        diagnostics.push(doc);
    }
}

/// Rewrites retired `Legacy` block/loop syntax (`local` prefix, un-dotted
/// exposed `initial` and Form-2 bindings) when linking a `Legacy`-parsed unit
/// into a [`SyntaxMode::DotAssign`] workspace (`O(|AST|)` iterative).
pub(crate) fn collect_legacy_block_local_strip_edits(
    source: &str,
    arena: &AstArena,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let bytes = source.as_bytes();
    for raw in 0..u32::try_from(arena.expr_count()).unwrap_or(u32::MAX) {
        let Some(Expr::Block { stmts, tail }) = arena.expr(ExprId(raw)) else {
            continue;
        };
        for stmt in stmts {
            let (is_local, decl_span) = match arena.stmt(*stmt) {
                Some(Stmt::Bind { local: true, .. }) => (true, None),
                Some(Stmt::Bind {
                    local: false,
                    targets,
                    ..
                }) if tail.is_none() && !matches!(targets.as_slice(), [BindTarget::Wild]) => {
                    if let Some(sp) = arena.stmt_span(*stmt) {
                        let s = sp.start.as_usize();
                        if !(source.get(s..s.saturating_add(3)) == Some("let")
                            && bytes.get(s + 3).is_some_and(u8::is_ascii_whitespace))
                        {
                            push_dot_prefixes(source, s, sp.end.as_usize(), edits);
                        }
                    }
                    continue;
                }
                Some(Stmt::Initial {
                    target: InitTarget::Typed { .. } | InitTarget::Names(_),
                    ..
                }) => {
                    if let Some(sp) = arena.stmt_span(*stmt) {
                        let s = sp.start.as_usize();
                        if source.get(s..s.saturating_add(7)) == Some("initial") {
                            push_dot_prefixes(source, s + 7, sp.end.as_usize(), edits);
                        }
                    }
                    continue;
                }
                Some(&Stmt::Decl(mut did)) => {
                    while let Some(Decl::Annotated { decl, .. }) = arena.decl(did) {
                        did = *decl;
                    }
                    let loc = matches!(
                        arena.decl(did),
                        Some(
                            Decl::Bind { local: true, .. }
                                | Decl::Function { local: true, .. }
                                | Decl::Method { local: true, .. }
                                | Decl::TypeAlias { local: true, .. }
                                | Decl::Struct { local: true, .. }
                        )
                    );
                    (loc, arena.decl_span(did))
                }
                _ => (false, None),
            };
            if !is_local {
                continue;
            }
            let s = arena
                .stmt_span(*stmt)
                .or(decl_span)
                .map_or(usize::MAX, |sp| sp.start.as_usize());
            let mut probe = s;
            if source.get(probe..probe.saturating_add(5)) != Some("local")
                && let Some(dsp) = decl_span
                && let Some(slice) = source.get(s..dsp.end.as_usize())
                && let Some(rel) = find_ident_offset(slice, "local")
            {
                probe = s + rel;
            }
            if source.get(probe..probe.saturating_add(5)) == Some("local")
                && bytes.get(probe + 5).is_some_and(u8::is_ascii_whitespace)
            {
                let mut end = probe + 5;
                while bytes.get(end).is_some_and(u8::is_ascii_whitespace) {
                    end += 1;
                }
                push_valid_edit(source, probe, end, String::new(), edits);
            }
        }
    }
}

fn push_dot_prefixes(
    source: &str,
    start: usize,
    end: usize,
    edits: &mut Vec<(usize, usize, String)>,
) {
    let b = source.as_bytes();
    let lim = end.min(b.len());
    let mut i = start;
    loop {
        while i < lim && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i >= lim || !(b[i].is_ascii_alphabetic() || b[i] == b'_') {
            break;
        }
        let id_start = i;
        while i < lim && is_ident_byte(b[i]) {
            i += 1;
        }
        if !(i - id_start == 1 && b[id_start] == b'_') && b.get(i) != Some(&b'\'') {
            push_valid_edit(source, id_start, id_start, ".".to_owned(), edits);
        }
        while i < lim && b[i].is_ascii_whitespace() {
            i += 1;
        }
        if i < lim && b[i] == b',' {
            i += 1;
        } else {
            break;
        }
    }
}
