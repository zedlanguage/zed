//! Iterative AST facet extractor for `with store(...)` bindings
//! (`design/03-06 §6.8`).
//!
//! Recognizes:
//! - `with store(postgres(sql("db/orders.sql")))`
//! - `with store(file("data/orders.bin", codec))`
//! - `with store(kv("local://sessions"))`
//!
//! Paired with optional sibling facets `with commit(#transactional | #idempotent | #raw)`,
//! `with check(#off)`, and `with commitMode(#perWrite)`.

#![forbid(unsafe_code)]

use zed_diag::DiagDoc;
use zed_intern::{Interner, SymId};
use zed_span::Span;
use zed_syntax::ast::{AstArena, CallArg, Expr, ExprId};

use crate::ports::PortCommitStrength;

use super::E_STORE_BINDING_CONTRACT;
use super::types::{StoreBackendKind, StoreCommitMode, StoreDriftCheckMode};

/// Extracted surface metadata from a parsed `with store(...)` facet chain.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ParsedStoreFacet {
    /// Backing store technology (`postgres`, `file`, or `kv`).
    pub kind: StoreBackendKind,
    /// Schema artifact or endpoint path literal extracted from `store(...)`.
    pub target_path: String,
    /// Optional codec identifier supplied as second argument to `file(path, codec)`.
    pub file_codec_name: Option<SymId>,
    /// Commit strength (`#transactional` default, overridable via `with commit(...)`).
    pub commit_strength: PortCommitStrength,
    /// Generation commit mode (`GenerationWave` default, `#perWrite` opt-out).
    pub commit_mode: StoreCommitMode,
    /// Startup drift check setting (`Enforced` default, `#off` opt-out).
    pub drift_check: StoreDriftCheckMode,
    /// Source span of the `with store(...)` facet.
    pub span: Span,
}

/// Iteratively walks an `Expr::WithFacet` chain rooted at `root` and extracts
/// any `with store(...)` binding descriptor alongside sibling store facets.
///
/// Returns `Ok(None)` if the facet chain does not contain a `store(...)` facet.
pub fn extract_store_facet_from_ast(
    arena: &AstArena,
    root: ExprId,
    interner: &Interner,
) -> Result<Option<ParsedStoreFacet>, Box<DiagDoc>> {
    let mut cur = root;
    let mut store_info: Option<(StoreBackendKind, String, Option<SymId>, Span)> = None;
    let mut commit_strength: Option<PortCommitStrength> = None;
    let mut commit_mode: Option<StoreCommitMode> = None;
    let mut drift_check: Option<StoreDriftCheckMode> = None;

    while let Some(Expr::WithFacet { base, facet, args }) = arena.expr(cur) {
        let span = arena.expr_span(cur).unwrap_or_else(Span::synthetic);
        match interner.resolve(*facet).unwrap_or("") {
            "store" => {
                if store_info.is_some() {
                    return Err(store_err(
                        span,
                        "duplicate `with store(...)` facet on the same collection binding",
                    ));
                }
                store_info = Some(parse_store_facet_args(arena, args, span, interner)?);
            }
            "commit" => {
                if commit_strength.is_some() {
                    return Err(store_err(
                        span,
                        "duplicate `with commit(...)` facet on the same collection binding",
                    ));
                }
                commit_strength = Some(parse_commit_atom(arena, args, span, interner)?);
            }
            "commitMode" => {
                if commit_mode.is_some() {
                    return Err(store_err(
                        span,
                        "duplicate `with commitMode(...)` facet on the same collection binding",
                    ));
                }
                commit_mode = Some(parse_commit_mode_atom(arena, args, span, interner)?);
            }
            "check" => {
                if drift_check.is_some() {
                    return Err(store_err(
                        span,
                        "duplicate `with check(...)` facet on the same collection binding",
                    ));
                }
                drift_check = Some(parse_drift_check_atom(arena, args, span, interner)?);
            }
            _ => {}
        }
        cur = *base;
    }

    Ok(store_info.map(
        |(kind, target_path, file_codec_name, span)| ParsedStoreFacet {
            kind,
            target_path,
            file_codec_name,
            commit_strength: commit_strength.unwrap_or(PortCommitStrength::Transactional),
            commit_mode: commit_mode.unwrap_or(StoreCommitMode::GenerationWave),
            drift_check: drift_check.unwrap_or(StoreDriftCheckMode::Enforced),
            span,
        },
    ))
}

fn store_err(span: Span, msg: impl Into<String>) -> Box<DiagDoc> {
    Box::new(DiagDoc::error(E_STORE_BINDING_CONTRACT, span, msg.into()))
}

fn parse_store_facet_args(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<(StoreBackendKind, String, Option<SymId>, Span), Box<DiagDoc>> {
    if args.len() != 1 {
        return Err(store_err(
            span,
            "`with store(...)` expects exactly one backend descriptor (`postgres(...)`, `file(...)`, or `kv(...)`)",
        ));
    }
    let Some(arg_expr) = args[0].value else {
        return Err(store_err(
            args[0].span,
            "`with store(...)` argument must have a value",
        ));
    };
    let Some(Expr::Call {
        callee,
        args: inner_args,
    }) = arena.expr(arg_expr)
    else {
        return Err(store_err(
            args[0].span,
            "`with store(...)` backend must be a call `postgres(...)`, `file(...)`, or `kv(...)`",
        ));
    };
    let Some(Expr::Name(kind_sym)) = arena.expr(*callee) else {
        return Err(store_err(
            args[0].span,
            "`with store(...)` backend callee must be `postgres`, `file`, or `kv`",
        ));
    };
    let kind_str = interner.resolve(*kind_sym).unwrap_or("");
    match kind_str {
        "postgres" => parse_postgres_args(arena, inner_args, span, interner),
        "file" => parse_file_args(arena, inner_args, span, interner),
        "kv" => parse_kv_args(arena, inner_args, span, interner),
        other => Err(store_err(
            args[0].span,
            format!("unknown `store` backend `{other}`; expected `postgres`, `file`, or `kv`"),
        )),
    }
}

fn parse_postgres_args(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<(StoreBackendKind, String, Option<SymId>, Span), Box<DiagDoc>> {
    let first = single_arg_expr(
        args,
        span,
        "`postgres(...)` expects exactly one pinned `sql(\"path\")` artifact",
    )?;
    let path = match arena.expr(first) {
        Some(Expr::Call {
            callee,
            args: sql_args,
        }) => {
            let is_sql = matches!(arena.expr(*callee), Some(Expr::Name(s)) if interner.resolve(*s) == Some("sql"));
            if !is_sql {
                return Err(store_err(
                    span,
                    "`postgres(...)` schema artifact must be `sql(\"path\")`",
                ));
            }
            let path_expr = single_arg_expr(
                sql_args,
                span,
                "`sql(...)` expects exactly one schema path string literal",
            )?;
            extract_string_literal(arena, path_expr, span, interner)?
        }
        Some(Expr::String(_)) => extract_string_literal(arena, first, span, interner)?,
        _ => {
            return Err(store_err(
                span,
                "`postgres(...)` requires `sql(\"path\")` or a pinned schema path literal",
            ));
        }
    };
    Ok((StoreBackendKind::Postgres, path, None, span))
}

fn parse_file_args(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<(StoreBackendKind, String, Option<SymId>, Span), Box<DiagDoc>> {
    if args.is_empty() || args.len() > 2 {
        return Err(store_err(
            span,
            "`file(path[, format])` expects 1 or 2 arguments",
        ));
    }
    let path_expr = single_arg_expr(
        &args[..1],
        span,
        "`file(path, format)` requires a file path literal",
    )?;
    let path = extract_string_literal(arena, path_expr, span, interner)?;
    let codec_name = if let Some(second_arg) = args.get(1) {
        match second_arg.value.and_then(|e| arena.expr(e)) {
            Some(Expr::Name(sym)) => Some(*sym),
            _ => {
                return Err(store_err(
                    second_arg.span,
                    "`file(path, format)` codec argument must be a codec identifier",
                ));
            }
        }
    } else {
        None
    };
    Ok((StoreBackendKind::File, path, codec_name, span))
}

fn parse_kv_args(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<(StoreBackendKind, String, Option<SymId>, Span), Box<DiagDoc>> {
    let endpoint_expr = single_arg_expr(
        args,
        span,
        "`kv(endpoint)` expects exactly one string literal endpoint",
    )?;
    let endpoint = extract_string_literal(arena, endpoint_expr, span, interner)?;
    Ok((StoreBackendKind::Kv, endpoint, None, span))
}

fn single_arg_expr(args: &[CallArg], span: Span, msg: &str) -> Result<ExprId, Box<DiagDoc>> {
    if args.len() != 1 {
        return Err(store_err(span, msg));
    }
    match args[0].value {
        Some(id) => Ok(id),
        None => Err(store_err(span, msg)),
    }
}

fn extract_string_literal(
    arena: &AstArena,
    expr_id: ExprId,
    span: Span,
    interner: &Interner,
) -> Result<String, Box<DiagDoc>> {
    let Some(Expr::String(raw_sym)) = arena.expr(expr_id) else {
        return Err(store_err(
            arena.expr_span(expr_id).unwrap_or(span),
            "expected a string literal path inside `store(...)`",
        ));
    };
    let raw = interner.resolve(*raw_sym).unwrap_or("");
    let unquoted = raw
        .strip_prefix('"')
        .and_then(|s| s.strip_suffix('"'))
        .unwrap_or(raw)
        .to_owned();
    if unquoted.trim().is_empty() {
        return Err(store_err(
            arena.expr_span(expr_id).unwrap_or(span),
            "path string inside `store(...)` must not be empty",
        ));
    }
    Ok(unquoted)
}

fn first_atom_str<'a>(
    arena: &AstArena,
    args: &[CallArg],
    interner: &'a Interner,
) -> Option<&'a str> {
    if args.len() != 1 {
        return None;
    }
    args[0].value.and_then(|e| match arena.expr(e) {
        Some(Expr::Atom(sym)) => interner.resolve(*sym),
        _ => None,
    })
}

fn parse_commit_atom(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<PortCommitStrength, Box<DiagDoc>> {
    match first_atom_str(arena, args, interner) {
        Some("transactional") => Ok(PortCommitStrength::Transactional),
        Some("idempotent") => Ok(PortCommitStrength::Idempotent),
        Some("raw") => Ok(PortCommitStrength::Raw),
        _ => Err(store_err(
            span,
            "`with commit(...)` expects `#transactional`, `#idempotent`, or `#raw`",
        )),
    }
}

fn parse_commit_mode_atom(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<StoreCommitMode, Box<DiagDoc>> {
    match first_atom_str(arena, args, interner) {
        Some("generation" | "wave") => Ok(StoreCommitMode::GenerationWave),
        Some("perWrite") => Ok(StoreCommitMode::PerWrite),
        _ => Err(store_err(
            span,
            "`with commitMode(...)` expects `#wave` or `#perWrite`",
        )),
    }
}

fn parse_drift_check_atom(
    arena: &AstArena,
    args: &[CallArg],
    span: Span,
    interner: &Interner,
) -> Result<StoreDriftCheckMode, Box<DiagDoc>> {
    match first_atom_str(arena, args, interner) {
        Some("on" | "strict") => Ok(StoreDriftCheckMode::Enforced),
        Some("off") => Ok(StoreDriftCheckMode::OffAssumed),
        _ => Err(store_err(span, "`with check(...)` expects `#on` or `#off`")),
    }
}
