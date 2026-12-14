//! Auto-wrapping script mode for unwrapped playground scripts (no `main()` boilerplate).

#![forbid(unsafe_code)]

use zed_hash::FastHashSet;
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, DotBindMeta};
use zed_syntax::{SyntaxMode, Token, TokenKind, lex_recovering, parse_module_with_mode};

pub use crate::span_map::unwrap_formatted_script;
use crate::span_map::{SpanChunk, SpanMapper};

pub struct WrappedScript {
    pub effective_user: String,
    pub was_wrapped: bool,
    pub mapper: SpanMapper,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum DeclRole {
    TopHelper,
    CandidateConst,
    Script,
}

/// Wraps executable script items into a synthetic `main` function when `source`
/// does not already declare `main`.
#[must_use]
pub fn wrap_script_if_needed(source: &str) -> WrappedScript {
    let mut interner = Interner::new();
    let lexed = lex_recovering(FileId(0), source, &mut interner);
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, SyntaxMode::DotAssign);
    if parsed.top_decls.is_empty()
        || has_explicit_main(&parsed.arena, &parsed.top_decls, &lexed.tokens, &interner)
    {
        return unchanged(source);
    }

    let roles = classify_top_decls(
        source,
        &parsed.arena,
        &parsed.top_decls,
        &lexed.tokens,
        &interner,
    );
    if !roles.contains(&DeclRole::Script) {
        return unchanged(source);
    }

    let uses_m = script_uses_main_args(
        source,
        &parsed.arena,
        &parsed.top_decls,
        &roles,
        &lexed.tokens,
        &interner,
    );
    let header = if uses_m {
        "main(m: MainArgs) {\n"
    } else {
        "main() {\n"
    };

    let first_script = roles
        .iter()
        .position(|&r| r == DeclRole::Script)
        .unwrap_or(0);
    if roles[first_script..].iter().all(|&r| r == DeclRole::Script) {
        build_contiguous_wrap(
            source,
            &parsed.arena,
            parsed.top_decls[first_script],
            header,
        )
    } else {
        build_partitioned_wrap(source, &parsed.arena, &parsed.top_decls, &roles, header)
    }
}

fn unchanged(source: &str) -> WrappedScript {
    WrappedScript {
        effective_user: source.to_owned(),
        was_wrapped: false,
        mapper: SpanMapper::identity(source.len()),
    }
}

fn unwrap_annotated(arena: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    id
}

fn has_explicit_main(
    arena: &AstArena,
    top_decls: &[DeclId],
    tokens: &[Token],
    interner: &Interner,
) -> bool {
    for &raw in top_decls {
        match arena.decl(unwrap_annotated(arena, raw)) {
            Some(Decl::Function { name, .. } | Decl::Signature { name, .. })
                if interner.resolve_or_empty(*name) == "main" =>
            {
                return true;
            }
            Some(Decl::Bind { targets, .. })
                if targets.iter().any(|t| {
                    matches!(*t, BindTarget::Name(s) if interner.resolve_or_empty(s) == "main")
                }) =>
            {
                return true;
            }
            _ => {}
        }
    }
    let mut depth = 0i32;
    for (idx, tok) in tokens.iter().enumerate() {
        match tok.kind {
            TokenKind::Ident(sym) if depth == 0 && interner.resolve_or_empty(sym) == "main" => {
                let prev_dot = idx > 0 && tokens[idx - 1].kind == TokenKind::Dot;
                if !prev_dot
                    && matches!(
                        tokens.get(idx + 1).map(|t| t.kind),
                        Some(TokenKind::LParen | TokenKind::Colon | TokenKind::Eq)
                    )
                {
                    return true;
                }
            }
            TokenKind::LParen | TokenKind::LBrace | TokenKind::LBracket => depth += 1,
            TokenKind::RParen | TokenKind::RBrace | TokenKind::RBracket => {
                depth = (depth - 1).max(0);
            }
            _ => {}
        }
    }
    false
}

fn initial_decl_role(source: &str, arena: &AstArena, raw: DeclId) -> (DeclRole, Option<Span>) {
    let inner = unwrap_annotated(arena, raw);
    let span = arena.decl_span(raw).unwrap_or_else(Span::synthetic);
    match arena.decl(inner) {
        Some(
            Decl::Function { .. }
            | Decl::Method { .. }
            | Decl::Struct { .. }
            | Decl::TypeAlias { .. }
            | Decl::Interface { .. }
            | Decl::Law { .. }
            | Decl::Proof { .. }
            | Decl::Import { .. }
            | Decl::UnitAnnot(_)
            | Decl::Signature { .. },
        ) => (DeclRole::TopHelper, Some(span)),
        Some(Decl::Bind { .. }) => {
            let starts_dot = source
                .get(span.start.as_usize()..)
                .is_some_and(|s| s.trim_start().starts_with('.'));
            let meta_exposed = arena
                .decl_dot_meta(inner)
                .is_some_and(DotBindMeta::any_exposed);
            let role = if starts_dot || meta_exposed {
                DeclRole::Script
            } else {
                DeclRole::CandidateConst
            };
            (role, None)
        }
        _ => (DeclRole::Script, None),
    }
}

fn classify_top_decls(
    source: &str,
    arena: &AstArena,
    top_decls: &[DeclId],
    tokens: &[Token],
    interner: &Interner,
) -> Vec<DeclRole> {
    let mut roles = Vec::with_capacity(top_decls.len());
    let mut helper_spans = Vec::new();
    for &raw in top_decls {
        let (role, hspan) = initial_decl_role(source, arena, raw);
        if let Some(sp) = hspan {
            helper_spans.push(sp);
        }
        roles.push(role);
    }

    let helper_idents = collect_idents_in_spans(tokens, &helper_spans, interner);
    let last_helper_idx = roles.iter().rposition(|&r| r == DeclRole::TopHelper);
    let has_hard_script = roles.contains(&DeclRole::Script);
    let mut script_names: FastHashSet<&str> = FastHashSet::default();

    for idx in 0..roles.len() {
        let inner = unwrap_annotated(arena, top_decls[idx]);
        let names = bind_target_names(arena, inner, interner);
        if roles[idx] == DeclRole::Script {
            script_names.extend(names);
            continue;
        }
        if roles[idx] != DeclRole::CandidateConst {
            continue;
        }
        let span = arena
            .decl_span(top_decls[idx])
            .unwrap_or_else(Span::synthetic);
        let uses_m_field = span_uses_m_port(tokens, span, interner);
        let refs_script = span_refs_any_ident(tokens, span, &script_names, interner);
        let referenced_by_helper = names.iter().any(|n| helper_idents.contains(*n));
        let before_helper = last_helper_idx.is_some_and(|last| idx < last);
        let screaming = !names.is_empty()
            && names.iter().all(|n| is_screaming_const(n))
            && (has_hard_script || idx + 1 < roles.len());
        let is_top =
            !uses_m_field && !refs_script && (before_helper || screaming || referenced_by_helper);
        roles[idx] = if is_top {
            DeclRole::TopHelper
        } else {
            script_names.extend(names);
            DeclRole::Script
        };
    }
    roles
}

fn span_refs_any_ident(
    tokens: &[Token],
    span: Span,
    names: &FastHashSet<&str>,
    interner: &Interner,
) -> bool {
    if names.is_empty() {
        return false;
    }
    tokens.iter().any(|tok| {
        tok.span.start.0 >= span.start.0
            && tok.span.end.0 <= span.end.0
            && matches!(tok.kind, TokenKind::Ident(sym) if names.contains(interner.resolve_or_empty(sym)))
    })
}

fn bind_target_names<'a>(
    arena: &'a AstArena,
    inner: DeclId,
    interner: &'a Interner,
) -> Vec<&'a str> {
    let mut out = Vec::new();
    if let Some(Decl::Bind { targets, .. }) = arena.decl(inner) {
        for t in targets {
            if let BindTarget::Name(sym) = *t {
                let s = interner.resolve_or_empty(sym);
                if !s.is_empty() {
                    out.push(s);
                }
            }
        }
    }
    out
}

fn is_screaming_const(name: &str) -> bool {
    name.bytes().any(|b| b.is_ascii_uppercase()) && name.bytes().all(|b| !b.is_ascii_lowercase())
}

fn collect_idents_in_spans<'a>(
    tokens: &[Token],
    spans: &[Span],
    interner: &'a Interner,
) -> FastHashSet<&'a str> {
    let mut out = FastHashSet::default();
    if spans.is_empty() {
        return out;
    }
    for tok in tokens {
        if let TokenKind::Ident(sym) = tok.kind
            && spans
                .iter()
                .any(|s| s.start.0 <= tok.span.start.0 && tok.span.end.0 <= s.end.0)
        {
            out.insert(interner.resolve_or_empty(sym));
        }
    }
    out
}

fn span_uses_m_port(tokens: &[Token], span: Span, interner: &Interner) -> bool {
    (0..tokens.len()).any(|idx| {
        let sp = tokens[idx].span;
        sp.start.0 >= span.start.0
            && sp.end.0 <= span.end.0
            && is_m_port_access(tokens, idx, interner)
    })
}

fn is_m_port_access(tokens: &[Token], idx: usize, interner: &Interner) -> bool {
    let TokenKind::Ident(sym) = tokens[idx].kind else {
        return false;
    };
    if interner.resolve_or_empty(sym) != "m" || (idx > 0 && tokens[idx - 1].kind == TokenKind::Dot)
    {
        return false;
    }
    tokens
        .get(idx + 1)
        .is_some_and(|d| d.kind == TokenKind::Dot)
        && tokens.get(idx + 2).is_some_and(|f| {
            matches!(
                f.kind,
                TokenKind::Ident(fsym)
                    if matches!(
                        interner.resolve_or_empty(fsym),
                        "stdout" | "stderr" | "stdin" | "args" | "env"
                    )
            )
        })
}

fn script_uses_main_args(
    source: &str,
    arena: &AstArena,
    top_decls: &[DeclId],
    roles: &[DeclRole],
    tokens: &[Token],
    interner: &Interner,
) -> bool {
    let mut script_spans = Vec::new();
    for (&raw, &role) in top_decls.iter().zip(roles.iter()) {
        let inner = unwrap_annotated(arena, raw);
        match arena.decl(inner) {
            Some(
                Decl::Function { name, .. }
                | Decl::Struct { name, .. }
                | Decl::TypeAlias { name, .. }
                | Decl::Signature { name, .. },
            ) if interner.resolve_or_empty(*name) == "m" => return false,
            Some(Decl::Bind { .. }) if bind_target_names(arena, inner, interner).contains(&"m") => {
                return false;
            }
            _ => {}
        }
        if role == DeclRole::Script
            && let Some(sp) = arena.decl_span(raw)
        {
            script_spans.push(sp);
        }
    }
    let mentions_main_args_ty = source.contains("MainArgs");
    for (idx, tok) in tokens.iter().enumerate() {
        let in_script = script_spans
            .iter()
            .any(|s| s.start.0 <= tok.span.start.0 && tok.span.end.0 <= s.end.0);
        if !in_script {
            continue;
        }
        if is_m_port_access(tokens, idx, interner) {
            return true;
        }
        if mentions_main_args_ty
            && let TokenKind::Ident(sym) = tok.kind
            && interner.resolve_or_empty(sym) == "m"
        {
            let prev_dot = idx > 0 && tokens[idx - 1].kind == TokenKind::Dot;
            let next_colon = tokens
                .get(idx + 1)
                .is_some_and(|t| t.kind == TokenKind::Colon);
            if !prev_dot && !next_colon {
                return true;
            }
        }
    }
    false
}

fn line_start_offset(source: &str, byte_offset: usize) -> usize {
    source[..byte_offset.min(source.len())]
        .rfind('\n')
        .map_or(0, |nl| nl + 1)
}

fn push_chunk(
    out: &mut String,
    chunks: &mut Vec<SpanChunk>,
    source: &str,
    start: usize,
    end: usize,
) {
    if start >= end || end > source.len() {
        return;
    }
    let eff_start = u32::try_from(out.len()).unwrap_or(u32::MAX);
    out.push_str(&source[start..end]);
    let eff_end = u32::try_from(out.len()).unwrap_or(u32::MAX);
    chunks.push(SpanChunk {
        eff_start,
        eff_end,
        user_start: u32::try_from(start).unwrap_or(u32::MAX),
    });
}

fn build_contiguous_wrap(
    source: &str,
    arena: &AstArena,
    first_script_decl: DeclId,
    header: &str,
) -> WrappedScript {
    let raw_start = arena
        .decl_span(first_script_decl)
        .map_or(0, |s| s.start.as_usize());
    let split = line_start_offset(source, raw_start);
    let mut out = String::with_capacity(source.len() + header.len() + 6);
    let mut chunks = Vec::with_capacity(2);
    push_chunk(&mut out, &mut chunks, source, 0, split);
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(header);
    push_chunk(&mut out, &mut chunks, source, split, source.len());
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("}\n");
    WrappedScript {
        effective_user: out,
        was_wrapped: true,
        mapper: SpanMapper::from_chunks(chunks, source.len()),
    }
}

fn build_partitioned_wrap(
    source: &str,
    arena: &AstArena,
    top_decls: &[DeclId],
    roles: &[DeclRole],
    header: &str,
) -> WrappedScript {
    let mut out = String::with_capacity(source.len() + header.len() + 16);
    let mut chunks = Vec::with_capacity(top_decls.len() + 1);
    let first_start = top_decls
        .first()
        .and_then(|&d| arena.decl_span(d))
        .map_or(0, |s| line_start_offset(source, s.start.as_usize()));
    push_chunk(&mut out, &mut chunks, source, 0, first_start);

    for (&decl, &role) in top_decls.iter().zip(roles.iter()) {
        if role == DeclRole::TopHelper
            && let Some(sp) = arena.decl_span(decl)
        {
            if !out.is_empty() && !out.ends_with('\n') {
                out.push('\n');
            }
            push_chunk(
                &mut out,
                &mut chunks,
                source,
                sp.start.as_usize(),
                sp.end.as_usize(),
            );
            out.push('\n');
        }
    }
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(header);
    for (&decl, &role) in top_decls.iter().zip(roles.iter()) {
        if role == DeclRole::Script
            && let Some(sp) = arena.decl_span(decl)
        {
            push_chunk(
                &mut out,
                &mut chunks,
                source,
                sp.start.as_usize(),
                sp.end.as_usize(),
            );
            out.push('\n');
        }
    }
    out.push_str("}\n");
    WrappedScript {
        effective_user: out,
        was_wrapped: true,
        mapper: SpanMapper::from_chunks(chunks, source.len()),
    }
}
