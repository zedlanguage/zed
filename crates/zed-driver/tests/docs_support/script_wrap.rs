//! Auto-wraps unwrapped curriculum script snippets into a synthetic `main`
//! declaration for native `zed-driver` / JIT / AOT 4-way verification suites.
#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::{AstArena, BindTarget, Decl, DeclId, DotBindMeta};
use zed_syntax::{SyntaxMode, Token, TokenKind, lex_recovering, parse_module_with_mode};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Role {
    Helper,
    CandidateConst,
    Script,
}

/// Returns `source` unchanged when it already declares `main` or contains only
/// top-level declarations; otherwise wraps executable script statements into
/// `main() { ... }` or `main(m: MainArgs) { ... }`.
pub fn wrap_script_for_native(source: &str) -> String {
    let mut interner = Interner::new();
    let lexed = lex_recovering(FileId(0), source, &mut interner);
    let parsed = parse_module_with_mode(FileId(0), source, &mut interner, SyntaxMode::DotAssign);
    if parsed.top_decls.is_empty()
        || has_explicit_main(&parsed.arena, &parsed.top_decls, &lexed.tokens, &interner)
    {
        return source.to_owned();
    }
    let roles = classify_decls(
        source,
        &parsed.arena,
        &parsed.top_decls,
        &lexed.tokens,
        &interner,
    );
    let Some(first_script) = roles.iter().position(|&r| r == Role::Script) else {
        return source.to_owned();
    };
    let uses_m = uses_main_args(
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
    let raw_start = parsed
        .arena
        .decl_span(parsed.top_decls[first_script])
        .map_or(0, |s| s.start.as_usize());
    let split = source[..raw_start.min(source.len())]
        .rfind('\n')
        .map_or(0, |nl| nl + 1);
    let mut out = String::with_capacity(source.len() + header.len() + 6);
    out.push_str(&source[..split]);
    if !out.is_empty() && !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str(header);
    out.push_str(&source[split..]);
    if !out.ends_with('\n') {
        out.push('\n');
    }
    out.push_str("}\n");
    out
}

fn unwrap_annot(arena: &AstArena, mut id: DeclId) -> DeclId {
    while let Some(Decl::Annotated { decl, .. }) = arena.decl(id) {
        id = *decl;
    }
    id
}

fn has_explicit_main(
    arena: &AstArena,
    decls: &[DeclId],
    tokens: &[Token],
    interner: &Interner,
) -> bool {
    for &raw in decls {
        match arena.decl(unwrap_annot(arena, raw)) {
            Some(Decl::Function { name, .. } | Decl::Signature { name, .. })
                if interner.resolve_or_empty(*name) == "main" =>
            {
                return true;
            }
            Some(Decl::Bind { targets, .. })
                if targets.iter().any(
                    |t| matches!(*t, BindTarget::Name(s) if interner.resolve_or_empty(s) == "main"),
                ) =>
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

fn classify_decls(
    source: &str,
    arena: &AstArena,
    decls: &[DeclId],
    tokens: &[Token],
    interner: &Interner,
) -> Vec<Role> {
    let mut roles = Vec::with_capacity(decls.len());
    let mut helper_spans = Vec::new();
    for &raw in decls {
        let inner = unwrap_annot(arena, raw);
        let span = arena.decl_span(raw).unwrap_or_else(Span::synthetic);
        let role = match arena.decl(inner) {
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
            ) => {
                helper_spans.push(span);
                Role::Helper
            }
            Some(Decl::Bind { .. }) => {
                let dot = source
                    .get(span.start.as_usize()..)
                    .is_some_and(|s| s.trim_start().starts_with('.'))
                    || arena
                        .decl_dot_meta(inner)
                        .is_some_and(DotBindMeta::any_exposed);
                if dot {
                    Role::Script
                } else {
                    Role::CandidateConst
                }
            }
            _ => Role::Script,
        };
        roles.push(role);
    }

    let helper_idents = collect_helper_idents(tokens, &helper_spans, interner);
    let last_helper = roles.iter().rposition(|&r| r == Role::Helper);
    let has_hard_script = roles.contains(&Role::Script);

    for idx in 0..roles.len() {
        if roles[idx] != Role::CandidateConst {
            continue;
        }
        let inner = unwrap_annot(arena, decls[idx]);
        let names = bind_names(arena, inner, interner);
        let span = arena.decl_span(decls[idx]).unwrap_or_else(Span::synthetic);
        let uses_m = (0..tokens.len()).any(|ti| {
            tokens[ti].span.start.0 >= span.start.0
                && tokens[ti].span.end.0 <= span.end.0
                && is_m_port(tokens, ti, interner)
        });
        let screaming = !names.is_empty()
            && names.iter().all(|n| {
                n.bytes().any(|b| b.is_ascii_uppercase())
                    && n.bytes().all(|b| !b.is_ascii_lowercase())
            })
            && (has_hard_script || idx + 1 < roles.len());
        let in_helper = names.iter().any(|n| helper_idents.contains(*n));
        let before_helper = last_helper.is_some_and(|last| idx < last);
        roles[idx] = if !uses_m && (in_helper || before_helper || screaming) {
            Role::Helper
        } else {
            Role::Script
        };
    }
    roles
}

fn collect_helper_idents<'a>(
    tokens: &[Token],
    spans: &[Span],
    interner: &'a Interner,
) -> BTreeSet<&'a str> {
    let mut out = BTreeSet::new();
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

fn bind_names<'a>(arena: &'a AstArena, inner: DeclId, interner: &'a Interner) -> Vec<&'a str> {
    let mut out = Vec::new();
    if let Some(Decl::Bind { targets, .. }) = arena.decl(inner) {
        for t in targets {
            if let BindTarget::Name(sym) = *t {
                out.push(interner.resolve_or_empty(sym));
            }
        }
    }
    out
}

fn is_m_port(tokens: &[Token], idx: usize, interner: &Interner) -> bool {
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
                TokenKind::Ident(fs)
                    if matches!(
                        interner.resolve_or_empty(fs),
                        "stdout" | "stderr" | "stdin" | "args" | "env"
                    )
            )
        })
}

fn uses_main_args(
    source: &str,
    arena: &AstArena,
    decls: &[DeclId],
    roles: &[Role],
    tokens: &[Token],
    interner: &Interner,
) -> bool {
    let mut script_spans = Vec::new();
    for (&raw, &role) in decls.iter().zip(roles.iter()) {
        let inner = unwrap_annot(arena, raw);
        if bind_names(arena, inner, interner).contains(&"m") {
            return false;
        }
        if role == Role::Script
            && let Some(sp) = arena.decl_span(raw)
        {
            script_spans.push(sp);
        }
    }
    let has_ty = source.contains("MainArgs");
    for (idx, tok) in tokens.iter().enumerate() {
        let in_script = script_spans
            .iter()
            .any(|s| s.start.0 <= tok.span.start.0 && tok.span.end.0 <= s.end.0);
        if !in_script {
            continue;
        }
        if is_m_port(tokens, idx, interner) {
            return true;
        }
        if has_ty
            && let TokenKind::Ident(sym) = tok.kind
            && interner.resolve_or_empty(sym) == "m"
            && !(idx > 0 && tokens[idx - 1].kind == TokenKind::Dot)
            && !tokens
                .get(idx + 1)
                .is_some_and(|t| t.kind == TokenKind::Colon)
        {
            return true;
        }
    }
    false
}
