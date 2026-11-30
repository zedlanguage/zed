//! Token-level parser for calculus-register `m as <in_keys> -> <val> into <out_keys> -> <out_val>`
//! remap clauses (`R3-02a` `group-check`).

use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_syntax::{Keyword, Token, TokenKind, lex};
use zed_zir::EmptyLevelPolicy;

/// One output key level inside an `as`/`into` calculus-register remap clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IntoKeyLevel {
    /// Optional explicit surface level name (`label: expr`).
    pub label: Option<SymId>,
    /// Surface expression text for this key coordinate.
    pub expr_src: String,
}

/// Parsed calculus-register `source as <keys> -> <val> into <out_keys> -> <out_val>` clause.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AsIntoClause {
    /// Source collection expression text.
    pub source_src: String,
    /// Ordered input key level binder symbols (`k1, k2, ...`).
    pub key_binders: Vec<SymId>,
    /// `true` when input keys were written as a single tuple `(k1, k2)`.
    pub input_tupled: bool,
    /// Input leaf value binder symbol (`v`).
    pub val_binder: SymId,
    /// Ordered output key level specifications.
    pub into_keys: Vec<IntoKeyLevel>,
    /// `true` when output keys were written as a single tuple `(e1, e2)`.
    pub output_tupled: bool,
    /// Output leaf value expression text (stripped of any trailing `>< op` suffix).
    pub into_val_src: String,
    /// Explicit reduction operator if the leaf expression collapses a level via `>< op`.
    pub reduced_op: Option<String>,
    /// Policy for nested levels emptied during remapping.
    pub empty_level_policy: EmptyLevelPolicy,
}

fn lex_clause(file: FileId, text: &str, interner: &mut Interner) -> Result<Vec<Token>, String> {
    match lex(file, text, interner) {
        Ok(tokens) => Ok(tokens),
        Err(err) => Err(format!("lex error: {err}")),
    }
}

/// Parses a calculus-register `m as k1 -> k2 -> v into e1 -> e2 -> v'` clause
/// using Zed's native lexer (`Keyword::As`, `Keyword::Into`, `TokenKind::Arrow`).
pub fn parse_as_into_clause(
    file: FileId,
    source: &str,
    interner: &mut Interner,
) -> Result<AsIntoClause, String> {
    let tokens = lex_clause(file, source, interner)?;
    let (as_tok, into_tok) = find_top_level_as_into(&tokens)?;
    let source_src = source[..as_tok.span.start.as_usize()].trim().to_string();
    let in_slice = source[as_tok.span.end.as_usize()..into_tok.span.start.as_usize()].trim();
    let out_slice = source[into_tok.span.end.as_usize()..].trim();
    if source_src.is_empty() || in_slice.is_empty() || out_slice.is_empty() {
        return Err("incomplete `as`/`into` remap clause".to_string());
    }

    let (key_binders, input_tupled, val_binder) = parse_in_spec(file, in_slice, interner)?;
    let (into_keys, output_tupled, into_val_src, reduced_op) =
        parse_out_spec(file, out_slice, interner)?;

    Ok(AsIntoClause {
        source_src,
        key_binders,
        input_tupled,
        val_binder,
        into_keys,
        output_tupled,
        into_val_src,
        reduced_op,
        empty_level_policy: EmptyLevelPolicy::PreserveEmpty,
    })
}

fn find_top_level_as_into(tokens: &[Token]) -> Result<(Token, Token), String> {
    let mut depth = 0usize;
    let mut as_tok = None;
    let mut into_tok = None;
    for &tok in tokens {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Kw(Keyword::As) if depth == 0 && as_tok.is_none() => as_tok = Some(tok),
            TokenKind::Kw(Keyword::Into)
                if depth == 0 && as_tok.is_some() && into_tok.is_none() =>
            {
                into_tok = Some(tok);
            }
            _ => {}
        }
    }
    match (as_tok, into_tok) {
        (Some(a), Some(i)) => Ok((a, i)),
        _ => Err("expected `as ... into ...` keywords at top level".to_string()),
    }
}

fn split_top_level_token<'a>(
    file: FileId,
    text: &'a str,
    target: TokenKind,
    interner: &mut Interner,
) -> Result<Vec<&'a str>, String> {
    let tokens = lex_clause(file, text, interner)?;
    let mut depth = 0usize;
    let mut cuts = Vec::new();
    for tok in &tokens {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            kind if depth == 0 && kind == target => {
                cuts.push((tok.span.start.as_usize(), tok.span.end.as_usize()));
            }
            _ => {}
        }
    }
    let mut parts = Vec::with_capacity(cuts.len() + 1);
    let mut start = 0usize;
    for (c_start, c_end) in cuts {
        parts.push(text[start..c_start].trim());
        start = c_end;
    }
    parts.push(text[start..].trim());
    Ok(parts)
}

fn parse_in_spec(
    file: FileId,
    in_slice: &str,
    interner: &mut Interner,
) -> Result<(Vec<SymId>, bool, SymId), String> {
    let parts = split_top_level_token(file, in_slice, TokenKind::Arrow, interner)?;
    if parts.len() < 2 {
        return Err("expected `<key> -> <val>` binder pattern after `as`".to_string());
    }
    let val_binder = parse_ident_sym(parts[parts.len() - 1], interner)?;
    let key_parts = &parts[..parts.len() - 1];
    if key_parts.len() == 1
        && let Some(inner) = strip_outer_parens(key_parts[0])
    {
        let items = split_top_level_token(file, inner, TokenKind::Comma, interner)?;
        if items.len() >= 2 {
            let mut syms = Vec::with_capacity(items.len());
            for item in items {
                syms.push(parse_ident_sym(item, interner)?);
            }
            return Ok((syms, true, val_binder));
        }
    }
    let mut syms = Vec::with_capacity(key_parts.len());
    for part in key_parts {
        syms.push(parse_ident_sym(part, interner)?);
    }
    Ok((syms, false, val_binder))
}

fn parse_out_spec(
    file: FileId,
    out_slice: &str,
    interner: &mut Interner,
) -> Result<(Vec<IntoKeyLevel>, bool, String, Option<String>), String> {
    let parts = split_top_level_token(file, out_slice, TokenKind::Arrow, interner)?;
    if parts.len() < 2 {
        return Err("expected `<out_key> -> <out_val>` pattern after `into`".to_string());
    }
    let (into_val_src, reduced_op) =
        split_reduction_suffix(file, parts[parts.len() - 1], interner)?;
    let key_parts = &parts[..parts.len() - 1];
    if key_parts.len() == 1
        && let Some(inner) = strip_outer_parens(key_parts[0])
    {
        let items = split_top_level_token(file, inner, TokenKind::Comma, interner)?;
        if items.len() >= 2 {
            let levels = items
                .into_iter()
                .map(|s| parse_key_level(s, interner))
                .collect();
            return Ok((levels, true, into_val_src, reduced_op));
        }
    }
    let levels = key_parts
        .iter()
        .map(|s| parse_key_level(s, interner))
        .collect();
    Ok((levels, false, into_val_src, reduced_op))
}

fn parse_key_level(seg: &str, interner: &mut Interner) -> IntoKeyLevel {
    if let Some((lbl, rest)) = seg.split_once(':') {
        let lbl_t = lbl.trim();
        if !lbl_t.is_empty()
            && !lbl_t.contains(' ')
            && !rest.starts_with(':')
            && lbl_t.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
        {
            return IntoKeyLevel {
                label: Some(interner.intern(lbl_t)),
                expr_src: rest.trim().to_string(),
            };
        }
    }
    IntoKeyLevel {
        label: None,
        expr_src: seg.trim().to_string(),
    }
}

fn split_reduction_suffix(
    file: FileId,
    val_seg: &str,
    interner: &mut Interner,
) -> Result<(String, Option<String>), String> {
    let trimmed = strip_outer_parens(val_seg).unwrap_or(val_seg).trim();
    let tokens = lex_clause(file, trimmed, interner)?;
    let mut depth = 0usize;
    for tok in &tokens {
        match tok.kind {
            TokenKind::LParen | TokenKind::LBracket | TokenKind::LBrace => depth += 1,
            TokenKind::RParen | TokenKind::RBracket | TokenKind::RBrace => {
                depth = depth.saturating_sub(1);
            }
            TokenKind::Reduce if depth == 0 => {
                let lhs = trimmed[..tok.span.start.as_usize()].trim().to_string();
                let rhs = trimmed[tok.span.end.as_usize()..].trim();
                let op = strip_outer_parens(rhs).unwrap_or(rhs).trim().to_string();
                return Ok((lhs, Some(op)));
            }
            _ => {}
        }
    }
    Ok((val_seg.trim().to_string(), None))
}

fn strip_outer_parens(s: &str) -> Option<&str> {
    let t = s.trim();
    if !(t.starts_with('(') && t.ends_with(')')) {
        return None;
    }
    let mut depth = 0usize;
    for (idx, ch) in t.char_indices() {
        if ch == '(' {
            depth += 1;
        } else if ch == ')' {
            depth = depth.saturating_sub(1);
            if depth == 0 && idx + 1 < t.len() {
                return None;
            }
        }
    }
    Some(t[1..t.len() - 1].trim())
}

fn parse_ident_sym(s: &str, interner: &mut Interner) -> Result<SymId, String> {
    let t = s.trim();
    let Some(first) = t.chars().next() else {
        return Err(format!("invalid binder identifier `{t}`"));
    };
    if !(first.is_ascii_alphabetic() || first == '_')
        || !t
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || c == '_' || c == '\'')
    {
        return Err(format!("invalid binder identifier `{t}`"));
    }
    Ok(interner.intern(t))
}
