//! Recursive-descent parser for Zed's `.peg` grammar specification format.

use super::{PegAlt, PegError, PegExpr, PegGrammar, PegRule};

/// Parses a Zed `.peg` grammar source string into a [`PegGrammar`].
pub fn parse_peg(source: &str) -> Result<PegGrammar, PegError> {
    let mut rules: Vec<PegRule> = Vec::new();
    for (idx, raw_line) in source.lines().enumerate() {
        let line_no = idx + 1;
        let trimmed = raw_line.trim();
        if trimmed.is_empty() || trimmed.starts_with("//") || trimmed.starts_with('#') {
            continue;
        }
        let (body_str, layer) = split_layer_tag(trimmed);
        if let Some(rest) = body_str.strip_prefix('|') {
            let Some(last) = rules.last_mut() else {
                return Err(PegError::Syntax {
                    line: line_no,
                    col: 1,
                    message: "continuation `|` without preceding rule".to_owned(),
                });
            };
            let expr = parse_expr_str(rest, line_no)?;
            push_choice_alts(&mut last.alternatives, expr, layer, line_no);
        } else {
            let (name, rhs) = split_rule_header(body_str, line_no)?;
            let expr = parse_expr_str(rhs, line_no)?;
            let mut alternatives = Vec::new();
            push_choice_alts(&mut alternatives, expr, layer, line_no);
            rules.push(PegRule {
                name: name.to_owned(),
                line: line_no,
                alternatives,
            });
        }
    }
    Ok(PegGrammar { rules })
}

fn push_choice_alts(out: &mut Vec<PegAlt>, mut expr: PegExpr, layer: Option<u8>, line: usize) {
    if let PegExpr::Choice(items) = &mut expr {
        for item in std::mem::take(items) {
            out.push(PegAlt {
                expr: item,
                layer,
                line,
            });
        }
    } else {
        out.push(PegAlt { expr, layer, line });
    }
}

fn split_layer_tag(line: &str) -> (&str, Option<u8>) {
    let trimmed = line.trim_end();
    if let Some(ws_idx) = trimmed.rfind(|c: char| c.is_ascii_whitespace()) {
        let tail = &trimmed[ws_idx + 1..];
        if let Some(digits) = tail.strip_prefix('L')
            && !digits.is_empty()
            && digits.bytes().all(|b| b.is_ascii_digit())
            && let Ok(num) = digits.parse::<u8>()
        {
            return (trimmed[..ws_idx].trim_end(), Some(num));
        }
    }
    (trimmed, None)
}

fn split_rule_header(line: &str, line_no: usize) -> Result<(&str, &str), PegError> {
    let bytes = line.as_bytes();
    if bytes.first().is_none_or(|&b| !is_ident_start(b)) {
        return Err(PegError::Syntax {
            line: line_no,
            col: 1,
            message: "expected PEG rule name".to_owned(),
        });
    }
    let mut i = 1;
    while i < bytes.len() && is_ident_char(bytes[i]) {
        i += 1;
    }
    let name = &line[..i];
    let mut j = i;
    while j < bytes.len() && bytes[j].is_ascii_whitespace() {
        j += 1;
    }
    if j >= bytes.len() || bytes[j] != b'=' {
        return Err(PegError::Syntax {
            line: line_no,
            col: j + 1,
            message: format!("expected `=` after rule name `{name}`"),
        });
    }
    Ok((name, &line[j + 1..]))
}

fn is_ident_start(b: u8) -> bool {
    b.is_ascii_alphabetic() || b == b'_'
}

fn is_ident_char(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_'
}

/// Maximum nesting depth permitted in a single PEG grammar expression.
const MAX_PEG_PARSE_DEPTH: u32 = 256;

struct ExprParser<'a> {
    src: &'a str,
    bytes: &'a [u8],
    pos: usize,
    line: usize,
    depth: u32,
}

fn parse_expr_str(src: &str, line: usize) -> Result<PegExpr, PegError> {
    let mut p = ExprParser {
        src,
        bytes: src.as_bytes(),
        pos: 0,
        line,
        depth: 0,
    };
    let expr = p.parse_choice()?;
    p.skip_ws();
    if p.pos < p.bytes.len() {
        return Err(p.err(format!(
            "unexpected trailing character `{}`",
            p.src[p.pos..].chars().next().unwrap_or('?')
        )));
    }
    Ok(expr)
}

impl<'a> ExprParser<'a> {
    fn enter_depth(&mut self) -> Result<(), PegError> {
        if self.depth >= MAX_PEG_PARSE_DEPTH {
            return Err(self.err(format!(
                "PEG expression nesting exceeds maximum depth of {MAX_PEG_PARSE_DEPTH}"
            )));
        }
        self.depth += 1;
        Ok(())
    }

    fn leave_depth(&mut self) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn err(&self, message: impl Into<String>) -> PegError {
        PegError::Syntax {
            line: self.line,
            col: self.pos + 1,
            message: message.into(),
        }
    }

    fn skip_ws(&mut self) {
        while self.pos < self.bytes.len() && self.bytes[self.pos].is_ascii_whitespace() {
            self.pos += 1;
        }
    }

    fn peek(&self) -> Option<u8> {
        self.bytes.get(self.pos).copied()
    }

    fn parse_choice(&mut self) -> Result<PegExpr, PegError> {
        let first = self.parse_seq()?;
        let mut alts = vec![first];
        loop {
            self.skip_ws();
            if self.peek() == Some(b'|') {
                self.pos += 1;
                alts.push(self.parse_seq()?);
            } else {
                break;
            }
        }
        if alts.len() == 1 {
            Ok(alts.remove(0))
        } else {
            Ok(PegExpr::Choice(alts))
        }
    }

    fn parse_seq(&mut self) -> Result<PegExpr, PegError> {
        let mut items = Vec::new();
        loop {
            self.skip_ws();
            match self.peek() {
                None | Some(b'|' | b')') => break,
                _ => items.push(self.parse_sep_list()?),
            }
        }
        if items.is_empty() {
            return Err(self.err("expected PEG expression"));
        }
        if items.len() == 1 {
            Ok(items.remove(0))
        } else {
            Ok(PegExpr::Seq(items))
        }
    }

    fn parse_sep_list(&mut self) -> Result<PegExpr, PegError> {
        let mut expr = self.parse_prefix()?;
        let mut chain = 0u32;
        loop {
            self.skip_ws();
            if self.peek() == Some(b'%') {
                self.enter_depth()?;
                chain += 1;
                self.pos += 1;
                let sep = self.parse_prefix()?;
                expr = PegExpr::SepList {
                    item: Box::new(expr),
                    sep: Box::new(sep),
                };
            } else {
                break;
            }
        }
        self.depth = self.depth.saturating_sub(chain);
        Ok(expr)
    }

    fn parse_prefix(&mut self) -> Result<PegExpr, PegError> {
        self.skip_ws();
        match self.peek() {
            Some(b'&') => {
                self.enter_depth()?;
                self.pos += 1;
                let inner = self.parse_prefix()?;
                self.leave_depth();
                Ok(PegExpr::AndPred(Box::new(inner)))
            }
            Some(b'!') => {
                self.enter_depth()?;
                self.pos += 1;
                let inner = self.parse_prefix()?;
                self.leave_depth();
                Ok(PegExpr::NotPred(Box::new(inner)))
            }
            _ => self.parse_postfix(),
        }
    }

    fn parse_postfix(&mut self) -> Result<PegExpr, PegError> {
        let mut expr = self.parse_atom()?;
        let mut chain = 0u32;
        loop {
            match self.peek() {
                Some(b'*') => {
                    self.enter_depth()?;
                    chain += 1;
                    self.pos += 1;
                    expr = PegExpr::ZeroOrMore(Box::new(expr));
                }
                Some(b'+') => {
                    self.enter_depth()?;
                    chain += 1;
                    self.pos += 1;
                    expr = PegExpr::OneOrMore(Box::new(expr));
                }
                Some(b'?') => {
                    self.enter_depth()?;
                    chain += 1;
                    self.pos += 1;
                    expr = PegExpr::Optional(Box::new(expr));
                }
                _ => break,
            }
        }
        self.depth = self.depth.saturating_sub(chain);
        Ok(expr)
    }

    fn parse_atom(&mut self) -> Result<PegExpr, PegError> {
        self.skip_ws();
        match self.peek() {
            Some(b'(') => {
                self.enter_depth()?;
                self.pos += 1;
                let inner = self.parse_choice()?;
                self.skip_ws();
                if self.peek() != Some(b')') {
                    return Err(self.err("expected closing `)`"));
                }
                self.pos += 1;
                self.leave_depth();
                Ok(inner)
            }
            Some(b'\'' | b'"') => self.parse_literal(),
            Some(b'[') => self.parse_char_class(),
            Some(b'~') => {
                self.pos += 1;
                let name = self.read_ident()?;
                Ok(PegExpr::Transparent(name))
            }
            Some(b) if is_ident_start(b) => {
                let name = self.read_ident()?;
                if self.peek() == Some(b'(') {
                    self.enter_depth()?;
                    self.pos += 1;
                    let inner = self.parse_choice()?;
                    self.skip_ws();
                    if self.peek() != Some(b')') {
                        return Err(self.err(format!("expected `)` closing `{name}(...)`")));
                    }
                    self.pos += 1;
                    self.leave_depth();
                    Ok(PegExpr::Wrapper {
                        name,
                        inner: Box::new(inner),
                    })
                } else {
                    Ok(PegExpr::Ref(name))
                }
            }
            _ => Err(self.err("unexpected token in PEG atom")),
        }
    }

    fn read_ident(&mut self) -> Result<String, PegError> {
        let start = self.pos;
        if self.peek().is_none_or(|b| !is_ident_start(b)) {
            return Err(self.err("expected identifier"));
        }
        self.pos += 1;
        while self.pos < self.bytes.len() && is_ident_char(self.bytes[self.pos]) {
            self.pos += 1;
        }
        Ok(self.src[start..self.pos].to_owned())
    }

    fn parse_literal(&mut self) -> Result<PegExpr, PegError> {
        let quote = self.bytes[self.pos];
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'\\' {
                self.pos += 1;
                let Some(ch) = self.src.get(self.pos..).and_then(|s| s.chars().next()) else {
                    return Err(self.err("unterminated escape in PEG literal"));
                };
                self.pos += ch.len_utf8();
            } else if b == quote {
                let lit = self.src[start..self.pos].to_owned();
                self.pos += 1;
                return Ok(PegExpr::Literal(lit));
            } else {
                self.pos += 1;
            }
        }
        Err(self.err("unterminated PEG string literal"))
    }

    fn parse_char_class(&mut self) -> Result<PegExpr, PegError> {
        self.pos += 1;
        let start = self.pos;
        while self.pos < self.bytes.len() {
            let b = self.bytes[self.pos];
            if b == b'\\' {
                self.pos += 1;
                let Some(ch) = self.src.get(self.pos..).and_then(|s| s.chars().next()) else {
                    return Err(self.err("unterminated escape in PEG character class"));
                };
                self.pos += ch.len_utf8();
            } else if b == b']' {
                let body = self.src[start..self.pos].to_owned();
                self.pos += 1;
                if body.is_empty() {
                    return Err(self.err("empty PEG character class `[]`"));
                }
                return Ok(PegExpr::CharClass(body));
            } else {
                self.pos += 1;
            }
        }
        Err(self.err("unterminated PEG character class"))
    }
}
