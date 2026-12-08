//! Pure-Rust offline LaTeX-to-HTML5-MathML renderer (`R9-04c` `ZedDoc`).
//!
//! Zero external JS/CDN dependencies. Bounded nesting depth and strictly
//! linear tokenization guarantee safe handling of malformed or adversarial
//! LaTeX inputs without panicking.

#![forbid(unsafe_code)]

use std::fmt::Write as _;

use super::latex_tables::{
    Tok, blackboard_char, env_delimiters, is_named_func, lookup_accent, lookup_big_operator,
    lookup_delimiter, lookup_greek, lookup_mathvariant, lookup_operator, lookup_space,
    push_tok_text, push_xml_escaped, tokenize_latex,
};

const MAX_LATEX_DEPTH: usize = 32;

/// Renders a LaTeX math expression into an HTML5 `<math>` MathML element.
#[must_use]
pub fn render_latex_to_mathml(latex: &str, display: bool) -> String {
    let toks = tokenize_latex(latex);
    let mut p = Parser {
        toks: &toks,
        pos: 0,
        display,
    };
    let mut body = String::with_capacity(latex.len().saturating_mul(2).saturating_add(64));
    p.parse_seq(&mut body, 0, StopKind::Eof);
    let mode = if display { "block" } else { "inline" };
    let mut out = String::with_capacity(body.len() + 80);
    let _ = write!(
        out,
        "<math xmlns=\"http://www.w3.org/1998/Math/MathML\" display=\"{mode}\"><mrow>{body}</mrow></math>"
    );
    out
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum StopKind<'a> {
    Eof,
    RBrace,
    RBracket,
    RightDelim,
    EndEnv(&'a str),
}

struct Parser<'a> {
    toks: &'a [Tok<'a>],
    pos: usize,
    display: bool,
}

impl<'a> Parser<'a> {
    fn peek(&self) -> Option<&'a Tok<'a>> {
        self.toks.get(self.pos)
    }

    fn next_tok(&mut self) -> Option<&'a Tok<'a>> {
        let t = self.toks.get(self.pos)?;
        self.pos += 1;
        Some(t)
    }

    fn is_stop(&self, stop: StopKind<'_>) -> bool {
        match (stop, self.peek()) {
            (_, None) => true,
            (StopKind::Eof, _) => false,
            (StopKind::RBrace, Some(Tok::RBrace)) => true,
            (StopKind::RBracket, Some(Tok::RBracket)) => true,
            (StopKind::RightDelim, Some(Tok::Cmd("right"))) => true,
            (StopKind::EndEnv(_), Some(Tok::Cmd("end"))) => true,
            _ => false,
        }
    }

    fn parse_seq(&mut self, out: &mut String, depth: usize, stop: StopKind<'_>) {
        if depth > MAX_LATEX_DEPTH {
            return;
        }
        while !self.is_stop(stop) {
            let start_pos = self.pos;
            self.parse_scripted_atom(out, depth);
            if self.pos == start_pos {
                self.pos += 1;
            }
        }
    }

    fn parse_scripted_atom(&mut self, out: &mut String, depth: usize) {
        let mut base = String::new();
        let use_underover = self.parse_atom(&mut base, depth);
        let mut sub: Option<String> = None;
        let mut sup: Option<String> = None;
        loop {
            match self.peek() {
                Some(Tok::Under) if sub.is_none() => {
                    self.pos += 1;
                    let mut s = String::new();
                    self.parse_arg(&mut s, depth + 1);
                    sub = Some(s);
                }
                Some(Tok::Caret) if sup.is_none() => {
                    self.pos += 1;
                    let mut s = String::new();
                    self.parse_arg(&mut s, depth + 1);
                    sup = Some(s);
                }
                _ => break,
            }
        }
        match (sub, sup) {
            (None, None) => out.push_str(&base),
            (Some(lo), None) => {
                let tag = if use_underover { "munder" } else { "msub" };
                let _ = write!(out, "<{tag}>{base}<mrow>{lo}</mrow></{tag}>");
            }
            (None, Some(hi)) => {
                let tag = if use_underover { "mover" } else { "msup" };
                let _ = write!(out, "<{tag}>{base}<mrow>{hi}</mrow></{tag}>");
            }
            (Some(lo), Some(hi)) => {
                let tag = if use_underover {
                    "munderover"
                } else {
                    "msubsup"
                };
                let _ = write!(
                    out,
                    "<{tag}>{base}<mrow>{lo}</mrow><mrow>{hi}</mrow></{tag}>"
                );
            }
        }
    }

    fn parse_arg(&mut self, out: &mut String, depth: usize) {
        if depth > MAX_LATEX_DEPTH {
            return;
        }
        if matches!(self.peek(), Some(Tok::LBrace)) {
            self.pos += 1;
            self.parse_seq(out, depth + 1, StopKind::RBrace);
            if matches!(self.peek(), Some(Tok::RBrace)) {
                self.pos += 1;
            }
        } else if self.peek().is_some() {
            let _ = self.parse_atom(out, depth + 1);
        }
    }

    fn parse_raw_group_text(&mut self) -> String {
        let mut text = String::new();
        if !matches!(self.peek(), Some(Tok::LBrace)) {
            if let Some(t) = self.next_tok() {
                push_tok_text(&mut text, t);
            }
            return text;
        }
        self.pos += 1;
        let mut nest = 1usize;
        while let Some(t) = self.next_tok() {
            match t {
                Tok::LBrace => {
                    nest += 1;
                    text.push('{');
                }
                Tok::RBrace => {
                    nest -= 1;
                    if nest == 0 {
                        break;
                    }
                    text.push('}');
                }
                other => push_tok_text(&mut text, other),
            }
        }
        text
    }

    fn parse_atom(&mut self, out: &mut String, depth: usize) -> bool {
        if depth > MAX_LATEX_DEPTH {
            return false;
        }
        let Some(tok) = self.next_tok() else {
            return false;
        };
        match tok {
            Tok::LBrace => {
                out.push_str("<mrow>");
                self.parse_seq(out, depth + 1, StopKind::RBrace);
                if matches!(self.peek(), Some(Tok::RBrace)) {
                    self.pos += 1;
                }
                out.push_str("</mrow>");
                false
            }
            Tok::RBrace | Tok::Amp | Tok::RowBreak => false,
            Tok::LBracket => {
                out.push_str("<mo>[</mo>");
                false
            }
            Tok::RBracket => {
                out.push_str("<mo>]</mo>");
                false
            }
            Tok::Caret | Tok::Under => false,
            Tok::Number(n) => {
                out.push_str("<mn>");
                push_xml_escaped(out, n);
                out.push_str("</mn>");
                false
            }
            Tok::Letter(c) => {
                let mut buf = [0u8; 4];
                out.push_str("<mi>");
                push_xml_escaped(out, c.encode_utf8(&mut buf));
                out.push_str("</mi>");
                false
            }
            Tok::Sym(c) => {
                let mut buf = [0u8; 4];
                let s = if *c == '-' {
                    "−"
                } else {
                    c.encode_utf8(&mut buf)
                };
                out.push_str("<mo>");
                push_xml_escaped(out, s);
                out.push_str("</mo>");
                false
            }
            Tok::Cmd(cmd) => self.parse_command(cmd, out, depth),
        }
    }

    fn parse_command(&mut self, cmd: &'a str, out: &mut String, depth: usize) -> bool {
        if let Some((glyph, limits)) = lookup_big_operator(cmd) {
            out.push_str("<mo largeop=\"true\">");
            push_xml_escaped(out, glyph);
            out.push_str("</mo>");
            return limits && self.display;
        }
        match cmd {
            "frac" | "dfrac" | "tfrac" => {
                let mut num = String::new();
                let mut den = String::new();
                self.parse_arg(&mut num, depth + 1);
                self.parse_arg(&mut den, depth + 1);
                let _ = write!(out, "<mfrac><mrow>{num}</mrow><mrow>{den}</mrow></mfrac>");
                return false;
            }
            "binom" | "dbinom" => {
                let mut top = String::new();
                let mut bot = String::new();
                self.parse_arg(&mut top, depth + 1);
                self.parse_arg(&mut bot, depth + 1);
                let _ = write!(
                    out,
                    "<mrow><mo>(</mo><mfrac linethickness=\"0\"><mrow>{top}</mrow><mrow>{bot}</mrow></mfrac><mo>)</mo></mrow>"
                );
                return false;
            }
            "sqrt" => {
                let idx = if matches!(self.peek(), Some(Tok::LBracket)) {
                    self.pos += 1;
                    let mut idx_s = String::new();
                    self.parse_seq(&mut idx_s, depth + 1, StopKind::RBracket);
                    if matches!(self.peek(), Some(Tok::RBracket)) {
                        self.pos += 1;
                    }
                    Some(idx_s)
                } else {
                    None
                };
                let mut body = String::new();
                self.parse_arg(&mut body, depth + 1);
                if let Some(n) = idx {
                    let _ = write!(out, "<mroot><mrow>{body}</mrow><mrow>{n}</mrow></mroot>");
                } else {
                    let _ = write!(out, "<msqrt>{body}</msqrt>");
                }
                return false;
            }
            "left" => {
                self.parse_left_right(out, depth);
                return false;
            }
            "begin" => {
                self.parse_environment(out, depth);
                return false;
            }
            "text" | "textrm" | "mbox" => {
                let raw = self.parse_raw_group_text();
                out.push_str("<mtext>");
                push_xml_escaped(out, &raw);
                out.push_str("</mtext>");
                return false;
            }
            "operatorname" => {
                let raw = self.parse_raw_group_text();
                out.push_str("<mo>");
                push_xml_escaped(out, &raw);
                out.push_str("</mo>");
                return false;
            }
            _ => {}
        }
        self.parse_simple_command(cmd, out, depth)
    }

    fn parse_simple_command(&mut self, cmd: &'a str, out: &mut String, depth: usize) -> bool {
        if let Some(variant) = lookup_mathvariant(cmd) {
            let raw = self.parse_raw_group_text();
            if cmd == "mathbb" {
                out.push_str("<mi mathvariant=\"double-struck\">");
                for ch in raw.chars() {
                    let mapped = blackboard_char(ch).unwrap_or(ch);
                    let mut b = [0u8; 4];
                    push_xml_escaped(out, mapped.encode_utf8(&mut b));
                }
                out.push_str("</mi>");
            } else {
                let _ = write!(out, "<mi mathvariant=\"{variant}\">");
                push_xml_escaped(out, &raw);
                out.push_str("</mi>");
            }
            return false;
        }
        if let Some((glyph, is_under, stretchy)) = lookup_accent(cmd) {
            let mut base = String::new();
            self.parse_arg(&mut base, depth + 1);
            let tag = if is_under { "munder" } else { "mover" };
            let st = if stretchy { "true" } else { "false" };
            let _ = write!(
                out,
                "<{tag} accent=\"true\"><mrow>{base}</mrow><mo stretchy=\"{st}\">{glyph}</mo></{tag}>"
            );
            return false;
        }
        if let Some(w) = lookup_space(cmd) {
            let _ = write!(out, "<mspace width=\"{w}\"/>");
            return false;
        }
        if let Some(g) = lookup_greek(cmd) {
            let _ = write!(out, "<mi>{g}</mi>");
            return false;
        }
        if is_named_func(cmd) {
            let _ = write!(out, "<mi mathvariant=\"normal\">{cmd}</mi>");
            return false;
        }
        if let Some(op) = lookup_operator(cmd) {
            out.push_str("<mo>");
            push_xml_escaped(out, op);
            out.push_str("</mo>");
            return false;
        }
        if let Some(d) = lookup_delimiter(cmd) {
            out.push_str("<mo>");
            push_xml_escaped(out, d);
            out.push_str("</mo>");
            return false;
        }
        // Graceful fallback for unknown commands: emit escaped `<mi>`.
        out.push_str("<mi>\\");
        push_xml_escaped(out, cmd);
        out.push_str("</mi>");
        false
    }

    fn read_delim(&mut self) -> String {
        match self.next_tok() {
            Some(Tok::Sym('.')) | None => String::new(),
            Some(Tok::Sym(c)) => c.to_string(),
            Some(Tok::LBracket) => "[".to_owned(),
            Some(Tok::RBracket) => "]".to_owned(),
            Some(Tok::Cmd(c)) => lookup_delimiter(c).unwrap_or(c).to_owned(),
            Some(other) => {
                let mut s = String::new();
                push_tok_text(&mut s, other);
                s
            }
        }
    }

    fn parse_left_right(&mut self, out: &mut String, depth: usize) {
        let open = self.read_delim();
        let mut inner = String::new();
        self.parse_seq(&mut inner, depth + 1, StopKind::RightDelim);
        let close = if matches!(self.peek(), Some(Tok::Cmd("right"))) {
            self.pos += 1;
            self.read_delim()
        } else {
            String::new()
        };
        out.push_str("<mrow>");
        if !open.is_empty() {
            out.push_str("<mo stretchy=\"true\">");
            push_xml_escaped(out, &open);
            out.push_str("</mo>");
        }
        out.push_str(&inner);
        if !close.is_empty() {
            out.push_str("<mo stretchy=\"true\">");
            push_xml_escaped(out, &close);
            out.push_str("</mo>");
        }
        out.push_str("</mrow>");
    }

    fn parse_environment(&mut self, out: &mut String, depth: usize) {
        let env_name = self.parse_raw_group_text();
        let (open, close) = env_delimiters(&env_name).unwrap_or(("", ""));
        let mut rows: Vec<Vec<String>> = vec![vec![String::new()]];
        while !self.is_stop(StopKind::EndEnv(&env_name)) {
            match self.peek() {
                Some(Tok::Amp) => {
                    self.pos += 1;
                    if let Some(row) = rows.last_mut() {
                        row.push(String::new());
                    }
                }
                Some(Tok::RowBreak) => {
                    self.pos += 1;
                    rows.push(vec![String::new()]);
                }
                _ => {
                    let start = self.pos;
                    if let Some(cell) = rows.last_mut().and_then(|r| r.last_mut()) {
                        self.parse_scripted_atom(cell, depth + 1);
                    }
                    if self.pos == start {
                        self.pos += 1;
                    }
                }
            }
        }
        if matches!(self.peek(), Some(Tok::Cmd("end"))) {
            self.pos += 1;
            let _ = self.parse_raw_group_text();
        }
        out.push_str("<mrow>");
        if !open.is_empty() {
            out.push_str("<mo stretchy=\"true\">");
            push_xml_escaped(out, open);
            out.push_str("</mo>");
        }
        out.push_str("<mtable>");
        for row in rows {
            if row.len() == 1 && row[0].is_empty() {
                continue;
            }
            out.push_str("<mtr>");
            for cell in row {
                let _ = write!(out, "<mtd><mrow>{cell}</mrow></mtd>");
            }
            out.push_str("</mtr>");
        }
        out.push_str("</mtable>");
        if !close.is_empty() {
            out.push_str("<mo stretchy=\"true\">");
            push_xml_escaped(out, close);
            out.push_str("</mo>");
        }
        out.push_str("</mrow>");
    }
}
