//! Strictly iterative canonical text printer (`serialize_text`) for compiled
//! bijective user grammars (`design/02-02 §7.1`, `design/06-01 §1.7.4`).
//!
//! Emits minimal whitespace (inserting a single ASCII space only when adjacent
//! phrase-level items would re-lex differently), canonical Zed float formatting,
//! and handles `10,000+` deep nested structures with `O(1)` Rust call stack.

#![forbid(unsafe_code)]

use std::fmt::Write;

use super::charset::CharSet256;
use super::compile::{CompiledUserClause, CompiledUserGrammar, UserClauseId, UserRuleId};
use super::error::GrammarExecError;
use super::ir::{GrammarMode, RuleKind};
use super::value::{ParsedDocument, ParsedNode, ParsedValueId, ScalarValue};

#[derive(Clone, Copy, Debug)]
enum PrintTask {
    Rule {
        rule: UserRuleId,
        val: ParsedValueId,
    },
    Clause {
        clause: UserClauseId,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
    },
    ListNext {
        items_start: u32,
        items_end: u32,
        next_idx: u32,
        elem_clause: UserClauseId,
        sep_clause: Option<UserClauseId>,
        skip_ws: bool,
    },
    Boundary(CharSet256),
}

impl CompiledUserGrammar {
    /// Deterministically serializes a [`ParsedDocument`] to canonical text.
    ///
    /// Satisfies `parse_text(root, &serialize_text(&doc)?) == Ok(doc)` for all
    /// verified text grammars (`design/06-01 §1.7.4`).
    pub fn serialize_text(&self, doc: &ParsedDocument) -> Result<String, GrammarExecError> {
        if self.mode != GrammarMode::Text {
            return Err(GrammarExecError::ModeMismatch {
                grammar_mode: self.mode,
                requested_mode: GrammarMode::Text,
            });
        }
        let root_name = doc.sym_str(doc.root_rule);
        let Some(root_id) = self.rule_id(root_name) else {
            return Err(GrammarExecError::UnknownRule {
                name: root_name.to_owned(),
            });
        };
        let mut printer = TextPrinter {
            grammar: self,
            doc,
            out: String::with_capacity(doc.text_pool.len().saturating_add(doc.nodes.len() * 2)),
            tasks: Vec::with_capacity(64),
            pending_continue: None,
        };
        printer.tasks.push(PrintTask::Rule {
            rule: root_id,
            val: doc.root,
        });
        printer.run()?;
        Ok(printer.out)
    }
}

struct TextPrinter<'a> {
    grammar: &'a CompiledUserGrammar,
    doc: &'a ParsedDocument,
    out: String,
    tasks: Vec<PrintTask>,
    pending_continue: Option<CharSet256>,
}

impl TextPrinter<'_> {
    fn emit_str(&mut self, text: &str) {
        if text.is_empty() {
            return;
        }
        if let Some(cont) = self.pending_continue.take()
            && !self.out.is_empty()
            && let Some(first_ch) = text.chars().next()
            && cont.contains_char(first_ch)
        {
            self.out.push(' ');
        }
        self.out.push_str(text);
    }

    fn run(&mut self) -> Result<(), GrammarExecError> {
        while let Some(task) = self.tasks.pop() {
            match task {
                PrintTask::Boundary(cont) => match &mut self.pending_continue {
                    Some(existing) => {
                        let _ = existing.union_with(cont);
                    }
                    None => self.pending_continue = Some(cont),
                },
                PrintTask::Rule { rule, val } => self.print_rule(rule, val)?,
                PrintTask::Clause {
                    clause,
                    val,
                    struct_ctx,
                } => self.print_clause(clause, val, struct_ctx)?,
                PrintTask::ListNext {
                    items_start,
                    items_end,
                    next_idx,
                    elem_clause,
                    sep_clause,
                    skip_ws,
                } => self.print_list_next(
                    items_start,
                    items_end,
                    next_idx,
                    elem_clause,
                    sep_clause,
                    skip_ws,
                ),
            }
        }
        Ok(())
    }

    fn print_rule(
        &mut self,
        rule_id: UserRuleId,
        val: ParsedValueId,
    ) -> Result<(), GrammarExecError> {
        let rule = &self.grammar.rules[rule_id.0 as usize];
        let rname = self.grammar.rule_name(rule_id);
        let Some(node) = self.doc.node(val) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: rname.to_owned(),
                detail: "missing arena value node".to_owned(),
            });
        };
        match (rule.kind, node) {
            (RuleKind::Token, ParsedNode::Token { .. }) => {
                let text = self.doc.token_text(val).unwrap_or("");
                self.emit_str(text);
                Ok(())
            }
            (
                RuleKind::Union,
                ParsedNode::Union {
                    alt_index, inner, ..
                },
            ) => match self.grammar.clauses[rule.body.0 as usize] {
                CompiledUserClause::Choice { start, len, .. } => {
                    if alt_index >= len {
                        return Err(GrammarExecError::SerializeMismatch {
                            rule: rname.to_owned(),
                            detail: format!("union branch {alt_index} out of range 0..{len}"),
                        });
                    }
                    let alt_clause = self.grammar.children[(start + alt_index) as usize];
                    self.tasks.push(PrintTask::Clause {
                        clause: alt_clause,
                        val: inner,
                        struct_ctx: None,
                    });
                    Ok(())
                }
                _ => {
                    self.tasks.push(PrintTask::Clause {
                        clause: rule.body,
                        val: inner,
                        struct_ctx: None,
                    });
                    Ok(())
                }
            },
            (RuleKind::StructPhrase, ParsedNode::Struct { alt_index, .. }) => {
                let body = match self.grammar.clauses[rule.body.0 as usize] {
                    CompiledUserClause::Choice { start, len, .. } => {
                        if alt_index >= len {
                            return Err(GrammarExecError::SerializeMismatch {
                                rule: rname.to_owned(),
                                detail: format!("struct branch {alt_index} out of range 0..{len}"),
                            });
                        }
                        self.grammar.children[(start + alt_index) as usize]
                    }
                    _ => rule.body,
                };
                self.tasks.push(PrintTask::Clause {
                    clause: body,
                    val,
                    struct_ctx: Some(val),
                });
                Ok(())
            }
            _ => Err(GrammarExecError::SerializeMismatch {
                rule: rname.to_owned(),
                detail: "value node kind does not match rule kind".to_owned(),
            }),
        }
    }

    fn print_clause(
        &mut self,
        clause_id: UserClauseId,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
    ) -> Result<(), GrammarExecError> {
        match self.grammar.clauses[clause_id.0 as usize] {
            CompiledUserClause::Literal { start, len } => {
                let bytes = &self.grammar.lit_bytes[start as usize..(start + len) as usize];
                if let Ok(s) = std::str::from_utf8(bytes) {
                    self.emit_str(s);
                }
                Ok(())
            }
            CompiledUserClause::Seq {
                start,
                len,
                skip_ws,
            } => {
                let kids = &self.grammar.children[start as usize..(start + len) as usize];
                for i in (0..kids.len()).rev() {
                    let kid = kids[i];
                    if skip_ws && i + 1 < kids.len() {
                        let cont = self.grammar.clause_continue[kid.0 as usize];
                        self.tasks.push(PrintTask::Boundary(cont));
                    }
                    self.tasks.push(PrintTask::Clause {
                        clause: kid,
                        val,
                        struct_ctx,
                    });
                }
                Ok(())
            }
            CompiledUserClause::Capture { field, inner } => {
                let fname = self.grammar.sym_str(field);
                let target_val = struct_ctx
                    .and_then(|sid| self.doc.field_by_name(sid, fname))
                    .ok_or_else(|| GrammarExecError::SerializeMismatch {
                        rule: fname.to_owned(),
                        detail: format!("missing captured field `{fname}`"),
                    })?;
                self.tasks.push(PrintTask::Clause {
                    clause: inner,
                    val: target_val,
                    struct_ctx: None,
                });
                Ok(())
            }
            CompiledUserClause::RuleRef(rid) => {
                self.tasks.push(PrintTask::Rule { rule: rid, val });
                Ok(())
            }
            CompiledUserClause::Repeat {
                inner,
                min,
                sep,
                skip_ws,
            } => self.print_repeat_clause(inner, min, sep, skip_ws, val),
            CompiledUserClause::Optional(inner) => self.print_optional_clause(inner, val),
            CompiledUserClause::Scalar(_) => self.print_scalar_clause(val),
            CompiledUserClause::Choice { .. }
            | CompiledUserClause::CharClass(_)
            | CompiledUserClause::BytesLit { .. } => self.print_token_fallback(val),
        }
    }

    fn print_repeat_clause(
        &mut self,
        inner: UserClauseId,
        min: u32,
        sep: Option<UserClauseId>,
        skip_ws: bool,
        val: ParsedValueId,
    ) -> Result<(), GrammarExecError> {
        let Some(ParsedNode::List {
            items_start,
            items_len,
        }) = self.doc.node(val)
        else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "list".to_owned(),
                detail: "expected List value for repeated grammar item".to_owned(),
            });
        };
        if items_len < min {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "list".to_owned(),
                detail: format!("list has {items_len} items, minimum required is {min}"),
            });
        }
        if items_len > 0 {
            let Some(items_end) = items_start
                .checked_add(items_len)
                .filter(|&end| (end as usize) <= self.doc.items.len())
            else {
                return Err(GrammarExecError::SerializeMismatch {
                    rule: "list".to_owned(),
                    detail: "list item range out of bounds".to_owned(),
                });
            };
            self.tasks.push(PrintTask::ListNext {
                items_start,
                items_end,
                next_idx: items_start,
                elem_clause: inner,
                sep_clause: sep,
                skip_ws,
            });
        }
        Ok(())
    }

    fn print_optional_clause(
        &mut self,
        inner: UserClauseId,
        val: ParsedValueId,
    ) -> Result<(), GrammarExecError> {
        let Some(ParsedNode::Optional(opt)) = self.doc.node(val) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "optional".to_owned(),
                detail: "expected Optional value for `?` grammar item".to_owned(),
            });
        };
        if let Some(inner_val) = opt {
            self.tasks.push(PrintTask::Clause {
                clause: inner,
                val: inner_val,
                struct_ctx: None,
            });
        }
        Ok(())
    }

    fn print_scalar_clause(&mut self, val: ParsedValueId) -> Result<(), GrammarExecError> {
        let Some(ParsedNode::Scalar(sv)) = self.doc.node(val) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "scalar".to_owned(),
                detail: "expected Scalar value".to_owned(),
            });
        };
        let formatted = format_scalar_canonical(sv);
        self.emit_str(&formatted);
        Ok(())
    }

    fn print_token_fallback(&mut self, val: ParsedValueId) -> Result<(), GrammarExecError> {
        if let Some(text) = self.doc.token_text(val) {
            self.emit_str(text);
            Ok(())
        } else {
            Err(GrammarExecError::SerializeMismatch {
                rule: "token".to_owned(),
                detail: "expected Token text value".to_owned(),
            })
        }
    }

    fn print_list_next(
        &mut self,
        items_start: u32,
        items_end: u32,
        next_idx: u32,
        elem_clause: UserClauseId,
        sep_clause: Option<UserClauseId>,
        skip_ws: bool,
    ) {
        if next_idx >= items_end {
            return;
        }
        let Some(&item_val) = self.doc.items.get(next_idx as usize) else {
            return;
        };
        if next_idx + 1 < items_end {
            self.tasks.push(PrintTask::ListNext {
                items_start,
                items_end,
                next_idx: next_idx + 1,
                elem_clause,
                sep_clause,
                skip_ws,
            });
            if skip_ws {
                let cont = match sep_clause {
                    Some(sc) => self.grammar.clause_continue[sc.0 as usize],
                    None => self.grammar.clause_continue[elem_clause.0 as usize],
                };
                self.tasks.push(PrintTask::Boundary(cont));
            }
            if let Some(sc) = sep_clause {
                self.tasks.push(PrintTask::Clause {
                    clause: sc,
                    val: item_val,
                    struct_ctx: None,
                });
                if skip_ws {
                    let cont = self.grammar.clause_continue[elem_clause.0 as usize];
                    self.tasks.push(PrintTask::Boundary(cont));
                }
            }
        }
        self.tasks.push(PrintTask::Clause {
            clause: elem_clause,
            val: item_val,
            struct_ctx: None,
        });
    }
}

/// Canonical Zed text representation of a [`ScalarValue`].
#[must_use]
pub fn format_scalar_canonical(sv: ScalarValue) -> String {
    match sv {
        ScalarValue::Int(n) => n.to_string(),
        ScalarValue::UInt(n) => n.to_string(),
        ScalarValue::Bool(b) => if b { "true" } else { "false" }.to_owned(),
        ScalarValue::F64Bits(bits) => fmt_canon_f64(f64::from_bits(bits)),
        ScalarValue::F32Bits(bits) => fmt_canon_f64(f64::from(f32::from_bits(bits))),
    }
}

/// Formats an IEEE 754 `f64` canonically per Zed rules (`inf`, `-inf`, `nan`,
/// `-0.0`, `0.0`, fixed notation for `-6..21`, scientific otherwise).
#[must_use]
pub fn fmt_canon_f64(x: f64) -> String {
    if x.is_nan() {
        return "nan".to_owned();
    }
    if x.is_infinite() {
        return if x > 0.0 { "inf" } else { "-inf" }.to_owned();
    }
    if x == 0.0 {
        return if x.is_sign_negative() { "-0.0" } else { "0.0" }.to_owned();
    }
    let sign = if x < 0.0 { "-" } else { "" };
    let sci = format!("{:e}", x.abs());
    let Some((mantissa, exp_str)) = sci.split_once('e') else {
        return format!("{x}");
    };
    let Ok(e10) = exp_str.parse::<i32>() else {
        return format!("{x}");
    };
    let ds: String = mantissa.chars().filter(|&c| c != '.').collect();
    let mut out = String::new();
    if (-6..21).contains(&e10) {
        if e10 >= 0 {
            let int_len = (e10 as usize) + 1;
            let kept = int_len.min(ds.len());
            out.push_str(sign);
            out.push_str(&ds[..kept]);
            for _ in kept..int_len {
                out.push('0');
            }
            out.push('.');
            if ds.len() > int_len {
                out.push_str(&ds[int_len..]);
            } else {
                out.push('0');
            }
            return out;
        }
        out.push_str(sign);
        out.push_str("0.");
        for _ in 0..((-e10 - 1) as usize) {
            out.push('0');
        }
        out.push_str(&ds);
        return out;
    }
    let rest = if ds.len() > 1 { &ds[1..] } else { "0" };
    let _ = write!(out, "{sign}{}.{rest}e{e10}", &ds[..1]);
    out
}
