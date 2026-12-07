//! Iterative clause lowering from [`UserGrammarSpec`] expressions into flat
//! [`CompiledUserClause`] arena entries.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::charset::CharSet256;
use super::compile::{CompiledUserClause, CompiledUserGrammar, UserClauseId, UserRuleId};
use super::ir::{GExpr, GExprId, RepeatKind, UserGrammarSpec};
use super::verify::GrammarVerifyReport;

enum LowerStep {
    Enter {
        id: GExprId,
        record_alt: bool,
    },
    FinishChoice {
        expr_id: GExprId,
        count: usize,
        record_alt: bool,
    },
    FinishSeq {
        expr_id: GExprId,
        count: usize,
    },
    FinishItem {
        expr_id: GExprId,
        capture: Option<SymId>,
        repeat: RepeatKind,
        has_sep: bool,
    },
}

impl CompiledUserGrammar {
    pub(super) fn lower_expr_iterative(
        &mut self,
        spec: &UserGrammarSpec,
        report: &GrammarVerifyReport,
        root: GExprId,
        skip_ws: bool,
        record_top_alt: bool,
    ) -> UserClauseId {
        let mut work = vec![LowerStep::Enter {
            id: root,
            record_alt: record_top_alt,
        }];
        let mut results: Vec<UserClauseId> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                LowerStep::Enter { id, record_alt } => {
                    self.lower_enter(spec, report, id, record_alt, &mut work, &mut results);
                }
                LowerStep::FinishChoice {
                    expr_id,
                    count,
                    record_alt,
                } => {
                    let cid = self.finish_choice(report, expr_id, count, record_alt, &mut results);
                    results.push(cid);
                }
                LowerStep::FinishSeq { expr_id, count } => {
                    let cid = self.finish_seq(report, expr_id, count, skip_ws, &mut results);
                    results.push(cid);
                }
                LowerStep::FinishItem {
                    expr_id,
                    capture,
                    repeat,
                    has_sep,
                } => {
                    let cid = self.finish_item(
                        report,
                        expr_id,
                        capture,
                        repeat,
                        has_sep,
                        skip_ws,
                        &mut results,
                    );
                    results.push(cid);
                }
            }
        }
        results.pop().unwrap_or(UserClauseId(0))
    }

    fn finish_choice(
        &mut self,
        report: &GrammarVerifyReport,
        expr_id: GExprId,
        count: usize,
        record_alt: bool,
        results: &mut Vec<UserClauseId>,
    ) -> UserClauseId {
        let base = results.len().saturating_sub(count);
        let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(count).unwrap_or(u32::MAX);
        let mut seen_first = CharSet256::empty();
        for &cid in &results[base..] {
            let f = self.clause_first[cid.0 as usize];
            if seen_first.intersects(f) {
                self.use_memo = true;
            }
            seen_first.union_with(f);
        }
        self.children.extend(results.drain(base..));
        self.push_clause(
            CompiledUserClause::Choice {
                start,
                len,
                record_alt,
            },
            report.expr_first[expr_id.0 as usize],
            report.expr_nullable[expr_id.0 as usize],
            report.expr_continue[expr_id.0 as usize],
        )
    }

    fn finish_seq(
        &mut self,
        report: &GrammarVerifyReport,
        expr_id: GExprId,
        count: usize,
        skip_ws: bool,
        results: &mut Vec<UserClauseId>,
    ) -> UserClauseId {
        let base = results.len().saturating_sub(count);
        let start = u32::try_from(self.children.len()).unwrap_or(u32::MAX);
        let len = u32::try_from(count).unwrap_or(u32::MAX);
        self.children.extend(results.drain(base..));
        self.push_clause(
            CompiledUserClause::Seq {
                start,
                len,
                skip_ws,
            },
            report.expr_first[expr_id.0 as usize],
            report.expr_nullable[expr_id.0 as usize],
            report.expr_continue[expr_id.0 as usize],
        )
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "item lowering wraps repeat/optional/capture clauses from results stack"
    )]
    fn finish_item(
        &mut self,
        report: &GrammarVerifyReport,
        expr_id: GExprId,
        capture: Option<SymId>,
        repeat: RepeatKind,
        has_sep: bool,
        skip_ws: bool,
        results: &mut Vec<UserClauseId>,
    ) -> UserClauseId {
        let sep = if has_sep { results.pop() } else { None };
        let inner = results.pop().unwrap_or(UserClauseId(0));
        let f = report.expr_first[expr_id.0 as usize];
        let n = report.expr_nullable[expr_id.0 as usize];
        let c = report.expr_continue[expr_id.0 as usize];
        let body = match (repeat, sep) {
            (RepeatKind::One, None) => inner,
            (RepeatKind::One, Some(s)) => self.push_repeat(inner, 1, Some(s), skip_ws, f, n, c),
            (RepeatKind::ZeroOrMore, sep_opt) => {
                self.push_repeat(inner, 0, sep_opt, skip_ws, f, n, c)
            }
            (RepeatKind::OneOrMore, sep_opt) => {
                self.push_repeat(inner, 1, sep_opt, skip_ws, f, n, c)
            }
            (RepeatKind::Optional, _) => {
                if self.clause_contains_rule_ref(inner) {
                    self.use_memo = true;
                }
                self.push_clause(CompiledUserClause::Optional(inner), f, n, c)
            }
        };
        if let Some(field) = capture {
            self.push_clause(CompiledUserClause::Capture { field, inner: body }, f, n, c)
        } else {
            body
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "emits a compiled repeat clause with Packrat memoization enabled on recursive refs"
    )]
    fn push_repeat(
        &mut self,
        inner: UserClauseId,
        min: u32,
        sep: Option<UserClauseId>,
        skip_ws: bool,
        f: CharSet256,
        n: bool,
        c: CharSet256,
    ) -> UserClauseId {
        let sep_has_ref = match sep {
            Some(s) => self.clause_contains_rule_ref(s),
            None => false,
        };
        if self.clause_contains_rule_ref(inner) || sep_has_ref {
            self.use_memo = true;
        }
        self.push_clause(
            CompiledUserClause::Repeat {
                inner,
                min,
                sep,
                skip_ws,
            },
            f,
            n,
            c,
        )
    }

    fn lower_enter(
        &mut self,
        spec: &UserGrammarSpec,
        report: &GrammarVerifyReport,
        id: GExprId,
        record_alt: bool,
        work: &mut Vec<LowerStep>,
        results: &mut Vec<UserClauseId>,
    ) {
        let f = report.expr_first[id.0 as usize];
        let n = report.expr_nullable[id.0 as usize];
        let c = report.expr_continue[id.0 as usize];
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => {
                let kids = spec.child_slice(*start, *len);
                work.push(LowerStep::FinishChoice {
                    expr_id: id,
                    count: kids.len(),
                    record_alt,
                });
                push_children_rev(kids, work);
            }
            GExpr::Seq { start, len } => {
                let kids = spec.child_slice(*start, *len);
                work.push(LowerStep::FinishSeq {
                    expr_id: id,
                    count: kids.len(),
                });
                push_children_rev(kids, work);
            }
            GExpr::Item {
                capture,
                primary,
                repeat,
                sep,
                ..
            } => {
                work.push(LowerStep::FinishItem {
                    expr_id: id,
                    capture: *capture,
                    repeat: *repeat,
                    has_sep: sep.is_some(),
                });
                if let Some(s) = sep {
                    work.push(LowerStep::Enter {
                        id: *s,
                        record_alt: false,
                    });
                }
                work.push(LowerStep::Enter {
                    id: *primary,
                    record_alt: false,
                });
            }
            GExpr::Literal(s) => {
                let (start, len) = self.push_bytes(s.as_bytes());
                results.push(self.push_clause(CompiledUserClause::Literal { start, len }, f, n, c));
            }
            GExpr::BytesLit(b) => {
                let (start, len) = self.push_bytes(b);
                results.push(self.push_clause(
                    CompiledUserClause::BytesLit { start, len },
                    f,
                    n,
                    c,
                ));
            }
            GExpr::CharClass(cc) => {
                results.push(self.push_clause(CompiledUserClause::CharClass(*cc), f, n, c));
            }
            GExpr::Scalar(sc) => {
                results.push(self.push_clause(CompiledUserClause::Scalar(*sc), f, n, c));
            }
            GExpr::RuleRef(sym) => {
                let rid = self.rule_id_by_sym(*sym).unwrap_or(UserRuleId(0));
                results.push(self.push_clause(CompiledUserClause::RuleRef(rid), f, n, c));
            }
        }
    }

    fn clause_contains_rule_ref(&self, root: UserClauseId) -> bool {
        let mut stack = vec![root];
        while let Some(cid) = stack.pop() {
            match self.clauses[cid.0 as usize] {
                CompiledUserClause::RuleRef(_) => return true,
                CompiledUserClause::Choice { start, len, .. }
                | CompiledUserClause::Seq { start, len, .. } => {
                    let s = start as usize;
                    let e = s + len as usize;
                    stack.extend_from_slice(&self.children[s..e]);
                }
                CompiledUserClause::Capture { inner, .. } | CompiledUserClause::Optional(inner) => {
                    stack.push(inner)
                }
                CompiledUserClause::Repeat { inner, sep, .. } => {
                    stack.push(inner);
                    if let Some(s) = sep {
                        stack.push(s);
                    }
                }
                CompiledUserClause::Literal { .. }
                | CompiledUserClause::CharClass(_)
                | CompiledUserClause::Scalar(_)
                | CompiledUserClause::BytesLit { .. } => {}
            }
        }
        false
    }
}

fn push_children_rev(kids: &[GExprId], work: &mut Vec<LowerStep>) {
    for &k in kids.iter().rev() {
        work.push(LowerStep::Enter {
            id: k,
            record_alt: false,
        });
    }
}
