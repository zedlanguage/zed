//! Linear-time multi-record text error recovery (`parse_text_recovering`) and
//! structured `#syntaxError(pos:, expected:, open:)` assembly.

#![forbid(unsafe_code)]

use super::compile::{CompiledUserGrammar, UserRuleId};
use super::engine::TextVm;
use super::engine_leaf::{DiagCollector, byte_to_codepoint_offset};
use super::error::{GrammarExecError, GrammarSyntaxError};
use super::ir::GrammarMode;
use super::value::{RecoveredBatch, RecoveredRecord};

impl CompiledUserGrammar {
    /// Parses a multi-record text stream split by `sync_delim` (e.g. `b'\n'`) with
    /// strictly linear `O(N)` recovery: malformed records emit structured
    /// `#syntaxError(pos:, expected:, open:)` without blocking later records.
    pub fn parse_text_recovering(
        &self,
        root_rule: &str,
        input: &str,
        sync_delim: u8,
    ) -> Result<RecoveredBatch, GrammarExecError> {
        if !sync_delim.is_ascii() {
            return Err(GrammarExecError::InvalidSyncDelimiter { byte: sync_delim });
        }
        if self.mode != GrammarMode::Text {
            return Err(GrammarExecError::ModeMismatch {
                grammar_mode: self.mode,
                requested_mode: GrammarMode::Text,
            });
        }
        if self.rule_id(root_rule).is_none() {
            return Err(GrammarExecError::UnknownRule {
                name: root_rule.to_owned(),
            });
        }
        let mut records = Vec::new();
        let mut ok_count = 0usize;
        let mut error_count = 0usize;
        let bytes = input.as_bytes();
        let mut start = 0usize;
        let mut idx = 0usize;
        while start < bytes.len() {
            let mut end = start;
            while end < bytes.len() && bytes[end] != sync_delim {
                end += 1;
            }
            let raw_end = if sync_delim == b'\n' && end > start && bytes[end - 1] == b'\r' {
                end - 1
            } else {
                end
            };
            let segment = &input[start..raw_end];
            let outcome = match self.parse_text(root_rule, segment) {
                Ok(doc) => {
                    ok_count += 1;
                    Ok(doc)
                }
                Err(GrammarExecError::Syntax(err)) => {
                    error_count += 1;
                    Err(err)
                }
                Err(other) => return Err(other),
            };
            records.push(RecoveredRecord {
                index: idx,
                stream_byte_offset: start,
                outcome,
            });
            idx += 1;
            start = if end < bytes.len() { end + 1 } else { end };
        }
        Ok(RecoveredBatch {
            records,
            ok_count,
            error_count,
        })
    }

    pub(super) fn collect_syntax_error(
        &self,
        root_id: UserRuleId,
        input: &str,
        target_byte: usize,
        partial_end: Option<usize>,
    ) -> GrammarSyntaxError {
        let mut diag_vm = TextVm::new(self, input, Some(DiagCollector::new(target_byte)));
        let _ = diag_vm.run_root(root_id);
        let (mut expected, open_ids) = match diag_vm.diag {
            Some(d) => (d.expected, d.open),
            None => (Vec::new(), Vec::new()),
        };
        if partial_end == Some(target_byte) {
            expected.push("end of input".to_owned());
        }
        expected.sort();
        expected.dedup();
        let open = open_ids
            .into_iter()
            .map(|rid| self.rule_name(rid).to_owned())
            .collect();
        GrammarSyntaxError {
            pos: byte_to_codepoint_offset(input, target_byte),
            byte_pos: target_byte,
            expected,
            open,
        }
    }
}
