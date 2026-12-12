//! Strictly iterative `O(N)` binary wire parser (`parse_bytes`)
//! (`design/06-01 §1.7.1–§1.7.3`).

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::binary_bits::BitReader;
use super::compile::{BinaryItemPlan, BinaryRulePlan, CompiledUserGrammar, UserRuleId};
use super::engine_leaf::DocBuilder;
use super::error::{GrammarExecError, GrammarSyntaxError};
use super::ir::GrammarMode;
use super::value::{ParsedDocument, ParsedField, ParsedNode, ParsedValueId};

enum DecTask<'a> {
    Rule(UserRuleId),
    Item(&'a BinaryItemPlan),
    PushFieldFromTop(SymId),
    FinishStruct {
        rule: UserRuleId,
        field_base: usize,
        int_base: usize,
    },
    FinishList {
        field: SymId,
        item_base: usize,
        push_as_field: bool,
    },
    FinishTagged {
        field: SymId,
        alt_index: u32,
        push_as_field: bool,
    },
    RepeatElem {
        elem: &'a BinaryItemPlan,
        remaining: usize,
    },
}

struct DecodeState<'a> {
    grammar: &'a CompiledUserGrammar,
    doc: DocBuilder,
    tasks: Vec<DecTask<'a>>,
    values: Vec<ParsedValueId>,
    struct_fields: Vec<ParsedField>,
    int_scope: Vec<(SymId, i64)>,
    scope_bases: Vec<usize>,
}

impl CompiledUserGrammar {
    /// Parses `input` bytes against `root_rule` in strict binary mode (`design/06-01 §1.7.1`).
    pub fn parse_bytes(
        &self,
        root_rule: &str,
        input: &[u8],
    ) -> Result<ParsedDocument, GrammarExecError> {
        let root_id = self.check_binary_entry(root_rule, input.len())?;
        let mut reader = BitReader::new(input);
        let mut st = DecodeState {
            grammar: self,
            doc: DocBuilder::with_input_hint(0),
            tasks: vec![DecTask::Rule(root_id)],
            values: Vec::new(),
            struct_fields: Vec::new(),
            int_scope: Vec::new(),
            scope_bases: Vec::new(),
        };
        let root = st.run(root_id, &mut reader)?;
        if reader.remaining_bits() != 0 {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "end of input",
                self.rule_name(root_id),
            ));
        }
        Ok(ParsedDocument {
            interner: self.interner.clone(),
            root_rule: self.rules[root_id.0 as usize].name,
            root,
            nodes: st.doc.nodes,
            fields: st.doc.fields,
            items: st.doc.items,
            text_pool: st.doc.text_pool,
            byte_pool: st.doc.byte_pool,
        })
    }

    pub(super) fn check_binary_entry(
        &self,
        root_rule: &str,
        len: usize,
    ) -> Result<UserRuleId, GrammarExecError> {
        if self.mode != GrammarMode::Binary {
            return Err(GrammarExecError::ModeMismatch {
                grammar_mode: self.mode,
                requested_mode: GrammarMode::Binary,
            });
        }
        let Some(root_id) = self.rule_id(root_rule) else {
            return Err(GrammarExecError::UnknownRule {
                name: root_rule.to_owned(),
            });
        };
        if len >= u32::MAX as usize {
            return Err(GrammarExecError::InputTooLarge { len });
        }
        Ok(root_id)
    }
}

impl<'a> DecodeState<'a> {
    fn run(
        &mut self,
        root_id: UserRuleId,
        reader: &mut BitReader<'_>,
    ) -> Result<ParsedValueId, GrammarExecError> {
        while let Some(task) = self.tasks.pop() {
            self.step(task, reader)?;
        }
        let Some(root) = self.values.pop() else {
            return Err(self.field_err(
                reader,
                "binary value",
                self.grammar.rules[root_id.0 as usize].name,
            ));
        };
        Ok(root)
    }

    fn field_err(
        &self,
        reader: &BitReader<'_>,
        expected: &'static str,
        field: SymId,
    ) -> GrammarExecError {
        binary_syntax_error(reader.byte_pos(), expected, self.grammar.sym_str(field))
    }

    fn require_scope_int(
        &self,
        reader: &BitReader<'_>,
        target: SymId,
        field: SymId,
        expected: &'static str,
    ) -> Result<i64, GrammarExecError> {
        let base = self.scope_bases.last().copied().unwrap_or(0);
        let Some(v) = lookup_stack_int(&self.int_scope[base..], target) else {
            return Err(self.field_err(reader, expected, field));
        };
        Ok(v)
    }

    fn step(
        &mut self,
        task: DecTask<'a>,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        match task {
            DecTask::Rule(rid) => self.enter_rule(rid, reader),
            DecTask::PushFieldFromTop(field) => {
                let value = self.values.pop().unwrap_or(ParsedValueId(0));
                self.struct_fields.push(ParsedField { name: field, value });
                Ok(())
            }
            DecTask::FinishStruct {
                rule,
                field_base,
                int_base,
            } => {
                let sym = self.grammar.rules[rule.0 as usize].name;
                let sid = self
                    .doc
                    .alloc_struct(sym, 0, &self.struct_fields[field_base..]);
                self.struct_fields.truncate(field_base);
                self.int_scope.truncate(int_base);
                self.scope_bases.pop();
                self.values.push(sid);
                Ok(())
            }
            DecTask::FinishList {
                field,
                item_base,
                push_as_field,
            } => {
                let lid = self.doc.alloc_list(&self.values[item_base..]);
                self.values.truncate(item_base);
                self.emit_value(field, lid, push_as_field);
                Ok(())
            }
            DecTask::FinishTagged {
                field,
                alt_index,
                push_as_field,
            } => {
                let inner = self.values.pop().unwrap_or(ParsedValueId(0));
                let uid = self.doc.alloc_node(ParsedNode::Union {
                    rule: field,
                    alt_index,
                    inner,
                });
                self.emit_value(field, uid, push_as_field);
                Ok(())
            }
            DecTask::RepeatElem { elem, remaining } => {
                if remaining > 1 {
                    self.tasks.push(DecTask::RepeatElem {
                        elem,
                        remaining: remaining - 1,
                    });
                }
                self.decode_item(elem, reader, false)
            }
            DecTask::Item(item) => self.decode_item(item, reader, true),
        }
    }

    fn emit_value(&mut self, field: SymId, value: ParsedValueId, push_as_field: bool) {
        if push_as_field {
            self.struct_fields.push(ParsedField { name: field, value });
        } else {
            self.values.push(value);
        }
    }

    fn enter_rule(
        &mut self,
        rid: UserRuleId,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let Some(BinaryRulePlan::Struct(items)) =
            self.grammar.binary_plans[rid.0 as usize].as_ref()
        else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "binary struct rule",
                self.grammar.rule_name(rid),
            ));
        };
        let field_base = self.struct_fields.len();
        let int_base = self.int_scope.len();
        self.scope_bases.push(int_base);
        self.tasks.push(DecTask::FinishStruct {
            rule: rid,
            field_base,
            int_base,
        });
        for item in items.iter().rev() {
            self.tasks.push(DecTask::Item(item));
        }
        Ok(())
    }

    fn decode_item(
        &mut self,
        item: &'a BinaryItemPlan,
        reader: &mut BitReader<'_>,
        push_as_field: bool,
    ) -> Result<(), GrammarExecError> {
        let core = match item {
            BinaryItemPlan::AtOffset { byte_offset, inner } => {
                if reader.bit_pos() != byte_offset.saturating_mul(8) {
                    return Err(binary_syntax_error(
                        reader.byte_pos(),
                        "fixed offset",
                        "binary",
                    ));
                }
                inner.as_ref()
            }
            other => other,
        };
        match core {
            BinaryItemPlan::BytesLit { start, len } => self.decode_bytes_lit(*start, *len, reader),
            BinaryItemPlan::Scalar {
                field,
                scalar,
                bits,
                endian,
                bitorder,
                record_in_scope,
            } => self.decode_scalar(
                *field,
                *scalar,
                *bits,
                *endian,
                *bitorder,
                *record_in_scope,
                reader,
                push_as_field,
            ),
            BinaryItemPlan::RuleRef { field, rule } => {
                if push_as_field {
                    self.tasks.push(DecTask::PushFieldFromTop(*field));
                }
                self.tasks.push(DecTask::Rule(*rule));
                Ok(())
            }
            BinaryItemPlan::CountedRepeat {
                field,
                count_field,
                min_count,
                elem_bit_width,
                elem,
            } => self.decode_counted_repeat(
                *field,
                *count_field,
                *min_count,
                *elem_bit_width,
                elem,
                reader,
                push_as_field,
            ),
            BinaryItemPlan::TaggedUnion {
                field,
                tag_field,
                sorted_tags,
                alts,
            } => self.decode_tagged_union(
                *field,
                *tag_field,
                sorted_tags,
                alts,
                reader,
                push_as_field,
            ),
            BinaryItemPlan::TerminatedBytes { field, sentinel } => {
                self.decode_terminated(*field, *sentinel, reader, push_as_field)
            }
            BinaryItemPlan::AtOffset { .. } => Ok(()),
        }
    }

    fn decode_terminated(
        &mut self,
        field: SymId,
        sentinel: u8,
        reader: &mut BitReader<'_>,
        push_as_field: bool,
    ) -> Result<(), GrammarExecError> {
        let Some(slice) = reader.read_terminated(sentinel) else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "sentinel byte",
                self.grammar.sym_str(field),
            ));
        };
        let vid = self.doc.alloc_bytes(slice);
        self.emit_value(field, vid, push_as_field);
        Ok(())
    }

    fn decode_bytes_lit(
        &self,
        start: u32,
        len: u32,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let expected = &self.grammar.lit_bytes[start as usize..(start + len) as usize];
        if reader.read_exact_bytes(len as usize) != Some(expected) {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "bytes literal",
                "binary",
            ));
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "scalar decoder unpacks layout metadata and updates active integer scope"
    )]
    fn decode_scalar(
        &mut self,
        field: SymId,
        scalar: super::ir::ScalarType,
        bits: u16,
        endian: super::ir::Endianness,
        bitorder: super::ir::BitOrder,
        record_in_scope: bool,
        reader: &mut BitReader<'_>,
        push_as_field: bool,
    ) -> Result<(), GrammarExecError> {
        let Some(sv) = reader.read_scalar(scalar, bits, endian, bitorder) else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                scalar.as_str(),
                self.grammar.sym_str(field),
            ));
        };
        if record_in_scope && let Some(iv) = sv.as_i64() {
            self.int_scope.push((field, iv));
        }
        let vid = self.doc.alloc_node(ParsedNode::Scalar(sv));
        self.emit_value(field, vid, push_as_field);
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "counted repeat decoder checks min_count, bit bounds, and pushes element tasks"
    )]
    fn decode_counted_repeat(
        &mut self,
        field: SymId,
        count_field: SymId,
        min_count: usize,
        elem_bit_width: u64,
        elem: &'a BinaryItemPlan,
        reader: &BitReader<'_>,
        push_as_field: bool,
    ) -> Result<(), GrammarExecError> {
        let count_i = self.require_scope_int(reader, count_field, field, "count field")?;
        let Ok(count) = usize::try_from(count_i) else {
            return Err(self.field_err(reader, "non-negative count", field));
        };
        if count < min_count {
            return Err(self.field_err(reader, "non-empty counted repeat", field));
        }
        let needed = (count as u64).checked_mul(elem_bit_width);
        if needed.is_none_or(|n| n > reader.remaining_bits()) {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "fixed-width counted elements",
                self.grammar.sym_str(field),
            ));
        }
        let item_base = self.values.len();
        self.tasks.push(DecTask::FinishList {
            field,
            item_base,
            push_as_field,
        });
        if count > 0 {
            self.tasks.push(DecTask::RepeatElem {
                elem,
                remaining: count,
            });
        }
        Ok(())
    }

    fn decode_tagged_union(
        &mut self,
        field: SymId,
        tag_field: SymId,
        sorted_tags: &[(i64, u32)],
        alts: &'a [BinaryItemPlan],
        reader: &BitReader<'_>,
        push_as_field: bool,
    ) -> Result<(), GrammarExecError> {
        let tag = self.require_scope_int(reader, tag_field, field, "tag field")?;
        let Ok(idx) = sorted_tags.binary_search_by_key(&tag, |&(t, _)| t) else {
            return Err(self.field_err(reader, "known union tag", field));
        };
        let alt_index = sorted_tags[idx].1;
        let Some(alt_plan) = alts.get(alt_index as usize) else {
            return Err(self.field_err(reader, "union branch", field));
        };
        self.tasks.push(DecTask::FinishTagged {
            field,
            alt_index,
            push_as_field,
        });
        self.tasks.push(DecTask::RepeatElem {
            elem: alt_plan,
            remaining: 1,
        });
        Ok(())
    }
}

pub(super) fn lookup_stack_int(buf: &[(SymId, i64)], target: SymId) -> Option<i64> {
    buf.iter()
        .rev()
        .find(|(s, _)| *s == target)
        .map(|&(_, v)| v)
}

pub(super) fn binary_syntax_error(byte_pos: usize, expected: &str, open: &str) -> GrammarExecError {
    GrammarExecError::Syntax(GrammarSyntaxError {
        pos: byte_pos,
        byte_pos,
        expected: vec![expected.to_owned()],
        open: vec![open.to_owned()],
    })
}
