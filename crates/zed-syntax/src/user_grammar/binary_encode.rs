//! Strictly iterative `O(N)` canonical binary serializer (`serialize_bytes`)
//! enforcing relational `length(f)` and `tagged(f, ...)` consistency.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::binary_bits::BitWriter;
use super::compile::{BinaryItemPlan, BinaryRulePlan, CompiledUserGrammar, UserRuleId};
use super::error::GrammarExecError;
use super::ir::GrammarMode;
use super::value::{ParsedDocument, ParsedNode, ParsedValueId};

enum EncTask<'a> {
    Rule {
        rule: UserRuleId,
        val: ParsedValueId,
    },
    Item {
        item: &'a BinaryItemPlan,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
    },
    ListNext {
        elem: &'a BinaryItemPlan,
        items_end: u32,
        next_idx: u32,
    },
}

impl CompiledUserGrammar {
    /// Deterministically serializes a [`ParsedDocument`] to canonical binary bytes.
    pub fn serialize_bytes(&self, doc: &ParsedDocument) -> Result<Vec<u8>, GrammarExecError> {
        if self.mode != GrammarMode::Binary {
            return Err(GrammarExecError::ModeMismatch {
                grammar_mode: self.mode,
                requested_mode: GrammarMode::Binary,
            });
        }
        let root_name = doc.sym_str(doc.root_rule);
        let Some(root_id) = self.rule_id(root_name) else {
            return Err(GrammarExecError::UnknownRule {
                name: root_name.to_owned(),
            });
        };
        let mut writer = BitWriter::new();
        self.encode_rule_iterative(root_id, doc.root, doc, &mut writer)?;
        Ok(writer.bytes)
    }

    fn encode_rule_iterative(
        &self,
        root_id: UserRuleId,
        root_val: ParsedValueId,
        doc: &ParsedDocument,
        writer: &mut BitWriter,
    ) -> Result<(), GrammarExecError> {
        let mut tasks = vec![EncTask::Rule {
            rule: root_id,
            val: root_val,
        }];
        while let Some(task) = tasks.pop() {
            match task {
                EncTask::Rule { rule, val } => {
                    let Some(BinaryRulePlan::Struct(items)) =
                        self.binary_plans[rule.0 as usize].as_ref()
                    else {
                        return Err(GrammarExecError::SerializeMismatch {
                            rule: self.rule_name(rule).to_owned(),
                            detail: "missing binary struct plan".to_owned(),
                        });
                    };
                    for item in items.iter().rev() {
                        tasks.push(EncTask::Item {
                            item,
                            val,
                            struct_ctx: Some(val),
                        });
                    }
                }
                EncTask::ListNext {
                    elem,
                    items_end,
                    next_idx,
                } => {
                    if next_idx >= items_end {
                        continue;
                    }
                    let Some(&v) = doc.items.get(next_idx as usize) else {
                        return Err(GrammarExecError::SerializeMismatch {
                            rule: "list".to_owned(),
                            detail: "list item index out of bounds".to_owned(),
                        });
                    };
                    if next_idx + 1 < items_end {
                        tasks.push(EncTask::ListNext {
                            elem,
                            items_end,
                            next_idx: next_idx + 1,
                        });
                    }
                    tasks.push(EncTask::Item {
                        item: elem,
                        val: v,
                        struct_ctx: None,
                    });
                }
                EncTask::Item {
                    item,
                    val,
                    struct_ctx,
                } => self.encode_item(item, val, struct_ctx, doc, writer, &mut tasks)?,
            }
        }
        Ok(())
    }

    fn encode_item<'a>(
        &'a self,
        item: &'a BinaryItemPlan,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        doc: &ParsedDocument,
        writer: &mut BitWriter,
        tasks: &mut Vec<EncTask<'a>>,
    ) -> Result<(), GrammarExecError> {
        match item {
            BinaryItemPlan::AtOffset { byte_offset, inner } => {
                Self::encode_at_offset(*byte_offset, inner, val, struct_ctx, writer, tasks)
            }
            BinaryItemPlan::BytesLit { start, len } => self.encode_bytes_lit(*start, *len, writer),
            BinaryItemPlan::Scalar {
                field,
                scalar,
                bits,
                endian,
                bitorder,
                ..
            } => self.encode_scalar(
                *field, *scalar, *bits, *endian, *bitorder, val, struct_ctx, doc, writer,
            ),
            BinaryItemPlan::RuleRef { field, rule } => {
                let target = resolve_field_val(self, doc, *field, val, struct_ctx)?;
                tasks.push(EncTask::Rule {
                    rule: *rule,
                    val: target,
                });
                Ok(())
            }
            BinaryItemPlan::CountedRepeat {
                field,
                count_field,
                min_count,
                elem,
                ..
            } => self.encode_counted(
                *field,
                *count_field,
                *min_count,
                elem,
                val,
                struct_ctx,
                doc,
                tasks,
            ),
            BinaryItemPlan::TaggedUnion {
                field,
                tag_field,
                sorted_tags,
                alts,
            } => self.encode_tagged(
                *field,
                *tag_field,
                sorted_tags,
                alts,
                val,
                struct_ctx,
                doc,
                tasks,
            ),
            BinaryItemPlan::TerminatedBytes { field, sentinel } => {
                self.encode_terminated(*field, *sentinel, val, struct_ctx, doc, writer)
            }
        }
    }

    fn encode_at_offset<'a>(
        byte_offset: u64,
        inner: &'a BinaryItemPlan,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        writer: &BitWriter,
        tasks: &mut Vec<EncTask<'a>>,
    ) -> Result<(), GrammarExecError> {
        if writer.bit_pos() != byte_offset.saturating_mul(8) {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "at".to_owned(),
                detail: format!("expected bit offset {}", byte_offset.saturating_mul(8)),
            });
        }
        tasks.push(EncTask::Item {
            item: inner,
            val,
            struct_ctx,
        });
        Ok(())
    }

    fn encode_bytes_lit(
        &self,
        start: u32,
        len: u32,
        writer: &mut BitWriter,
    ) -> Result<(), GrammarExecError> {
        let slice = &self.lit_bytes[start as usize..(start + len) as usize];
        if !writer.write_bytes(slice) {
            return Err(GrammarExecError::SerializeMismatch {
                rule: "bytes".to_owned(),
                detail: "unaligned byte literal write".to_owned(),
            });
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "scalar encoder resolves struct field and writes binary bits"
    )]
    fn encode_scalar(
        &self,
        field: SymId,
        scalar: super::ir::ScalarType,
        bits: u16,
        endian: super::ir::Endianness,
        bitorder: super::ir::BitOrder,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        doc: &ParsedDocument,
        writer: &mut BitWriter,
    ) -> Result<(), GrammarExecError> {
        let target = resolve_field_val(self, doc, field, val, struct_ctx)?;
        let Some(ParsedNode::Scalar(sv)) = doc.node(target) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "expected Scalar node".to_owned(),
            });
        };
        if !writer.write_scalar(sv, scalar, bits, endian, bitorder) {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "scalar variant mismatch".to_owned(),
            });
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "counted repeat serializer verifies relational count field, min_count, and schedules element tasks"
    )]
    fn encode_counted<'a>(
        &'a self,
        field: SymId,
        count_field: SymId,
        min_count: usize,
        elem: &'a BinaryItemPlan,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        doc: &ParsedDocument,
        tasks: &mut Vec<EncTask<'a>>,
    ) -> Result<(), GrammarExecError> {
        let list_val = resolve_field_val(self, doc, field, val, struct_ctx)?;
        let Some(ParsedNode::List {
            items_start,
            items_len,
        }) = doc.node(list_val)
        else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "expected List node for counted repeat".to_owned(),
            });
        };
        if (items_len as usize) < min_count {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "non-empty counted repeat requires at least 1 item".to_owned(),
            });
        }
        if let Some(sid) = struct_ctx
            && let Some(cf_val) = doc.field_by_name(sid, self.sym_str(count_field))
            && let Some(ParsedNode::Scalar(sv)) = doc.node(cf_val)
            && sv.as_i64() != Some(i64::from(items_len))
        {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "list count does not equal relational length field".to_owned(),
            });
        }
        if items_len > 0 {
            let Some(items_end) = items_start.checked_add(items_len) else {
                return Err(GrammarExecError::SerializeMismatch {
                    rule: self.sym_str(field).to_owned(),
                    detail: "list item range overflow".to_owned(),
                });
            };
            tasks.push(EncTask::ListNext {
                elem,
                items_end,
                next_idx: items_start,
            });
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "tagged union serializer verifies tag-branch agreement and pushes selected branch task"
    )]
    fn encode_tagged<'a>(
        &'a self,
        field: SymId,
        tag_field: SymId,
        sorted_tags: &[(i64, u32)],
        alts: &'a [BinaryItemPlan],
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        doc: &ParsedDocument,
        tasks: &mut Vec<EncTask<'a>>,
    ) -> Result<(), GrammarExecError> {
        let u_val = resolve_field_val(self, doc, field, val, struct_ctx)?;
        let Some(ParsedNode::Union {
            alt_index, inner, ..
        }) = doc.node(u_val)
        else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "expected Union node for tagged field".to_owned(),
            });
        };
        let Some(alt_plan) = alts.get(alt_index as usize) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "tagged branch index out of range".to_owned(),
            });
        };
        if let Some(sid) = struct_ctx
            && let Some(tf_val) = doc.field_by_name(sid, self.sym_str(tag_field))
            && let Some(ParsedNode::Scalar(sv)) = doc.node(tf_val)
        {
            let matched_alt = sv.as_i64().and_then(|tag_num| {
                sorted_tags
                    .binary_search_by_key(&tag_num, |&(t, _)| t)
                    .ok()
                    .map(|i| sorted_tags[i].1)
            });
            if matched_alt != Some(alt_index) {
                return Err(GrammarExecError::SerializeMismatch {
                    rule: self.sym_str(field).to_owned(),
                    detail: "tagged union branch disagrees with tag field".to_owned(),
                });
            }
        }
        tasks.push(EncTask::Item {
            item: alt_plan,
            val: inner,
            struct_ctx: None,
        });
        Ok(())
    }

    fn encode_terminated(
        &self,
        field: SymId,
        sentinel: u8,
        val: ParsedValueId,
        struct_ctx: Option<ParsedValueId>,
        doc: &ParsedDocument,
        writer: &mut BitWriter,
    ) -> Result<(), GrammarExecError> {
        let b_val = resolve_field_val(self, doc, field, val, struct_ctx)?;
        let Some(slice) = doc.byte_slice(b_val) else {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "expected Bytes node".to_owned(),
            });
        };
        if slice.contains(&sentinel) {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "terminated byte payload contains sentinel byte".to_owned(),
            });
        }
        if !writer.write_bytes(slice) || !writer.write_bytes(&[sentinel]) {
            return Err(GrammarExecError::SerializeMismatch {
                rule: self.sym_str(field).to_owned(),
                detail: "unaligned terminated bytes write".to_owned(),
            });
        }
        Ok(())
    }
}

fn resolve_field_val(
    grammar: &CompiledUserGrammar,
    doc: &ParsedDocument,
    field: SymId,
    val: ParsedValueId,
    struct_ctx: Option<ParsedValueId>,
) -> Result<ParsedValueId, GrammarExecError> {
    match struct_ctx {
        Some(sid) => {
            let fname = grammar.sym_str(field);
            doc.field_by_name(sid, fname)
                .ok_or_else(|| GrammarExecError::SerializeMismatch {
                    rule: fname.to_owned(),
                    detail: format!("missing binary field `{fname}`"),
                })
        }
        None => Ok(val),
    }
}
