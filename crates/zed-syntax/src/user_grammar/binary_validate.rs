//! Strictly iterative binary validator (`validate_bytes`) matching `parse_bytes`
//! accept/reject semantics while executing flat fixed-width `length(f)` suffix
//! bounds in `O(1)` and `tagged(f, ...)` unions in `O(log k)` with zero heap
//! allocation on typical nesting depths.

#![forbid(unsafe_code)]

use zed_intern::SymId;

use super::binary::binary_syntax_error;
use super::binary_bits::BitReader;
use super::compile::{BinaryItemPlan, BinaryRulePlan, CompiledUserGrammar, UserRuleId};
use super::error::GrammarExecError;

/// Small-buffer stack avoiding heap allocation up to `N` entries and spilling
/// seamlessly to a `Vec` for deeply nested or wide binary schemas.
struct InlineStack<T: Copy, const N: usize> {
    inline: [T; N],
    len: usize,
    spill: Vec<T>,
}

impl<T: Copy, const N: usize> InlineStack<T, N> {
    #[inline]
    fn new(fill: T) -> Self {
        Self {
            inline: [fill; N],
            len: 0,
            spill: Vec::new(),
        }
    }

    #[inline]
    fn push(&mut self, val: T) {
        if self.len < N {
            self.inline[self.len] = val;
        } else {
            self.spill.push(val);
        }
        self.len += 1;
    }

    #[inline]
    fn pop(&mut self) -> Option<T> {
        if self.len == 0 {
            return None;
        }
        self.len -= 1;
        if self.len < N {
            Some(self.inline[self.len])
        } else {
            self.spill.pop()
        }
    }

    #[inline]
    fn truncate(&mut self, new_len: usize) {
        if new_len < self.len {
            self.spill.truncate(new_len.saturating_sub(N));
            self.len = new_len;
        }
    }

    #[inline]
    const fn len(&self) -> usize {
        self.len
    }

    #[inline]
    fn get(&self, idx: usize) -> T {
        if idx < N {
            self.inline[idx]
        } else {
            self.spill[idx - N]
        }
    }

    #[inline]
    fn last(&self) -> Option<T> {
        (self.len > 0).then(|| self.get(self.len - 1))
    }
}

#[derive(Clone, Copy)]
enum ValTask<'a> {
    Rule(UserRuleId),
    ItemSlice {
        items: &'a [BinaryItemPlan],
        next: usize,
        rule: UserRuleId,
    },
    RepeatElem {
        elem: &'a BinaryItemPlan,
        remaining: usize,
        rule: UserRuleId,
    },
    ExitStruct {
        int_base: usize,
    },
}

struct ValidateState<'a> {
    grammar: &'a CompiledUserGrammar,
    tasks: InlineStack<ValTask<'a>, 32>,
    int_scope: InlineStack<(SymId, i64), 16>,
    scope_bases: InlineStack<usize, 16>,
}

impl CompiledUserGrammar {
    /// Validates `input` bytes against `root_rule` with identical accept/reject
    /// semantics to [`Self::parse_bytes`], running pure fixed-width `length(f)`
    /// suffix bounds in `O(1)` and `tagged(f, ...)` unions in `O(log k)` with
    /// zero heap allocation up to 32 nesting levels and 16 active control fields.
    pub fn validate_bytes(&self, root_rule: &str, input: &[u8]) -> Result<usize, GrammarExecError> {
        let root_id = self.check_binary_entry(root_rule, input.len())?;
        let mut reader = BitReader::new(input);
        let mut st = ValidateState {
            grammar: self,
            tasks: InlineStack::new(ValTask::ExitStruct { int_base: 0 }),
            int_scope: InlineStack::new((SymId(0), 0)),
            scope_bases: InlineStack::new(0),
        };
        st.tasks.push(ValTask::Rule(root_id));
        st.run(&mut reader)?;
        if reader.remaining_bits() != 0 {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "end of input",
                self.rule_name(root_id),
            ));
        }
        Ok(reader.byte_pos())
    }

    /// Performs an `O(log k)` zero-allocation binary-search lookup into a pre-sorted
    /// `tagged(f, ...)` dispatch table on `rule_name`.`field_name`.
    #[must_use]
    pub fn lookup_tagged_alt(&self, rule_name: &str, field_name: &str, tag: i64) -> Option<u32> {
        let rid = self.rule_id(rule_name)?;
        let field_sym = self.interner.get(field_name)?;
        let Some(BinaryRulePlan::Struct(items)) = self.binary_plans[rid.0 as usize].as_ref() else {
            return None;
        };
        for item in items {
            let inner = match item {
                BinaryItemPlan::AtOffset { inner, .. } => inner.as_ref(),
                other => other,
            };
            if let BinaryItemPlan::TaggedUnion {
                field, sorted_tags, ..
            } = inner
                && *field == field_sym
            {
                return sorted_tags
                    .binary_search_by_key(&tag, |&(t, _)| t)
                    .ok()
                    .map(|idx| sorted_tags[idx].1);
            }
        }
        None
    }

    fn is_pure_item(&self, item: &BinaryItemPlan) -> bool {
        match item {
            BinaryItemPlan::Scalar { .. } => true,
            BinaryItemPlan::RuleRef { rule, .. } => {
                self.rules[rule.0 as usize].is_pure_unconstrained_bits
            }
            _ => false,
        }
    }
}

impl<'a> ValidateState<'a> {
    fn run(&mut self, reader: &mut BitReader<'_>) -> Result<(), GrammarExecError> {
        while let Some(task) = self.tasks.pop() {
            match task {
                ValTask::Rule(rid) => self.enter_rule(rid, reader)?,
                ValTask::ItemSlice { items, next, rule } => {
                    if next + 1 < items.len() {
                        self.tasks.push(ValTask::ItemSlice {
                            items,
                            next: next + 1,
                            rule,
                        });
                    }
                    self.validate_item(&items[next], rule, reader)?;
                }
                ValTask::RepeatElem {
                    elem,
                    remaining,
                    rule,
                } => {
                    if remaining > 1 {
                        self.tasks.push(ValTask::RepeatElem {
                            elem,
                            remaining: remaining - 1,
                            rule,
                        });
                    }
                    self.validate_item(elem, rule, reader)?;
                }
                ValTask::ExitStruct { int_base } => {
                    self.int_scope.truncate(int_base);
                    let _ = self.scope_bases.pop();
                }
            }
        }
        Ok(())
    }

    fn enter_rule(
        &mut self,
        rid: UserRuleId,
        reader: &BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let Some(BinaryRulePlan::Struct(items)) =
            self.grammar.binary_plans[rid.0 as usize].as_ref()
        else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "binary struct",
                self.grammar.rule_name(rid),
            ));
        };
        let int_base = self.int_scope.len();
        self.scope_bases.push(int_base);
        self.tasks.push(ValTask::ExitStruct { int_base });
        if !items.is_empty() {
            self.tasks.push(ValTask::ItemSlice {
                items,
                next: 0,
                rule: rid,
            });
        }
        Ok(())
    }

    fn lookup_scope(&self, target: SymId) -> Option<i64> {
        let base = self.scope_bases.last().unwrap_or(0);
        let mut idx = self.int_scope.len();
        while idx > base {
            idx -= 1;
            let (sym, val) = self.int_scope.get(idx);
            if sym == target {
                return Some(val);
            }
        }
        None
    }

    fn validate_item(
        &mut self,
        item: &'a BinaryItemPlan,
        rule: UserRuleId,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let rname = self.grammar.rule_name(rule);
        let core = unwrap_at_offset(item, reader, rname)?;
        match core {
            BinaryItemPlan::BytesLit { start, len } => {
                self.validate_bytes_lit(*start, *len, rname, reader)
            }
            BinaryItemPlan::Scalar {
                field,
                scalar,
                bits,
                endian,
                bitorder,
                record_in_scope,
            } => self.validate_scalar(
                *field,
                *scalar,
                *bits,
                *endian,
                *bitorder,
                *record_in_scope,
                rname,
                reader,
            ),
            BinaryItemPlan::CountedRepeat {
                count_field,
                min_count,
                elem_bit_width,
                elem,
                ..
            } => self.validate_counted(
                *count_field,
                *min_count,
                *elem_bit_width,
                elem,
                rule,
                reader,
            ),
            BinaryItemPlan::TaggedUnion {
                tag_field,
                sorted_tags,
                alts,
                ..
            } => self.validate_tagged(*tag_field, sorted_tags, alts, rule, reader),
            BinaryItemPlan::TerminatedBytes { sentinel, .. } => {
                if reader.read_terminated(*sentinel).is_none() {
                    return Err(binary_syntax_error(
                        reader.byte_pos(),
                        "sentinel byte",
                        rname,
                    ));
                }
                Ok(())
            }
            BinaryItemPlan::RuleRef { rule: sub, .. } => {
                let sub_rule = &self.grammar.rules[sub.0 as usize];
                if sub_rule.is_pure_unconstrained_bits
                    && let Some(bits) = sub_rule.fixed_bit_width
                {
                    skip_bits_exact(reader, bits, rname)
                } else {
                    self.tasks.push(ValTask::Rule(*sub));
                    Ok(())
                }
            }
            BinaryItemPlan::AtOffset { .. } => Ok(()),
        }
    }

    fn validate_bytes_lit(
        &self,
        start: u32,
        len: u32,
        rname: &str,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let expected = &self.grammar.lit_bytes[start as usize..(start + len) as usize];
        if reader.read_exact_bytes(len as usize) != Some(expected) {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "bytes literal",
                rname,
            ));
        }
        Ok(())
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "scalar validator reads typed bits and records control fields into active scope"
    )]
    fn validate_scalar(
        &mut self,
        field: SymId,
        scalar: super::ir::ScalarType,
        bits: u16,
        endian: super::ir::Endianness,
        bitorder: super::ir::BitOrder,
        record_in_scope: bool,
        rname: &str,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let Some(sv) = reader.read_scalar(scalar, bits, endian, bitorder) else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                scalar.as_str(),
                rname,
            ));
        };
        if record_in_scope && let Some(iv) = sv.as_i64() {
            self.int_scope.push((field, iv));
        }
        Ok(())
    }

    fn validate_counted(
        &mut self,
        count_field: SymId,
        min_count: usize,
        elem_bit_width: u64,
        elem: &'a BinaryItemPlan,
        rule: UserRuleId,
        reader: &mut BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let rname = self.grammar.rule_name(rule);
        let count = self
            .lookup_scope(count_field)
            .and_then(|v| usize::try_from(v).ok())
            .ok_or_else(|| binary_syntax_error(reader.byte_pos(), "non-negative count", rname))?;
        if count < min_count {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "non-empty counted repeat",
                rname,
            ));
        }
        let needed = (count as u64).checked_mul(elem_bit_width);
        if needed.is_none_or(|n| n > reader.remaining_bits()) {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "fixed-width counted elements",
                rname,
            ));
        }
        if self.grammar.is_pure_item(elem) {
            return skip_bits_exact(reader, needed.unwrap_or(0), rname);
        }
        if count > 0 {
            self.tasks.push(ValTask::RepeatElem {
                elem,
                remaining: count,
                rule,
            });
        }
        Ok(())
    }

    fn validate_tagged(
        &mut self,
        tag_field: SymId,
        sorted_tags: &[(i64, u32)],
        alts: &'a [BinaryItemPlan],
        rule: UserRuleId,
        reader: &BitReader<'_>,
    ) -> Result<(), GrammarExecError> {
        let rname = self.grammar.rule_name(rule);
        let Some(tag) = self.lookup_scope(tag_field) else {
            return Err(binary_syntax_error(reader.byte_pos(), "tag", rname));
        };
        let Ok(idx) = sorted_tags.binary_search_by_key(&tag, |&(t, _)| t) else {
            return Err(binary_syntax_error(
                reader.byte_pos(),
                "valid union tag",
                rname,
            ));
        };
        let Some(alt_plan) = alts.get(sorted_tags[idx].1 as usize) else {
            return Err(binary_syntax_error(reader.byte_pos(), "branch", rname));
        };
        self.tasks.push(ValTask::RepeatElem {
            elem: alt_plan,
            remaining: 1,
            rule,
        });
        Ok(())
    }
}

fn unwrap_at_offset<'a>(
    item: &'a BinaryItemPlan,
    reader: &BitReader<'_>,
    rname: &str,
) -> Result<&'a BinaryItemPlan, GrammarExecError> {
    match item {
        BinaryItemPlan::AtOffset { byte_offset, inner } => {
            if reader.bit_pos() != byte_offset.saturating_mul(8) {
                return Err(binary_syntax_error(
                    reader.byte_pos(),
                    "fixed offset",
                    rname,
                ));
            }
            Ok(inner.as_ref())
        }
        other => Ok(other),
    }
}

fn skip_bits_exact(
    reader: &mut BitReader<'_>,
    total_bits: u64,
    rname: &str,
) -> Result<(), GrammarExecError> {
    if !reader.skip_bits(total_bits) {
        return Err(binary_syntax_error(
            reader.byte_pos(),
            "binary payload",
            rname,
        ));
    }
    Ok(())
}
