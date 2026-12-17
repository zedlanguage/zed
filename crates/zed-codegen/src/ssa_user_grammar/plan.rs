//! Compile-time specialization planner for constant `ZUG1` user-grammar tables.
//!
//! Validates that a `(RtGrammarProgram, rule_idx)` target is a deterministic,
//! non-cyclic, linear-scan binary or text rule suitable for direct Cranelift SSA
//! lowering, returning `None` for any unsupported/dynamic/backtracking construct
//! so lowering falls back cleanly to the C-ABI runtime interpreter.

#![forbid(unsafe_code)]

use zed_rt::user_grammar_rt::{
    RtCharClass, RtEndian, RtGExpr, RtGrammarProgram, RtRepeatKind, RtRuleKind, RtScalarType,
};

/// Maximum binary struct size specialized onto a stack buffer (bytes).
pub(super) const MAX_BIN_STRUCT_BYTES: usize = 4096;
/// Maximum rule expansion depth when flattening text `Token` `RuleRef`s.
const MAX_TEXT_DEPTH: usize = 16;
/// Maximum linear steps allowed in a specialized text plan.
const MAX_TEXT_STEPS: usize = 128;

/// Single fixed-offset step inside a specialized `StructBinary` plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum BinStep {
    /// Fixed raw byte literal at `offset`.
    BytesLit {
        offset: usize,
        bytes: Vec<u8>,
        capture_sym: Option<u32>,
    },
    /// Fixed-width binary scalar at `offset`.
    Scalar {
        offset: usize,
        scalar: RtScalarType,
        endian: RtEndian,
        capture_sym: Option<u32>,
    },
}

/// Validated fixed-size plan for a `StructBinary` rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct BinaryStructPlan {
    /// Exact serialized wire byte length.
    pub(super) total_bytes: usize,
    /// Ordered wire steps in declaration order.
    pub(super) steps: Vec<BinStep>,
    /// Captured `(field_sym, step_idx)` sorted strictly ascending by `field_sym`.
    pub(super) sorted_fields: Vec<(u32, usize)>,
}

/// Repetition kind supported in a linear-scan `Token` sub-expression.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum TextRepeat {
    /// Exactly one ASCII character.
    Once,
    /// Zero or more ASCII characters (`*`).
    ZeroOrMore,
    /// One or more ASCII characters (`+`).
    OneOrMore,
}

/// Single linear-scan step inside a specialized text parse plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TextStep {
    /// Skip zero or more ASCII whitespace bytes (`[ \t\r\n]`).
    SkipWs,
    /// Match exact UTF-8 literal bytes.
    Literal(Vec<u8>),
    /// Match an ASCII character class (`Alpha | Digit | Alnum | Space`).
    CharClass { cc: RtCharClass, repeat: TextRepeat },
    /// Record start byte offset for field slot `slot_idx`.
    CaptureStart(usize),
    /// Record end byte offset for field slot `slot_idx`.
    CaptureEnd(usize),
}

/// Validated linear-scan plan for a deterministic text `StructPhrase` or `Token` rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct TextParsePlan {
    /// `true` for `StructPhrase` (returns sorted `Record`), `false` for `Token` (`Utf8String`).
    pub(super) returns_record: bool,
    /// Ordered scan steps from byte offset `0` to `byte_len`.
    pub(super) steps: Vec<TextStep>,
    /// Captured field symbol IDs in capture-slot order.
    pub(super) capture_syms: Vec<u32>,
    /// `(field_sym, slot_idx)` sorted strictly ascending by `field_sym`.
    pub(super) sorted_fields: Vec<(u32, usize)>,
}

/// Single step inside a deterministic text serialization plan.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TextSerStep {
    /// Emit constant UTF-8 literal bytes.
    Lit(Vec<u8>),
    /// Emit string field stored at sorted-record index `rec_idx`.
    Field(usize),
}

/// Validated plan for deterministic `GrammarSerialize` in `RtGrammarMode::Text`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum TextSerPlan {
    /// Direct `Token` rule: validates `SmallString` / `RopeLeaf` and returns it.
    Token,
    /// Deterministic `StructPhrase` rule emitting literals and string fields.
    Phrase {
        /// Expected sorted field symbols matching the `Record` layout.
        sorted_syms: Vec<u32>,
        /// Ordered serialization steps with canonical word-boundary spacing.
        steps: Vec<TextSerStep>,
    },
}

/// Returns the fixed byte width of a binary scalar wire type.
pub(super) const fn scalar_byte_len(sc: RtScalarType) -> usize {
    match sc {
        RtScalarType::U8 | RtScalarType::I8 | RtScalarType::Bool => 1,
        RtScalarType::U16 | RtScalarType::I16 => 2,
        RtScalarType::U32 | RtScalarType::I32 | RtScalarType::F32 => 4,
        RtScalarType::Int | RtScalarType::U64 | RtScalarType::I64 | RtScalarType::F64 => 8,
    }
}

/// Attempts to build a specialized fixed-width [`BinaryStructPlan`].
pub(super) fn plan_binary_struct(
    prog: &RtGrammarProgram,
    rule_idx: u32,
) -> Option<BinaryStructPlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if rule.kind != RtRuleKind::StructBinary || rule.is_lr {
        return None;
    }
    let child_ids: Vec<u32> = match &prog.exprs[rule.root_expr as usize] {
        RtGExpr::Seq { start, len } => {
            let s = *start as usize;
            prog.children[s..s + usize::from(*len)].to_vec()
        }
        _ => vec![rule.root_expr],
    };
    let mut offset = 0usize;
    let mut steps = Vec::with_capacity(child_ids.len());
    let mut sorted_fields: Vec<(u32, usize)> = Vec::new();
    for eid in child_ids {
        let (cap, leaf, endian) = unwrap_binary_item(prog, eid)?;
        let step_idx = steps.len();
        match &prog.exprs[leaf as usize] {
            RtGExpr::Scalar(sc) => {
                let width = scalar_byte_len(*sc);
                let next = offset + width;
                if next > MAX_BIN_STRUCT_BYTES {
                    return None;
                }
                steps.push(BinStep::Scalar {
                    offset,
                    scalar: *sc,
                    endian,
                    capture_sym: cap,
                });
                offset = next;
            }
            RtGExpr::BytesLit(bs) => {
                let next = offset + bs.len();
                if next > MAX_BIN_STRUCT_BYTES {
                    return None;
                }
                steps.push(BinStep::BytesLit {
                    offset,
                    bytes: bs.clone(),
                    capture_sym: cap,
                });
                offset = next;
            }
            _ => return None,
        }
        if let Some(sym) = cap {
            sorted_fields.push((sym, step_idx));
        }
    }
    sorted_fields.sort_by_key(|&(sym, _)| sym);
    if sorted_fields.windows(2).any(|w| w[0].0 == w[1].0) {
        return None;
    }
    Some(BinaryStructPlan {
        total_bytes: offset,
        steps,
        sorted_fields,
    })
}

fn unwrap_binary_item(
    prog: &RtGrammarProgram,
    mut eid: u32,
) -> Option<(Option<u32>, u32, RtEndian)> {
    let mut cap = None;
    let mut endian = RtEndian::None;
    for _ in 0..=prog.exprs.len() {
        match &prog.exprs[eid as usize] {
            RtGExpr::Item {
                capture_sym,
                primary,
                repeat,
                sep,
                endian: ie,
                length_field_sym,
                tagged_field_sym,
                ..
            } => {
                if *repeat != RtRepeatKind::Once
                    || sep.is_some()
                    || length_field_sym.is_some()
                    || tagged_field_sym.is_some()
                {
                    return None;
                }
                if cap.is_none() {
                    cap = *capture_sym;
                } else if capture_sym.is_some() {
                    return None;
                }
                if *ie != RtEndian::None {
                    endian = *ie;
                }
                eid = *primary;
            }
            RtGExpr::Scalar(_) | RtGExpr::BytesLit(_) => return Some((cap, eid, endian)),
            _ => return None,
        }
    }
    None
}

/// Attempts to build a deterministic linear-scan [`TextParsePlan`].
pub(super) fn plan_text_parse(prog: &RtGrammarProgram, rule_idx: u32) -> Option<TextParsePlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if rule.is_lr || !matches!(rule.kind, RtRuleKind::StructPhrase | RtRuleKind::Token) {
        return None;
    }
    let is_phrase = rule.kind == RtRuleKind::StructPhrase;
    let mut steps = Vec::new();
    let mut capture_syms = Vec::new();
    if is_phrase {
        steps.push(TextStep::SkipWs);
    }
    flatten_text_expr(
        prog,
        rule.root_expr,
        is_phrase,
        0,
        &mut steps,
        &mut capture_syms,
    )?;
    if is_phrase {
        steps.push(TextStep::SkipWs);
    }
    let mut sorted_fields: Vec<(u32, usize)> = capture_syms
        .iter()
        .enumerate()
        .map(|(slot, &sym)| (sym, slot))
        .collect();
    sorted_fields.sort_by_key(|&(sym, _)| sym);
    if sorted_fields.windows(2).any(|w| w[0].0 == w[1].0) {
        return None;
    }
    Some(TextParsePlan {
        returns_record: is_phrase,
        steps,
        capture_syms,
        sorted_fields,
    })
}

fn flatten_text_expr(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    phrase: bool,
    depth: usize,
    steps: &mut Vec<TextStep>,
    capture_syms: &mut Vec<u32>,
) -> Option<()> {
    if depth > MAX_TEXT_DEPTH || steps.len() >= MAX_TEXT_STEPS {
        return None;
    }
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(s) => {
            if phrase {
                steps.push(TextStep::SkipWs);
            }
            if !s.is_empty() {
                steps.push(TextStep::Literal(s.as_bytes().to_vec()));
            }
            Some(())
        }
        RtGExpr::CharClass(cc) => {
            if *cc == RtCharClass::Any {
                return None;
            }
            steps.push(TextStep::CharClass {
                cc: *cc,
                repeat: TextRepeat::Once,
            });
            Some(())
        }
        RtGExpr::RuleRef(ri) => {
            let sub = &prog.rules[*ri as usize];
            if sub.is_lr || sub.kind != RtRuleKind::Token {
                return None;
            }
            flatten_text_expr(prog, sub.root_expr, false, depth + 1, steps, capture_syms)
        }
        RtGExpr::Seq { start, len } => {
            let s = *start as usize;
            let children = &prog.children[s..s + usize::from(*len)];
            for &ch in children {
                flatten_text_expr(prog, ch, phrase, depth + 1, steps, capture_syms)?;
            }
            Some(())
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep,
            ..
        } => {
            if sep.is_some() {
                return None;
            }
            if phrase {
                steps.push(TextStep::SkipWs);
            }
            match (*repeat, *capture_sym) {
                (RtRepeatKind::Once, Some(sym)) => {
                    let slot = capture_syms.len();
                    capture_syms.push(sym);
                    steps.push(TextStep::CaptureStart(slot));
                    flatten_text_expr(prog, *primary, phrase, depth + 1, steps, capture_syms)?;
                    steps.push(TextStep::CaptureEnd(slot));
                    Some(())
                }
                (RtRepeatKind::Once, None) => {
                    flatten_text_expr(prog, *primary, phrase, depth + 1, steps, capture_syms)
                }
                (RtRepeatKind::OneOrMore | RtRepeatKind::ZeroOrMore, None) if !phrase => {
                    let RtGExpr::CharClass(cc) = &prog.exprs[*primary as usize] else {
                        return None;
                    };
                    if *cc == RtCharClass::Any {
                        return None;
                    }
                    let trep = if *repeat == RtRepeatKind::OneOrMore {
                        TextRepeat::OneOrMore
                    } else {
                        TextRepeat::ZeroOrMore
                    };
                    steps.push(TextStep::CharClass {
                        cc: *cc,
                        repeat: trep,
                    });
                    Some(())
                }
                _ => None,
            }
        }
        _ => None,
    }
}

/// Attempts to build a deterministic [`TextSerPlan`] for `GrammarSerialize`.
pub(super) fn plan_text_serialize(prog: &RtGrammarProgram, rule_idx: u32) -> Option<TextSerPlan> {
    let rule = prog.rules.get(rule_idx as usize)?;
    if rule.is_lr {
        return None;
    }
    if rule.kind == RtRuleKind::Token {
        return Some(TextSerPlan::Token);
    }
    if rule.kind != RtRuleKind::StructPhrase {
        return None;
    }
    let mut raw_steps: Vec<Result<Vec<u8>, u32>> = Vec::new();
    let mut syms = Vec::new();
    collect_text_ser_expr(prog, rule.root_expr, 0, &mut raw_steps, &mut syms)?;
    syms.sort_unstable();
    if syms.windows(2).any(|w| w[0] == w[1]) {
        return None;
    }
    let steps = raw_steps
        .into_iter()
        .map(|item| match item {
            Ok(lit) => Ok(TextSerStep::Lit(lit)),
            Err(sym) => syms.binary_search(&sym).map(TextSerStep::Field),
        })
        .collect::<Result<Vec<_>, _>>()
        .ok()?;
    Some(TextSerPlan::Phrase {
        sorted_syms: syms,
        steps,
    })
}

fn collect_text_ser_expr(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    depth: usize,
    out: &mut Vec<Result<Vec<u8>, u32>>,
    syms: &mut Vec<u32>,
) -> Option<()> {
    if depth > MAX_TEXT_DEPTH || out.len() >= MAX_TEXT_STEPS {
        return None;
    }
    match &prog.exprs[expr_idx as usize] {
        RtGExpr::Literal(s) => {
            if !s.is_empty() {
                out.push(Ok(s.as_bytes().to_vec()));
            }
            Some(())
        }
        RtGExpr::Seq { start, len } => {
            let s = *start as usize;
            let children = &prog.children[s..s + usize::from(*len)];
            for &ch in children {
                collect_text_ser_expr(prog, ch, depth + 1, out, syms)?;
            }
            Some(())
        }
        RtGExpr::Item {
            capture_sym,
            primary,
            repeat,
            sep,
            ..
        } => {
            if *repeat != RtRepeatKind::Once || sep.is_some() {
                return None;
            }
            if let Some(sym) = capture_sym {
                match &prog.exprs[*primary as usize] {
                    RtGExpr::RuleRef(ri)
                        if prog
                            .rules
                            .get(*ri as usize)
                            .is_some_and(|r| r.kind == RtRuleKind::Token) => {}
                    RtGExpr::CharClass(_) => {}
                    _ => return None,
                }
                syms.push(*sym);
                out.push(Err(*sym));
                Some(())
            } else {
                collect_text_ser_expr(prog, *primary, depth + 1, out, syms)
            }
        }
        _ => None,
    }
}
