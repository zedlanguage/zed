//! Strictly iterative binary wire parser and canonical serializer for `ZUG1`
//! binary grammars (zero host-stack recursion, cyclic-item & zero-width DoS guards).

#![forbid(unsafe_code)]

use std::collections::BTreeSet;

use super::bitfield::{try_encode_bitfield, try_parse_bitfield};
use super::decode::{decode_bin_scalar, encode_bin_scalar};
use super::print::lookup_field;
use super::{
    RtEndian, RtGExpr, RtGrammarOutcome, RtGrammarProgram, RtGrammarSyntaxError, RtGrammarVal,
    RtRepeatKind,
};

#[derive(Clone, Copy)]
enum RuleChildren {
    Slice(usize, usize),
    Single(u32),
}

impl RuleChildren {
    fn for_rule(prog: &RtGrammarProgram, rule_idx: u32) -> Self {
        let root = prog.rules[rule_idx as usize].root_expr;
        match prog.exprs[root as usize] {
            RtGExpr::Seq { start, len } => Self::Slice(start as usize, usize::from(len)),
            _ => Self::Single(root),
        }
    }

    const fn len(self) -> usize {
        match self {
            Self::Slice(_, len) => len,
            Self::Single(_) => 1,
        }
    }

    fn get(self, prog: &RtGrammarProgram, idx: usize) -> Option<u32> {
        match self {
            Self::Slice(start, len) if idx < len => Some(prog.children[start + idx]),
            Self::Single(e) if idx == 0 => Some(e),
            _ => None,
        }
    }
}

enum ParseFrame {
    Rule {
        rule_idx: u32,
        start_pos: usize,
        children: RuleChildren,
        idx: usize,
        fields: Vec<(u32, RtGrammarVal)>,
        active_cap: Option<u32>,
    },
    Repeat {
        primary: u32,
        endian: RtEndian,
        remaining: usize,
        last_pos: usize,
        items: Vec<RtGrammarVal>,
    },
}

enum PrimaryStep {
    Value(RtGrammarVal),
    EnterRule(u32),
}

enum ItemPush {
    None,
    Rule(u32),
    Repeat(ParseFrame),
}

pub(super) fn parse_bytes_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    input: &[u8],
) -> RtGrammarOutcome {
    if (rule_idx as usize) >= prog.rules.len() {
        return RtGrammarOutcome::Invalid;
    }
    let (mut pos, mut bit_off) = (0usize, 0u8);
    match parse_bin_iter(prog, rule_idx, input, &mut pos, &mut bit_off) {
        Ok(val) if bit_off == 0 && pos == input.len() => RtGrammarOutcome::Ok(val),
        Ok(_) => RtGrammarOutcome::SyntaxError(RtGrammarSyntaxError {
            pos: pos as i64,
            expected: "end of bytes".to_owned(),
        }),
        Err((err_pos, expected)) => RtGrammarOutcome::SyntaxError(RtGrammarSyntaxError {
            pos: err_pos as i64,
            expected,
        }),
    }
}

fn push_rule_frame(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    pos: usize,
    frames: &mut Vec<ParseFrame>,
    active_rules: &mut BTreeSet<(u32, usize)>,
) -> Result<(), (usize, String)> {
    if !active_rules.insert((rule_idx, pos)) {
        return Err((pos, "cyclic binary rule".to_owned()));
    }
    frames.push(ParseFrame::Rule {
        rule_idx,
        start_pos: pos,
        children: RuleChildren::for_rule(prog, rule_idx),
        idx: 0,
        fields: Vec::new(),
        active_cap: None,
    });
    Ok(())
}

fn deliver_parsed_val(
    val: RtGrammarVal,
    pos: usize,
    frames: &mut [ParseFrame],
) -> Result<Option<RtGrammarVal>, (usize, String)> {
    let Some(parent) = frames.last_mut() else {
        return Ok(Some(val));
    };
    match parent {
        ParseFrame::Rule {
            fields, active_cap, ..
        } => {
            if let Some(sym) = active_cap.take() {
                fields.push((sym, val));
            }
        }
        ParseFrame::Repeat {
            remaining,
            last_pos,
            items,
            ..
        } => {
            items.push(val);
            if *remaining > 0 && pos == *last_pos {
                return Err((pos, "zero-width binary repetition".to_owned()));
            }
            *last_pos = pos;
        }
    }
    Ok(None)
}

fn parse_bin_iter(
    prog: &RtGrammarProgram,
    root_rule: u32,
    input: &[u8],
    pos: &mut usize,
    bit_off: &mut u8,
) -> Result<RtGrammarVal, (usize, String)> {
    let (mut frames, mut active_rules) = (Vec::new(), BTreeSet::new());
    push_rule_frame(prog, root_rule, *pos, &mut frames, &mut active_rules)?;
    while let Some(top) = frames.last_mut() {
        let pending = match top {
            ParseFrame::Rule {
                rule_idx,
                start_pos,
                children,
                idx,
                fields,
                active_cap,
            } => {
                if let Some(item_idx) = children.get(prog, *idx) {
                    *idx += 1;
                    step_parse_item(prog, item_idx, input, pos, bit_off, fields, active_cap)?
                } else {
                    let key = (*rule_idx, *start_pos);
                    let mut out_fields = std::mem::take(fields);
                    out_fields.sort_by_key(|(k, _)| *k);
                    active_rules.remove(&key);
                    frames.pop();
                    if let Some(done) =
                        deliver_parsed_val(RtGrammarVal::Record(out_fields), *pos, &mut frames)?
                    {
                        return Ok(done);
                    }
                    ItemPush::None
                }
            }
            ParseFrame::Repeat {
                primary,
                endian,
                remaining,
                last_pos,
                items,
            } => {
                if *remaining == 0 {
                    let out = RtGrammarVal::List(std::mem::take(items));
                    frames.pop();
                    if let Some(done) = deliver_parsed_val(out, *pos, &mut frames)? {
                        return Ok(done);
                    }
                    ItemPush::None
                } else {
                    let (p, e) = (*primary, *endian);
                    *remaining -= 1;
                    match eval_bin_primary(prog, p, e, input, pos)? {
                        PrimaryStep::Value(v) => {
                            items.push(v);
                            if *remaining > 0 && *pos == *last_pos {
                                return Err((*pos, "zero-width binary repetition".to_owned()));
                            }
                            *last_pos = *pos;
                            ItemPush::None
                        }
                        PrimaryStep::EnterRule(ri) => ItemPush::Rule(ri),
                    }
                }
            }
        };
        match pending {
            ItemPush::None => {}
            ItemPush::Rule(ri) => push_rule_frame(prog, ri, *pos, &mut frames, &mut active_rules)?,
            ItemPush::Repeat(frame) => frames.push(frame),
        }
    }
    Err((*pos, "binary rule".to_owned()))
}

fn step_parse_item(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    input: &[u8],
    pos: &mut usize,
    bit_off: &mut u8,
    fields: &mut Vec<(u32, RtGrammarVal)>,
    active_cap: &mut Option<u32>,
) -> Result<ItemPush, (usize, String)> {
    if try_parse_bitfield(&prog.exprs[expr_idx as usize], input, pos, bit_off, fields)? {
        return Ok(ItemPush::None);
    }
    let RtGExpr::Item {
        capture_sym,
        primary,
        repeat,
        endian,
        length_field_sym,
        tagged_field_sym,
        tags_start,
        tags_len,
        ..
    } = prog.exprs[expr_idx as usize]
    else {
        return match eval_bin_primary(prog, expr_idx, RtEndian::None, input, pos)? {
            PrimaryStep::Value(_) => Ok(ItemPush::None),
            PrimaryStep::EnterRule(ri) => Ok(ItemPush::Rule(ri)),
        };
    };
    if let Some(len_sym) = length_field_sym {
        let count =
            find_int_field(fields, len_sym).ok_or_else(|| (*pos, "length field".to_owned()))?;
        let n = usize::try_from(count).map_err(|_| (*pos, "non-negative length".to_owned()))?;
        if n == 0 {
            if let Some(sym) = capture_sym {
                fields.push((sym, RtGrammarVal::List(Vec::new())));
            }
            return Ok(ItemPush::None);
        }
        *active_cap = capture_sym;
        return Ok(ItemPush::Repeat(ParseFrame::Repeat {
            primary,
            endian,
            remaining: n,
            last_pos: *pos,
            items: Vec::with_capacity(n.min(65_536)),
        }));
    }
    let target = if let Some(tag_sym) = tagged_field_sym {
        let tag_val =
            find_int_field(fields, tag_sym).ok_or_else(|| (*pos, "tag field".to_owned()))?;
        let tags = &prog.tags[tags_start as usize..tags_start as usize + usize::from(tags_len)];
        let arm_idx = tags
            .iter()
            .position(|&t| t == tag_val)
            .ok_or_else(|| (*pos, "valid union tag".to_owned()))?;
        select_choice_arm(prog, primary, arm_idx)
            .ok_or_else(|| (*pos, "tagged choice arm".to_owned()))?
    } else if repeat == RtRepeatKind::Once {
        primary
    } else {
        return Err((*pos, "bounded binary repetition".to_owned()));
    };
    match eval_bin_primary(prog, target, endian, input, pos)? {
        PrimaryStep::Value(v) => {
            if let Some(sym) = capture_sym {
                fields.push((sym, v));
            }
            Ok(ItemPush::None)
        }
        PrimaryStep::EnterRule(ri) => {
            *active_cap = capture_sym;
            Ok(ItemPush::Rule(ri))
        }
    }
}

fn unwrap_bin_primary(
    prog: &RtGrammarProgram,
    mut expr_idx: u32,
    mut endian: RtEndian,
) -> Option<(u32, RtEndian)> {
    for _ in 0..=prog.exprs.len() {
        let RtGExpr::Item {
            primary,
            endian: ie,
            ..
        } = prog.exprs[expr_idx as usize]
        else {
            return Some((expr_idx, endian));
        };
        if ie != RtEndian::None {
            endian = ie;
        }
        expr_idx = primary;
    }
    None
}

fn eval_bin_primary(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    endian: RtEndian,
    input: &[u8],
    pos: &mut usize,
) -> Result<PrimaryStep, (usize, String)> {
    let (leaf_idx, eff) = unwrap_bin_primary(prog, expr_idx, endian)
        .ok_or_else(|| (*pos, "cyclic binary item".to_owned()))?;
    match &prog.exprs[leaf_idx as usize] {
        RtGExpr::BytesLit(lit) if input.get(*pos..).is_some_and(|r| r.starts_with(lit)) => {
            *pos += lit.len();
            Ok(PrimaryStep::Value(RtGrammarVal::Bytes(lit.clone())))
        }
        RtGExpr::BytesLit(_) => Err((*pos, "bytes literal".to_owned())),
        RtGExpr::Scalar(sc) => decode_bin_scalar(*sc, eff, input, pos).map(PrimaryStep::Value),
        RtGExpr::RuleRef(ri) => Ok(PrimaryStep::EnterRule(*ri)),
        _ => Err((*pos, "binary primary".to_owned())),
    }
}

enum EncodeTask<'a> {
    Rule(u32, &'a RtGrammarVal),
    Item(u32, &'a [(u32, RtGrammarVal)]),
    Primary(u32, RtEndian, &'a RtGrammarVal),
}

pub(super) fn serialize_bytes_impl(
    prog: &RtGrammarProgram,
    rule_idx: u32,
    val: &RtGrammarVal,
) -> RtGrammarOutcome {
    if (rule_idx as usize) >= prog.rules.len() {
        return RtGrammarOutcome::Invalid;
    }
    let (mut out, mut bit_off) = (Vec::new(), 0u8);
    if encode_bin_iter(prog, rule_idx, val, &mut out, &mut bit_off) && bit_off == 0 {
        RtGrammarOutcome::Ok(RtGrammarVal::Bytes(out))
    } else {
        RtGrammarOutcome::Invalid
    }
}

fn encode_bin_iter(
    prog: &RtGrammarProgram,
    root_rule: u32,
    root_val: &RtGrammarVal,
    out: &mut Vec<u8>,
    bit_off: &mut u8,
) -> bool {
    let mut work = vec![EncodeTask::Rule(root_rule, root_val)];
    while let Some(task) = work.pop() {
        match task {
            EncodeTask::Rule(rule_idx, val) => {
                let RtGrammarVal::Record(fields) = val else {
                    return false;
                };
                let ch = RuleChildren::for_rule(prog, rule_idx);
                for i in (0..ch.len()).rev() {
                    if let Some(expr_idx) = ch.get(prog, i) {
                        work.push(EncodeTask::Item(expr_idx, fields));
                    }
                }
            }
            EncodeTask::Item(expr_idx, fields) => {
                if !push_encode_item(prog, expr_idx, fields, out, bit_off, &mut work) {
                    return false;
                }
            }
            EncodeTask::Primary(expr_idx, endian, val) => {
                let Some((leaf_idx, eff)) = unwrap_bin_primary(prog, expr_idx, endian) else {
                    return false;
                };
                match &prog.exprs[leaf_idx as usize] {
                    RtGExpr::Scalar(sc) if encode_bin_scalar(*sc, eff, val, out) => {}
                    RtGExpr::RuleRef(ri) => work.push(EncodeTask::Rule(*ri, val)),
                    _ => return false,
                }
            }
        }
    }
    true
}

fn push_encode_item<'a>(
    prog: &RtGrammarProgram,
    expr_idx: u32,
    fields: &'a [(u32, RtGrammarVal)],
    out: &mut Vec<u8>,
    bit_off: &mut u8,
    work: &mut Vec<EncodeTask<'a>>,
) -> bool {
    if let Some(ok) = try_encode_bitfield(&prog.exprs[expr_idx as usize], fields, out, bit_off) {
        return ok;
    }
    let RtGExpr::Item {
        capture_sym,
        primary,
        endian,
        length_field_sym,
        tagged_field_sym,
        tags_start,
        tags_len,
        ..
    } = prog.exprs[expr_idx as usize]
    else {
        return emit_bytes_lit(&prog.exprs[expr_idx as usize], out);
    };
    let Some(sym) = capture_sym else {
        return emit_bytes_lit(&prog.exprs[primary as usize], out);
    };
    let Some(fval) = lookup_field(fields, sym) else {
        return false;
    };
    if let Some(len_sym) = length_field_sym {
        let (Some(expected_len), RtGrammarVal::List(items)) =
            (find_int_field(fields, len_sym), fval)
        else {
            return false;
        };
        if items.len() as i64 != expected_len {
            return false;
        }
        for it in items.iter().rev() {
            work.push(EncodeTask::Primary(primary, endian, it));
        }
        return true;
    }
    let target = if let Some(tag_sym) = tagged_field_sym {
        let Some(tag_val) = find_int_field(fields, tag_sym) else {
            return false;
        };
        let tags = &prog.tags[tags_start as usize..tags_start as usize + usize::from(tags_len)];
        let Some(arm_idx) = tags.iter().position(|&t| t == tag_val) else {
            return false;
        };
        let Some(alt_expr) = select_choice_arm(prog, primary, arm_idx) else {
            return false;
        };
        alt_expr
    } else {
        primary
    };
    work.push(EncodeTask::Primary(target, endian, fval));
    true
}

fn emit_bytes_lit(expr: &RtGExpr, out: &mut Vec<u8>) -> bool {
    let RtGExpr::BytesLit(b) = expr else {
        return false;
    };
    out.extend_from_slice(b);
    true
}

fn find_int_field(fields: &[(u32, RtGrammarVal)], sym: u32) -> Option<i64> {
    fields.iter().find_map(|(k, v)| match (*k == sym, v) {
        (true, RtGrammarVal::Int(n)) => Some(*n),
        _ => None,
    })
}

fn select_choice_arm(prog: &RtGrammarProgram, expr_idx: u32, arm_idx: usize) -> Option<u32> {
    let (leaf, _) = unwrap_bin_primary(prog, expr_idx, RtEndian::None)?;
    match prog.exprs[leaf as usize] {
        RtGExpr::Choice { start, len } if arm_idx < usize::from(len) => {
            Some(prog.children[start as usize + arm_idx])
        }
        _ => None,
    }
}
