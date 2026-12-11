//! Deterministic `ZUG1` bytecode encoder translating a verified
//! [`zed_syntax::user_grammar::UserGrammarSpec`] + [`GrammarVerifyReport`] into
//! the zero-compiler-dependency wire table executed by `zed-rt::user_grammar_rt`
//! (`R7-03b/user-grammar`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::user_grammar::{
    CharClass, Endianness, GExpr, GExprId, GrammarFacet, GrammarMode, GrammarVerifyReport,
    RepeatKind, RuleKind, ScalarType, UserGrammarSpec,
};

/// Four-byte magic prefix matching `zed_rt::ZUG1_MAGIC`.
const ZUG1_MAGIC: &[u8; 4] = b"ZUG1";

/// Encodes a verified `UserGrammarSpec` into a compact `ZUG1` bytecode blob
/// mapping every captured field and `#syntaxError` / `pos` / `expected` / `#none`
/// atom to the unit's exact [`Interner`] [`SymId`]s.
pub(crate) fn encode_zug1(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    unit_interner: &Interner,
    meta_syms: (SymId, SymId, SymId, SymId),
) -> Option<Vec<u8>> {
    let (syntax_err_sym, pos_sym, expected_sym, none_sym) = meta_syms;
    let mut rule_idx_by_name: FastHashMap<&str, u32> = FastHashMap::default();
    for (idx, r) in spec.rules.iter().enumerate() {
        rule_idx_by_name.insert(spec.sym_str(r.name), u32::try_from(idx).ok()?);
    }

    let mut out = Vec::with_capacity(256 + spec.exprs.len() * 16);
    out.extend_from_slice(ZUG1_MAGIC);
    out.push(match report.mode {
        GrammarMode::Text => 0,
        GrammarMode::Binary => 1,
    });
    push_u32(&mut out, syntax_err_sym.0);
    push_u32(&mut out, pos_sym.0);
    push_u32(&mut out, expected_sym.0);
    push_u32(&mut out, none_sym.0);

    encode_rules(spec, report, unit_interner, &mut out)?;
    let (children, tags) = encode_exprs(spec, &rule_idx_by_name, unit_interner, &mut out)?;
    push_u32(&mut out, u32::try_from(children.len()).ok()?);
    for c in children {
        push_u32(&mut out, c);
    }
    push_u32(&mut out, u32::try_from(tags.len()).ok()?);
    for t in tags {
        out.extend_from_slice(&t.to_le_bytes());
    }
    Some(out)
}

fn encode_rules(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    unit_interner: &Interner,
    out: &mut Vec<u8>,
) -> Option<()> {
    push_u32(out, u32::try_from(spec.rules.len()).ok()?);
    for (idx, rule) in spec.rules.iter().enumerate() {
        let info = &report.rules[idx];
        let name = spec.sym_str(rule.name);
        push_u16(out, u16::try_from(name.len()).ok()?);
        out.extend_from_slice(name.as_bytes());
        out.push(match info.kind {
            RuleKind::StructPhrase => 0,
            RuleKind::BinaryStruct => 1,
            RuleKind::Token => 2,
            RuleKind::Union => 3,
        });
        out.push(u8::from(info.left_recursive));
        push_u32(out, rule.body.0);
        let mut field_syms = collect_rule_field_syms(spec, rule.body, unit_interner);
        field_syms.sort_unstable();
        field_syms.dedup();
        push_u16(out, u16::try_from(field_syms.len()).ok()?);
        for s in field_syms {
            push_u32(out, s);
        }
    }
    Some(())
}

fn encode_exprs(
    spec: &UserGrammarSpec,
    rule_idx_by_name: &FastHashMap<&str, u32>,
    unit_interner: &Interner,
    out: &mut Vec<u8>,
) -> Option<(Vec<u32>, Vec<i64>)> {
    let mut children: Vec<u32> = Vec::new();
    let mut tags: Vec<i64> = Vec::new();
    push_u32(out, u32::try_from(spec.exprs.len()).ok()?);
    for expr in &spec.exprs {
        encode_single_expr(
            spec,
            expr,
            rule_idx_by_name,
            unit_interner,
            &mut children,
            &mut tags,
            out,
        )?;
    }
    Some((children, tags))
}

fn encode_single_expr(
    spec: &UserGrammarSpec,
    expr: &GExpr,
    rule_idx_by_name: &FastHashMap<&str, u32>,
    unit_interner: &Interner,
    children: &mut Vec<u32>,
    tags: &mut Vec<i64>,
    out: &mut Vec<u8>,
) -> Option<()> {
    match expr {
        GExpr::Literal(s) => {
            out.push(0);
            push_u16(out, u16::try_from(s.len()).ok()?);
            out.extend_from_slice(s.as_bytes());
        }
        GExpr::BytesLit(b) => {
            out.push(1);
            push_u16(out, u16::try_from(b.len()).ok()?);
            out.extend_from_slice(b);
        }
        GExpr::CharClass(cc) => {
            out.push(2);
            out.push(match cc {
                CharClass::Alpha => 0,
                CharClass::Digit => 1,
                CharClass::Alnum => 2,
                CharClass::Space => 3,
                CharClass::Any => 4,
            });
        }
        GExpr::Scalar(sc) => {
            out.push(3);
            out.push(encode_scalar(*sc));
        }
        GExpr::RuleRef(sym) => {
            out.push(4);
            push_u32(out, *rule_idx_by_name.get(spec.sym_str(*sym))?);
        }
        GExpr::Seq { start, len } | GExpr::Choice { start, len } => {
            out.push(if matches!(expr, GExpr::Seq { .. }) {
                5
            } else {
                6
            });
            let cstart = u32::try_from(children.len()).ok()?;
            let slice = spec.child_slice(*start, *len);
            children.extend(slice.iter().map(|c| c.0));
            push_u32(out, cstart);
            push_u16(out, u16::try_from(slice.len()).ok()?);
        }
        GExpr::Item {
            capture,
            primary,
            repeat,
            sep,
            facets_start,
            facets_len,
        } => encode_item(
            spec,
            (
                *capture,
                *primary,
                *repeat,
                *sep,
                *facets_start,
                *facets_len,
            ),
            unit_interner,
            tags,
            out,
        )?,
    }
    Some(())
}

fn encode_item(
    spec: &UserGrammarSpec,
    parts: (
        Option<SymId>,
        GExprId,
        RepeatKind,
        Option<GExprId>,
        u32,
        u32,
    ),
    unit_interner: &Interner,
    tags: &mut Vec<i64>,
    out: &mut Vec<u8>,
) -> Option<()> {
    let (capture, primary, repeat, sep, facets_start, facets_len) = parts;
    out.push(7);
    let cap_u32 = capture
        .and_then(|s| unit_interner.get(spec.sym_str(s)))
        .map_or(u32::MAX, |s| s.0);
    push_u32(out, cap_u32);
    push_u32(out, primary.0);
    out.push(match repeat {
        RepeatKind::One => 0,
        RepeatKind::ZeroOrMore => 1,
        RepeatKind::OneOrMore => 2,
        RepeatKind::Optional => 3,
    });
    push_u32(out, sep.map_or(u32::MAX, |id| id.0));

    let mut endian = 0u8;
    let mut len_sym = u32::MAX;
    let mut tag_sym = u32::MAX;
    let mut tags_start = 0u32;
    let mut tags_len = 0u16;
    for facet in spec.item_facets(facets_start, facets_len) {
        match facet {
            GrammarFacet::Endian(Endianness::Big) => endian = 1,
            GrammarFacet::Endian(Endianness::Little) => endian = 2,
            GrammarFacet::Length(sym) => {
                len_sym = unit_interner
                    .get(spec.sym_str(*sym))
                    .map_or(u32::MAX, |s| s.0);
            }
            GrammarFacet::Tagged {
                tag_field,
                tags: ts,
            } => {
                tag_sym = unit_interner
                    .get(spec.sym_str(*tag_field))
                    .map_or(u32::MAX, |s| s.0);
                tags_start = u32::try_from(tags.len()).ok()?;
                tags_len = u16::try_from(ts.len()).ok()?;
                tags.extend_from_slice(ts);
            }
            _ => {}
        }
    }
    out.push(endian);
    push_u32(out, len_sym);
    push_u32(out, tag_sym);
    push_u32(out, tags_start);
    push_u16(out, tags_len);
    Some(())
}

const fn encode_scalar(sc: ScalarType) -> u8 {
    match sc {
        ScalarType::Int => 0,
        ScalarType::U8 => 1,
        ScalarType::U16 => 2,
        ScalarType::U32 => 3,
        ScalarType::U64 => 4,
        ScalarType::I8 => 5,
        ScalarType::I16 => 6,
        ScalarType::I32 => 7,
        ScalarType::I64 => 8,
        ScalarType::F32 => 9,
        ScalarType::F64 => 10,
        ScalarType::Bool => 11,
    }
}

fn collect_rule_field_syms(
    spec: &UserGrammarSpec,
    root: GExprId,
    unit_interner: &Interner,
) -> Vec<u32> {
    let mut out = Vec::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } | GExpr::Seq { start, len } => {
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item {
                capture: Some(sym), ..
            } => {
                if let Some(usym) = unit_interner.get(spec.sym_str(*sym)) {
                    out.push(usym.0);
                }
            }
            GExpr::Item {
                capture: None,
                primary,
                ..
            } => stack.push(*primary),
            _ => {}
        }
    }
    out
}

fn push_u16(out: &mut Vec<u8>, v: u16) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn push_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}
