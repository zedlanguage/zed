//! Canonical, declaration-order-invariant, and interning-order-invariant BLAKE3
//! content addressing for staged user grammars (`DOM_USER_GRAMMAR_PLAN`).

#![forbid(unsafe_code)]

use zed_hash::{Digest, Domain, Hasher};
use zed_syntax::user_grammar::{
    BitOrder, CharClass, Endianness, GExpr, GExprId, GrammarFacet, GrammarMode, RepeatKind,
    RuleKind, ScalarType, UserGrammarSpec,
};

use crate::grammar_mix::DOM_USER_GRAMMAR_PLAN;

const TAG_RULE: u8 = 0x11;
const TAG_CHOICE: u8 = 0x21;
const TAG_SEQ: u8 = 0x22;
const TAG_ITEM: u8 = 0x23;
const TAG_LITERAL: u8 = 0x24;
const TAG_BYTES_LIT: u8 = 0x25;
const TAG_CHAR_CLASS: u8 = 0x26;
const TAG_SCALAR: u8 = 0x27;
const TAG_RULE_REF: u8 = 0x28;

/// Computes a canonical BLAKE3 digest of `spec` independent of top-level rule
/// declaration order and symbol interning IDs, while preserving ordered-choice
/// alternative order inside each rule (`design/02-02 §2.1`).
#[must_use]
pub fn compute_spec_digest(spec: &UserGrammarSpec, mode: GrammarMode) -> Digest {
    let mut rule_digests: Vec<Digest> = spec
        .rules
        .iter()
        .map(|rule| hash_single_rule(spec, rule.name, rule.kind, rule.body))
        .collect();
    rule_digests.sort_unstable();

    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DOM_USER_GRAMMAR_PLAN);
    h.write_tag(match mode {
        GrammarMode::Text => 0x01,
        GrammarMode::Binary => 0x02,
    });
    h.write_u64(rule_digests.len() as u64);
    for d in rule_digests {
        h.write_digest(d);
    }
    h.finish()
}

/// Combines mode, canonical spec digest, parser ZIR digest, and printer ZIR digest
/// into a single authoritative staged-plan BLAKE3 digest.
#[must_use]
pub fn compute_combined_plan_digest(
    mode: GrammarMode,
    spec_digest: Digest,
    parser_zir_digest: Digest,
    printer_zir_digest: Digest,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(DOM_USER_GRAMMAR_PLAN);
    h.write_tag(0xFF);
    h.write_tag(match mode {
        GrammarMode::Text => 0x01,
        GrammarMode::Binary => 0x02,
    });
    h.write_digest(spec_digest);
    h.write_digest(parser_zir_digest);
    h.write_digest(printer_zir_digest);
    h.finish()
}

fn hash_single_rule(
    spec: &UserGrammarSpec,
    name: zed_intern::SymId,
    kind: RuleKind,
    body: GExprId,
) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_RULE);
    h.write_str(spec.sym_str(name));
    h.write_tag(match kind {
        RuleKind::StructPhrase => 0x01,
        RuleKind::Token => 0x02,
        RuleKind::Union => 0x03,
        RuleKind::BinaryStruct => 0x04,
    });
    hash_expr_iterative(spec, body, &mut h);
    h.finish()
}

fn hash_expr_iterative(spec: &UserGrammarSpec, root: GExprId, h: &mut Hasher) {
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        match &spec.exprs[id.0 as usize] {
            GExpr::Choice { start, len } => {
                h.write_tag(TAG_CHOICE);
                h.write_u32(*len);
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Seq { start, len } => {
                h.write_tag(TAG_SEQ);
                h.write_u32(*len);
                for &c in spec.child_slice(*start, *len).iter().rev() {
                    stack.push(c);
                }
            }
            GExpr::Item {
                capture,
                primary,
                repeat,
                sep,
                facets_start,
                facets_len,
            } => {
                hash_item_header(
                    spec,
                    *capture,
                    *repeat,
                    sep.is_some(),
                    *facets_start,
                    *facets_len,
                    h,
                );
                if let Some(s) = sep {
                    stack.push(*s);
                }
                stack.push(*primary);
            }
            GExpr::Literal(s) => {
                h.write_tag(TAG_LITERAL);
                h.write_str(s);
            }
            GExpr::BytesLit(b) => {
                h.write_tag(TAG_BYTES_LIT);
                h.write_bytes(b);
            }
            GExpr::CharClass(cc) => {
                h.write_tag(TAG_CHAR_CLASS);
                h.write_tag(char_class_tag(*cc));
            }
            GExpr::Scalar(sc) => {
                h.write_tag(TAG_SCALAR);
                h.write_tag(scalar_type_tag(*sc));
            }
            GExpr::RuleRef(sym) => {
                h.write_tag(TAG_RULE_REF);
                h.write_str(spec.sym_str(*sym));
            }
        }
    }
}

fn hash_item_header(
    spec: &UserGrammarSpec,
    capture: Option<zed_intern::SymId>,
    repeat: RepeatKind,
    has_sep: bool,
    facets_start: u32,
    facets_len: u32,
    h: &mut Hasher,
) {
    h.write_tag(TAG_ITEM);
    match capture {
        Some(sym) => {
            h.write_bool(true);
            h.write_str(spec.sym_str(sym));
        }
        None => h.write_bool(false),
    }
    h.write_tag(match repeat {
        RepeatKind::One => 0x01,
        RepeatKind::ZeroOrMore => 0x02,
        RepeatKind::OneOrMore => 0x03,
        RepeatKind::Optional => 0x04,
    });
    h.write_bool(has_sep);
    let facets = spec.item_facets(facets_start, facets_len);
    h.write_u32(u32::try_from(facets.len()).unwrap_or(u32::MAX));
    for f in facets {
        hash_facet(spec, f, h);
    }
}

const fn char_class_tag(cc: CharClass) -> u8 {
    match cc {
        CharClass::Alpha => 0x01,
        CharClass::Digit => 0x02,
        CharClass::Alnum => 0x03,
        CharClass::Space => 0x04,
        CharClass::Any => 0x05,
    }
}

const fn scalar_type_tag(sc: ScalarType) -> u8 {
    match sc {
        ScalarType::Int => 0x01,
        ScalarType::Bool => 0x02,
        ScalarType::F64 => 0x03,
        ScalarType::F32 => 0x04,
        ScalarType::U8 => 0x05,
        ScalarType::U16 => 0x06,
        ScalarType::U32 => 0x07,
        ScalarType::U64 => 0x08,
        ScalarType::I8 => 0x09,
        ScalarType::I16 => 0x0A,
        ScalarType::I32 => 0x0B,
        ScalarType::I64 => 0x0C,
    }
}

fn hash_facet(spec: &UserGrammarSpec, facet: &GrammarFacet, h: &mut Hasher) {
    match facet {
        GrammarFacet::Bits(b) => {
            h.write_tag(0x41);
            h.write_u32(u32::from(*b));
        }
        GrammarFacet::Endian(e) => {
            h.write_tag(0x42);
            h.write_tag(match e {
                Endianness::Big => 0x01,
                Endianness::Little => 0x02,
            });
        }
        GrammarFacet::BitOrder(bo) => {
            h.write_tag(0x43);
            h.write_tag(match bo {
                BitOrder::Msb => 0x01,
                BitOrder::Lsb => 0x02,
            });
        }
        GrammarFacet::Length(f) => {
            h.write_tag(0x44);
            h.write_str(spec.sym_str(*f));
        }
        GrammarFacet::Tagged { tag_field, tags } => {
            h.write_tag(0x45);
            h.write_str(spec.sym_str(*tag_field));
            h.write_u64(tags.len() as u64);
            for &t in tags {
                h.write_i64(t);
            }
        }
        GrammarFacet::At(off) => {
            h.write_tag(0x46);
            h.write_u64(*off);
        }
        GrammarFacet::Terminated(b) => {
            h.write_tag(0x47);
            h.write_tag(*b);
        }
        GrammarFacet::HintAlt(w) => {
            h.write_tag(0x48);
            h.write_str(spec.sym_str(*w));
        }
    }
}
