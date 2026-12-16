//! Deterministic `ZUG1` bytecode encoder translating a verified
//! [`zed_syntax::user_grammar::UserGrammarSpec`] + [`GrammarVerifyReport`] into
//! the zero-compiler-dependency wire table executed by `zed-rt::user_grammar_rt`
//! (`R7-03b/user-grammar`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_syntax::user_grammar::{
    BitOrder, CharClass, Endianness, GExpr, GExprId, GrammarFacet, GrammarMode,
    GrammarVerifyReport, RepeatKind, RuleKind, ScalarType, UserGrammarSpec,
};

/// Four-byte magic prefix matching `zed_rt::ZUG1_MAGIC`.
const ZUG1_MAGIC: &[u8; 4] = b"ZUG1";

/// Fail-closed byte buffer tracking integer-narrowing or table-lookup errors
/// without per-site `?` boilerplate.
struct Zug1Buf {
    out: Vec<u8>,
    failed: bool,
}

impl Zug1Buf {
    fn with_capacity(cap: usize) -> Self {
        Self {
            out: Vec::with_capacity(cap),
            failed: false,
        }
    }

    fn push(&mut self, b: u8) {
        self.out.push(b);
    }

    fn extend(&mut self, bytes: &[u8]) {
        self.out.extend_from_slice(bytes);
    }

    fn push_u16(&mut self, v: u16) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }

    fn push_u32(&mut self, v: u32) {
        self.out.extend_from_slice(&v.to_le_bytes());
    }

    fn push_u16_len(&mut self, n: usize) {
        match u16::try_from(n) {
            Ok(v) => self.push_u16(v),
            Err(_) => self.failed = true,
        }
    }

    fn push_u32_len(&mut self, n: usize) {
        match u32::try_from(n) {
            Ok(v) => self.push_u32(v),
            Err(_) => self.failed = true,
        }
    }
}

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
    let mut buf = Zug1Buf::with_capacity(256 + spec.exprs.len() * 16);
    let mut rule_idx_by_name: FastHashMap<&str, u32> = FastHashMap::default();
    for (idx, r) in spec.rules.iter().enumerate() {
        let Ok(ridx) = u32::try_from(idx) else {
            return None;
        };
        rule_idx_by_name.insert(spec.sym_str(r.name), ridx);
    }

    buf.extend(ZUG1_MAGIC);
    buf.push(match report.mode {
        GrammarMode::Text => 0,
        GrammarMode::Binary => 1,
    });
    buf.push_u32(syntax_err_sym.0);
    buf.push_u32(pos_sym.0);
    buf.push_u32(expected_sym.0);
    buf.push_u32(none_sym.0);

    encode_rules(spec, report, unit_interner, &mut buf);
    let (children, tags) = encode_exprs(spec, &rule_idx_by_name, unit_interner, &mut buf);
    buf.push_u32_len(children.len());
    for c in children {
        buf.push_u32(c);
    }
    buf.push_u32_len(tags.len());
    for t in tags {
        buf.extend(&t.to_le_bytes());
    }
    (!buf.failed).then_some(buf.out)
}

fn encode_rules(
    spec: &UserGrammarSpec,
    report: &GrammarVerifyReport,
    unit_interner: &Interner,
    buf: &mut Zug1Buf,
) {
    buf.push_u32_len(spec.rules.len());
    for (idx, rule) in spec.rules.iter().enumerate() {
        let info = &report.rules[idx];
        let name = spec.sym_str(rule.name);
        buf.push_u16_len(name.len());
        buf.extend(name.as_bytes());
        buf.push(match info.kind {
            RuleKind::StructPhrase => 0,
            RuleKind::BinaryStruct => 1,
            RuleKind::Token => 2,
            RuleKind::Union => 3,
        });
        buf.push(u8::from(info.left_recursive));
        buf.push_u32(rule.body.0);
        let mut field_syms = collect_rule_field_syms(spec, rule.body, unit_interner);
        field_syms.sort_unstable();
        field_syms.dedup();
        buf.push_u16_len(field_syms.len());
        for s in field_syms {
            buf.push_u32(s);
        }
    }
}

fn encode_exprs(
    spec: &UserGrammarSpec,
    rule_idx_by_name: &FastHashMap<&str, u32>,
    unit_interner: &Interner,
    buf: &mut Zug1Buf,
) -> (Vec<u32>, Vec<i64>) {
    let mut children: Vec<u32> = Vec::new();
    let mut tags: Vec<i64> = Vec::new();
    buf.push_u32_len(spec.exprs.len());
    for expr in &spec.exprs {
        encode_single_expr(
            spec,
            expr,
            rule_idx_by_name,
            unit_interner,
            &mut children,
            &mut tags,
            buf,
        );
    }
    (children, tags)
}

fn encode_single_expr(
    spec: &UserGrammarSpec,
    expr: &GExpr,
    rule_idx_by_name: &FastHashMap<&str, u32>,
    unit_interner: &Interner,
    children: &mut Vec<u32>,
    tags: &mut Vec<i64>,
    buf: &mut Zug1Buf,
) {
    match expr {
        GExpr::Literal(s) => {
            buf.push(0);
            buf.push_u16_len(s.len());
            buf.extend(s.as_bytes());
        }
        GExpr::BytesLit(b) => {
            buf.push(1);
            buf.push_u16_len(b.len());
            buf.extend(b);
        }
        GExpr::CharClass(cc) => {
            buf.push(2);
            buf.push(match cc {
                CharClass::Alpha => 0,
                CharClass::Digit => 1,
                CharClass::Alnum => 2,
                CharClass::Space => 3,
                CharClass::Any => 4,
            });
        }
        GExpr::Scalar(sc) => {
            buf.push(3);
            buf.push(encode_scalar(*sc));
        }
        GExpr::RuleRef(sym) => {
            buf.push(4);
            match rule_idx_by_name.get(spec.sym_str(*sym)) {
                Some(&ridx) => buf.push_u32(ridx),
                None => buf.failed = true,
            }
        }
        GExpr::Seq { start, len } | GExpr::Choice { start, len } => {
            buf.push(if matches!(expr, GExpr::Seq { .. }) {
                5
            } else {
                6
            });
            buf.push_u32_len(children.len());
            let slice = spec.child_slice(*start, *len);
            children.extend(slice.iter().map(|c| c.0));
            buf.push_u16_len(slice.len());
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
            buf,
        ),
    }
}

struct ItemFacetAttrs<'a> {
    endian: u8,
    len_sym: u32,
    tag_sym: u32,
    tag_vals: Option<&'a [i64]>,
    bits: u8,
    bitorder_lsb: bool,
}

fn collect_item_facets<'a>(
    spec: &'a UserGrammarSpec,
    facets_start: u32,
    facets_len: u32,
    unit_interner: &Interner,
    buf: &mut Zug1Buf,
) -> ItemFacetAttrs<'a> {
    let mut out = ItemFacetAttrs {
        endian: 0,
        len_sym: u32::MAX,
        tag_sym: u32::MAX,
        tag_vals: None,
        bits: 0,
        bitorder_lsb: false,
    };
    for facet in spec.item_facets(facets_start, facets_len) {
        match facet {
            GrammarFacet::Endian(Endianness::Big) => out.endian = 1,
            GrammarFacet::Endian(Endianness::Little) => out.endian = 2,
            GrammarFacet::Bits(b) => match u8::try_from(*b) {
                Ok(v) => out.bits = v,
                Err(_) => buf.failed = true,
            },
            GrammarFacet::BitOrder(BitOrder::Msb) => out.bitorder_lsb = false,
            GrammarFacet::BitOrder(BitOrder::Lsb) => out.bitorder_lsb = true,
            GrammarFacet::Length(sym) => {
                out.len_sym = unit_interner
                    .get(spec.sym_str(*sym))
                    .map_or(u32::MAX, |s| s.0);
            }
            GrammarFacet::Tagged { tag_field, tags } => {
                out.tag_sym = unit_interner
                    .get(spec.sym_str(*tag_field))
                    .map_or(u32::MAX, |s| s.0);
                out.tag_vals = Some(tags.as_slice());
            }
            _ => {}
        }
    }
    out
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
    buf: &mut Zug1Buf,
) {
    let (capture, primary, repeat, sep, facets_start, facets_len) = parts;
    let cap_u32 = capture
        .and_then(|s| unit_interner.get(spec.sym_str(s)))
        .map_or(u32::MAX, |s| s.0);
    let attrs = collect_item_facets(spec, facets_start, facets_len, unit_interner, buf);
    if attrs.bits > 0
        && repeat == RepeatKind::One
        && attrs.endian == 0
        && attrs.len_sym == u32::MAX
        && attrs.tag_sym == u32::MAX
        && let Some(&GExpr::Scalar(sc)) = spec.exprs.get(primary.0 as usize)
    {
        buf.push(8);
        buf.push_u32(cap_u32);
        buf.push(encode_scalar(sc));
        buf.push(attrs.bits);
        buf.push(u8::from(attrs.bitorder_lsb));
        return;
    }
    let (tags_start, tags_len) = match attrs.tag_vals {
        Some(ts) => {
            let start = tags.len();
            tags.extend_from_slice(ts);
            (start, ts.len())
        }
        None => (0, 0),
    };
    buf.push(7);
    buf.push_u32(cap_u32);
    buf.push_u32(primary.0);
    buf.push(match repeat {
        RepeatKind::One => 0,
        RepeatKind::ZeroOrMore => 1,
        RepeatKind::OneOrMore => 2,
        RepeatKind::Optional => 3,
    });
    buf.push_u32(sep.map_or(u32::MAX, |id| id.0));
    buf.push(attrs.endian);
    buf.push_u32(attrs.len_sym);
    buf.push_u32(attrs.tag_sym);
    buf.push_u32_len(tags_start);
    buf.push_u16_len(tags_len);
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
