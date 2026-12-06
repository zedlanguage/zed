//! Iterative streaming S-expression parser for canonical [`ZirModule`] text format.

use zed_hash::Digest;
use zed_intern::Interner;

use crate::codec_text::TEXT_FORMAT_VERSION;
use crate::codec_text_lex::{TextLexer, parse_int_str};
use crate::codec_text_parse_nodes::{
    parse_const_val, parse_funcs_section, parse_nodes_section, parse_regions_section,
};
use crate::ddg_text::{parse_attached_plans_body, parse_ddg_ranks_body};
use crate::error::CodecError;
use crate::facts::{
    AliasClass, Congruence, CostHint, DomainSummary, EdgeFact, FactAddress, IntInterval, Purity,
    ZirType,
};
use crate::ir::{FuncId, NodeId, RegionId, ValueDef, ValueOrigin, ZirModule};
use crate::keypath_text::parse_keypaths_body;
use crate::remap_text::parse_remaps_body;
use crate::validate::validate_module;

fn expect_head(lex: &mut TextLexer<'_>, kw: &str) -> Result<(), CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw(kw)
}

pub(crate) fn decode_text_impl(
    input: &str,
    interner: &mut Interner,
) -> Result<ZirModule, CodecError> {
    let mut lex = TextLexer::new(input);
    let mut module = ZirModule::new();
    expect_head(&mut lex, "zir-module")?;
    expect_head(&mut lex, "version")?;
    let ver = lex.parse_u32()?;
    if ver != TEXT_FORMAT_VERSION {
        return Err(lex.err(format!("unsupported text format version {ver}")));
    }
    lex.expect_rparen()?;
    expect_head(&mut lex, "entry")?;
    let entry_tok = lex.next_atom()?;
    if entry_tok != "none" {
        let raw = entry_tok
            .strip_prefix('f')
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or_else(|| lex.err(format!("invalid entry `{entry_tok}`")))?;
        module.entry = Some(FuncId(raw));
    }
    lex.expect_rparen()?;

    parse_consts_section(&mut lex, &mut module, interner)?;
    parse_values_section(&mut lex, &mut module, interner)?;
    parse_nodes_section(&mut lex, &mut module, interner)?;
    parse_regions_section(&mut lex, &mut module)?;
    parse_funcs_section(&mut lex, &mut module, interner)?;
    let mut seen_sections = 0u8;
    while lex.peek_lparen() {
        lex.expect_lparen()?;
        match lex.next_atom()? {
            "keypaths" if (seen_sections & 1) == 0 => {
                seen_sections |= 1;
                parse_keypaths_body(&mut lex, &mut module, interner)?;
            }
            "remaps" if (seen_sections & 2) == 0 => {
                seen_sections |= 2;
                parse_remaps_body(&mut lex, &mut module, interner)?;
            }
            "ddg-ranks" if (seen_sections & 4) == 0 => {
                seen_sections |= 4;
                parse_ddg_ranks_body(&mut lex, &mut module)?;
            }
            "attached-plans" if (seen_sections & 8) == 0 => {
                seen_sections |= 8;
                parse_attached_plans_body(&mut lex, &mut module, interner)?;
            }
            other => return Err(lex.err(format!("unexpected trailing section `{other}`"))),
        }
    }

    lex.expect_rparen()?;
    lex.ensure_eof()?;
    validate_module(&module)?;
    Ok(module)
}

fn parse_consts_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    expect_head(lex, "consts")?;
    let mut expected = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let got = lex.parse_prefixed_id('c')?;
        if got != expected {
            return Err(lex.err(format!("expected const id c{expected}, got c{got}")));
        }
        let val = parse_const_val(lex, interner)?;
        lex.expect_rparen()?;
        module.consts.push(val);
        expected += 1;
    }
    lex.expect_rparen()
}

fn parse_values_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    expect_head(lex, "values")?;
    let mut expected = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let got = lex.parse_prefixed_id('v')?;
        if got != expected {
            return Err(lex.err(format!("expected value id v{expected}, got v{got}")));
        }
        expect_head(lex, "region")?;
        let region = RegionId(lex.parse_prefixed_id('r')?);
        lex.expect_rparen()?;
        expect_head(lex, "origin")?;
        let origin = match lex.next_atom()? {
            "param" => ValueOrigin::RegionParam {
                region: RegionId(lex.parse_prefixed_id('r')?),
                index: lex.parse_u32()?,
            },
            "output" => ValueOrigin::NodeOutput {
                node: NodeId(lex.parse_prefixed_id('n')?),
                index: lex.parse_u32()?,
            },
            other => return Err(lex.err(format!("unknown value origin `{other}`"))),
        };
        lex.expect_rparen()?;
        expect_head(lex, "name")?;
        let name = if lex.peek_byte() == Some(b'"') {
            let s = lex.next_string()?;
            Some(interner.intern(&s))
        } else {
            lex.expect_kw("none")?;
            None
        };
        lex.expect_rparen()?;
        let fact = parse_edge_fact(lex, interner)?;
        lex.expect_rparen()?;
        module.values.push(ValueDef {
            region,
            origin,
            name,
        });
        module.edge_facts.push(fact);
        expected += 1;
    }
    lex.expect_rparen()
}

fn parse_edge_fact(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<EdgeFact, CodecError> {
    expect_head(lex, "fact")?;
    let mut fact = EdgeFact::unknown();
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        match lex.next_atom()? {
            "ty" => fact.ty = parse_zir_type(lex, interner)?,
            "domain" => fact.domain = Some(parse_domain_body(lex)?),
            "alias" => fact.alias = parse_alias(lex)?,
            "purity" => {
                fact.purity = match lex.next_atom()? {
                    "pure" => Purity::Pure,
                    "read-only" => Purity::ReadOnly,
                    "impure" => Purity::Impure,
                    other => return Err(lex.err(format!("unknown purity `{other}`"))),
                };
            }
            "cost" => fact.cost = parse_cost(lex)?,
            "addr" => {
                let hex = lex.next_string()?;
                let d = Digest::from_hex(&hex)
                    .map_err(|e| lex.err(format!("invalid fact address hex: {e}")))?;
                fact.fact_addr = Some(FactAddress(d));
            }
            other => return Err(lex.err(format!("unknown edge-fact clause `{other}`"))),
        }
        lex.expect_rparen()?;
    }
    lex.expect_rparen()?;
    Ok(fact)
}

fn parse_domain_body(lex: &mut TextLexer<'_>) -> Result<DomainSummary, CodecError> {
    let mut dom = DomainSummary::default();
    while !lex.peek_rparen() {
        if !lex.peek_lparen() {
            lex.expect_kw("bottom")?;
            dom.is_bottom = true;
            continue;
        }
        lex.expect_lparen()?;
        match lex.next_atom()? {
            "interval" => {
                dom.interval = Some(IntInterval {
                    lo: parse_opt_int(lex)?,
                    hi: parse_opt_int(lex)?,
                })
            }
            "congruence" => {
                dom.congruence = Some(Congruence {
                    rem: lex.parse_int()?,
                    modulus: lex.parse_int()?,
                })
            }
            "set" => {
                let mut items = Vec::new();
                while !lex.peek_rparen() {
                    items.push(lex.parse_int()?);
                }
                dom.finite_set = Some(items);
            }
            other => return Err(lex.err(format!("unknown domain clause `{other}`"))),
        }
        lex.expect_rparen()?;
    }
    Ok(dom)
}

fn parse_opt_int(lex: &mut TextLexer<'_>) -> Result<Option<zed_num::Int>, CodecError> {
    match lex.next_atom()? {
        "none" => Ok(None),
        tok => parse_int_str(tok)
            .map(Some)
            .ok_or_else(|| lex.err(format!("invalid bound `{tok}`"))),
    }
}

fn parse_alias(lex: &mut TextLexer<'_>) -> Result<AliasClass, CodecError> {
    if lex.peek_lparen() {
        expect_head(lex, "region")?;
        let rid = RegionId(lex.parse_prefixed_id('r')?);
        lex.expect_rparen()?;
        return Ok(AliasClass::Region(rid));
    }
    match lex.next_atom()? {
        "unknown" => Ok(AliasClass::Unknown),
        "unique" => Ok(AliasClass::Unique),
        "shared" => Ok(AliasClass::Shared),
        "borrowed" => Ok(AliasClass::Borrowed),
        other => Err(lex.err(format!("unknown alias class `{other}`"))),
    }
}

fn parse_cost(lex: &mut TextLexer<'_>) -> Result<CostHint, CodecError> {
    if lex.peek_lparen() {
        lex.expect_lparen()?;
        let hint = match lex.next_atom()? {
            "const" => CostHint::Constant(lex.parse_u64()?),
            "bounded" => CostHint::Bounded {
                work: lex.parse_u64()?,
                alloc_bytes: lex.parse_u64()?,
            },
            "work-span" => {
                let mut vs = [0u64; 5];
                for v in &mut vs {
                    *v = lex.parse_u64()?;
                }
                if vs[0] > vs[1] || vs[2] > vs[1] || vs[4] > 1 {
                    return Err(lex.err("invalid work-span cost hint"));
                }
                CostHint::WorkSpan {
                    work_lb: vs[0],
                    work_ub: vs[1],
                    depth_ub: vs[2],
                    alloc_bytes_ub: vs[3],
                    super_constant: vs[4] == 1,
                }
            }
            other => return Err(lex.err(format!("unknown cost hint `{other}`"))),
        };
        lex.expect_rparen()?;
        return Ok(hint);
    }
    match lex.next_atom()? {
        "unknown" => Ok(CostHint::Unknown),
        "linear" => Ok(CostHint::Linear),
        "linear-log" => Ok(CostHint::LinearLog),
        other => Err(lex.err(format!("unknown cost hint `{other}`"))),
    }
}

#[derive(Clone, Copy)]
enum UnaryTextType {
    Array,
    Set,
    Range,
}

enum TypeFrame {
    Tuple(Vec<ZirType>),
    Unary(UnaryTextType),
    Map(Option<ZirType>),
    Union(Vec<ZirType>),
    Record(Vec<(zed_intern::SymId, ZirType)>),
    RecordField(zed_intern::SymId),
    FnParams(Vec<ZirType>),
    FnResults {
        params: Vec<ZirType>,
        results: Vec<ZirType>,
    },
}

fn parse_zir_type(lex: &mut TextLexer<'_>, interner: &mut Interner) -> Result<ZirType, CodecError> {
    let mut stack: Vec<TypeFrame> = Vec::new();
    let mut pending = parse_one_type_step(lex, interner, &mut stack)?;

    loop {
        if let Some(ty) = pending.take() {
            match attach_parsed_type(lex, &mut stack, ty)? {
                AttachResult::Done(done) => return Ok(done),
                AttachResult::NextPending(next) => {
                    pending = Some(next);
                    continue;
                }
                AttachResult::Consumed => {}
            }
        }
        let Some(top) = stack.pop() else {
            return Err(lex.err("incomplete type expression"));
        };
        if lex.peek_rparen() {
            pending = finish_rparen_frame(lex, top, &mut stack)?;
            continue;
        }
        if let TypeFrame::Record(fields) = top {
            lex.expect_lparen()?;
            let name = interner.intern(&lex.next_string()?);
            stack.push(TypeFrame::Record(fields));
            stack.push(TypeFrame::RecordField(name));
            pending = parse_one_type_step(lex, interner, &mut stack)?;
            continue;
        }
        stack.push(top);
        pending = parse_one_type_step(lex, interner, &mut stack)?;
    }
}

enum AttachResult {
    Done(ZirType),
    NextPending(ZirType),
    Consumed,
}

fn attach_parsed_type(
    lex: &mut TextLexer<'_>,
    stack: &mut Vec<TypeFrame>,
    ty: ZirType,
) -> Result<AttachResult, CodecError> {
    match stack.last_mut() {
        None => Ok(AttachResult::Done(ty)),
        Some(TypeFrame::Tuple(v) | TypeFrame::Union(v) | TypeFrame::FnParams(v)) => {
            v.push(ty);
            Ok(AttachResult::Consumed)
        }
        Some(TypeFrame::FnResults { results, .. }) => {
            results.push(ty);
            Ok(AttachResult::Consumed)
        }
        Some(TypeFrame::Unary(kind)) => {
            let kind = *kind;
            stack.pop();
            lex.expect_rparen()?;
            let wrapped = match kind {
                UnaryTextType::Array => ZirType::Array(Box::new(ty)),
                UnaryTextType::Set => ZirType::Set(Box::new(ty)),
                UnaryTextType::Range => ZirType::Range(Box::new(ty)),
            };
            Ok(AttachResult::NextPending(wrapped))
        }
        Some(TypeFrame::Map(slot)) => {
            if let Some(k) = slot.take() {
                stack.pop();
                lex.expect_rparen()?;
                Ok(AttachResult::NextPending(ZirType::Map(
                    Box::new(k),
                    Box::new(ty),
                )))
            } else {
                *slot = Some(ty);
                Ok(AttachResult::Consumed)
            }
        }
        Some(TypeFrame::RecordField(_)) => {
            if let Some(TypeFrame::RecordField(name)) = stack.pop() {
                lex.expect_rparen()?;
                if let Some(TypeFrame::Record(fields)) = stack.last_mut() {
                    fields.push((name, ty));
                }
            }
            Ok(AttachResult::Consumed)
        }
        Some(TypeFrame::Record(_)) => {
            Err(lex.err("expected `(\"field\" type)` inside `(record ...)`"))
        }
    }
}

fn finish_rparen_frame(
    lex: &mut TextLexer<'_>,
    top: TypeFrame,
    stack: &mut Vec<TypeFrame>,
) -> Result<Option<ZirType>, CodecError> {
    match top {
        TypeFrame::Tuple(v) => {
            lex.expect_rparen()?;
            Ok(Some(ZirType::Tuple(v)))
        }
        TypeFrame::Union(v) => {
            lex.expect_rparen()?;
            Ok(Some(ZirType::Union(v)))
        }
        TypeFrame::Record(fields) => {
            lex.expect_rparen()?;
            Ok(Some(ZirType::Record(fields)))
        }
        TypeFrame::FnParams(params) => {
            lex.expect_rparen()?;
            expect_head(lex, "results")?;
            stack.push(TypeFrame::FnResults {
                params,
                results: Vec::new(),
            });
            Ok(None)
        }
        TypeFrame::FnResults { params, results } => {
            lex.expect_rparen()?;
            lex.expect_rparen()?;
            Ok(Some(ZirType::Function { params, results }))
        }
        TypeFrame::Unary(_) | TypeFrame::Map(_) | TypeFrame::RecordField(_) => {
            Err(lex.err("expected element type inside compound type"))
        }
    }
}

fn parse_one_type_step(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
    stack: &mut Vec<TypeFrame>,
) -> Result<Option<ZirType>, CodecError> {
    if !lex.peek_lparen() {
        let ty = match lex.next_atom()? {
            "unknown" => ZirType::Unknown,
            "unit" => ZirType::Unit,
            "bool" => ZirType::Bool,
            "int" => ZirType::Int,
            "rat" => ZirType::Rat,
            "f64" => ZirType::F64,
            "f32" => ZirType::F32,
            "str" => ZirType::Str,
            "bytes" => ZirType::Bytes,
            other => return Err(lex.err(format!("unknown primitive type `{other}`"))),
        };
        return Ok(Some(ty));
    }
    lex.expect_lparen()?;
    let frame = match lex.next_atom()? {
        "atom" => {
            let sym = if lex.peek_byte() == Some(b'"') {
                Some(interner.intern(&lex.next_string()?))
            } else {
                lex.expect_kw("any")?;
                None
            };
            lex.expect_rparen()?;
            return Ok(Some(ZirType::Atom(sym)));
        }
        "state" => {
            let s = lex.next_string()?;
            lex.expect_rparen()?;
            return Ok(Some(ZirType::State(interner.intern(&s))));
        }
        "tuple" => TypeFrame::Tuple(Vec::new()),
        "array" => TypeFrame::Unary(UnaryTextType::Array),
        "set" => TypeFrame::Unary(UnaryTextType::Set),
        "range" => TypeFrame::Unary(UnaryTextType::Range),
        "map" => TypeFrame::Map(None),
        "union" => TypeFrame::Union(Vec::new()),
        "record" => TypeFrame::Record(Vec::new()),
        "fn" => {
            expect_head(lex, "params")?;
            TypeFrame::FnParams(Vec::new())
        }
        other => return Err(lex.err(format!("unknown compound type `{other}`"))),
    };
    stack.push(frame);
    Ok(None)
}
