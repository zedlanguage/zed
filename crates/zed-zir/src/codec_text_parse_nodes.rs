//! S-expression parser helpers for nodes, primitives, regions, and functions.

use zed_intern::Interner;
use zed_span::{BytePos, FileId, Span};

use crate::codec_text_lex::TextLexer;
use crate::error::CodecError;
use crate::ir::{
    ApplyTarget, ConstId, ConstVal, ElseArm, FuncDef, FuncId, IdSpan, Node, NodeId, NodeKind,
    PortOp, PrimOp, Region, RegionId, RegionKind, ValueId, ZirModule, checked_u32,
};

pub(crate) fn parse_nodes_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("nodes")?;
    let mut expected = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let got = lex.parse_prefixed_id('n')?;
        if got != expected {
            return Err(lex.err(format!("expected node id n{expected}, got n{got}")));
        }
        lex.expect_lparen()?;
        lex.expect_kw("region")?;
        let region = RegionId(lex.parse_prefixed_id('r')?);
        lex.expect_rparen()?;

        let span = parse_span(lex)?;
        let inputs = parse_value_list_into_pool(lex, "inputs", &mut module.value_pool)?;
        let outputs = parse_value_list_into_pool(lex, "outputs", &mut module.value_pool)?;
        let kind = parse_node_kind(lex, module, interner)?;
        lex.expect_rparen()?;

        module.nodes.push(Node {
            region,
            kind,
            inputs,
            outputs,
        });
        module.node_spans.push(span);
        expected += 1;
    }
    lex.expect_rparen()
}

fn parse_value_list_into_pool(
    lex: &mut TextLexer<'_>,
    kw: &str,
    pool: &mut Vec<ValueId>,
) -> Result<IdSpan, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw(kw)?;
    let start = checked_u32(pool.len(), "value_pool")?;
    let mut len = 0u32;
    while !lex.peek_rparen() {
        pool.push(ValueId(lex.parse_prefixed_id('v')?));
        len += 1;
    }
    lex.expect_rparen()?;
    Ok(IdSpan::new(start, len))
}

fn parse_node_kind(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<NodeKind, CodecError> {
    lex.expect_lparen()?;
    let kind = match lex.next_atom()? {
        "const" => NodeKind::Const(ConstId(lex.parse_prefixed_id('c')?)),
        "prim" => NodeKind::Prim(parse_prim_op(lex, interner)?),
        "lambda" => {
            let body = RegionId(lex.parse_prefixed_id('r')?);
            let param_count = lex.parse_u32()?;
            let result_count = lex.parse_u32()?;
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            }
        }
        "apply" => {
            let target = match lex.next_atom()? {
                "direct" => ApplyTarget::Direct(FuncId(lex.parse_prefixed_id('f')?)),
                "indirect" => ApplyTarget::Indirect,
                other => return Err(lex.err(format!("unknown apply target `{other}`"))),
            };
            NodeKind::Apply { target }
        }
        "gamma" => {
            let start = checked_u32(module.region_pool.len(), "region_pool")?;
            let mut len = 0u32;
            while !lex.peek_rparen() {
                module
                    .region_pool
                    .push(RegionId(lex.parse_prefixed_id('r')?));
                len += 1;
            }
            NodeKind::Gamma {
                branches: IdSpan::new(start, len),
            }
        }
        "par-bool" => crate::par_bool::parse_par_bool_text(lex, module)?,
        "par-fork" => crate::par_fork_codec::parse_par_fork_text(lex, module)?,
        "dag-schedule" => crate::par_fork_codec::parse_dag_schedule_text(lex, module)?,
        "theta" => NodeKind::Theta {
            body: RegionId(lex.parse_prefixed_id('r')?),
        },
        "else-handle" => parse_else_handle_body(lex, module, interner)?,
        "port-call" => {
            let op = match lex.next_atom()? {
                "read" => PortOp::Read,
                "push" => PortOp::Push,
                "sync" => PortOp::Sync,
                other => return Err(lex.err(format!("unknown port op `{other}`"))),
            };
            let port_str = lex.next_string()?;
            NodeKind::PortCall {
                port: interner.intern(&port_str),
                op,
            }
        }
        "load-param" => NodeKind::LoadParam {
            index: lex.parse_u32()?,
        },
        "return" => NodeKind::Return,
        other => return Err(lex.err(format!("unknown node kind `{other}`"))),
    };
    lex.expect_rparen()?;
    Ok(kind)
}

fn parse_else_handle_body(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<NodeKind, CodecError> {
    let body = RegionId(lex.parse_prefixed_id('r')?);
    lex.expect_lparen()?;
    lex.expect_kw("arms")?;
    let start = checked_u32(module.else_arm_pool.len(), "else_arm_pool")?;
    let mut len = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        lex.expect_kw("arm")?;
        let atom_str = lex.next_string()?;
        let handler = RegionId(lex.parse_prefixed_id('r')?);
        lex.expect_rparen()?;
        module.else_arm_pool.push(ElseArm {
            atom: interner.intern(&atom_str),
            handler,
        });
        len += 1;
    }
    lex.expect_rparen()?;
    lex.expect_lparen()?;
    lex.expect_kw("default")?;
    let def_tok = lex.next_atom()?;
    let default_arm = if def_tok == "none" {
        None
    } else {
        let raw = def_tok
            .strip_prefix('r')
            .and_then(|s| s.parse::<u32>().ok())
            .ok_or_else(|| lex.err(format!("invalid default region `{def_tok}`")))?;
        Some(RegionId(raw))
    };
    lex.expect_rparen()?;
    Ok(NodeKind::ElseHandle {
        body,
        arms: IdSpan::new(start, len),
        default_arm,
    })
}

fn parse_prim_op(lex: &mut TextLexer<'_>, interner: &mut Interner) -> Result<PrimOp, CodecError> {
    let tok = lex.next_atom()?;
    if let Some(op) = crate::prim_meta::prim_from_simple_text(tok) {
        return Ok(op);
    }
    match tok {
        "tuple-get" => Ok(PrimOp::TupleGet(lex.parse_u32()?)),
        "atom-wrap" => Ok(PrimOp::AtomWrap(interner.intern(&lex.next_string()?))),
        "atom-is" => Ok(PrimOp::AtomIs(interner.intern(&lex.next_string()?))),
        "record-get" => Ok(PrimOp::RecordGet(interner.intern(&lex.next_string()?))),
        "record-with" => Ok(PrimOp::RecordWith(interner.intern(&lex.next_string()?))),
        "target-has-intrinsic" => {
            let name = lex.next_string()?;
            crate::intrinsics::IntrinsicId::from_canonical(&name)
                .map(PrimOp::TargetHasIntrinsic)
                .ok_or_else(|| lex.err(format!("unknown intrinsic `{name}`")))
        }
        other => Err(lex.err(format!("unknown primitive op `{other}`"))),
    }
}

pub(crate) fn parse_regions_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
) -> Result<(), CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("regions")?;
    let mut expected = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let got = lex.parse_prefixed_id('r')?;
        if got != expected {
            return Err(lex.err(format!("expected region id r{expected}, got r{got}")));
        }
        lex.expect_lparen()?;
        lex.expect_kw("kind")?;
        let kind = match lex.next_atom()? {
            "function" => RegionKind::Function,
            "lambda" => RegionKind::Lambda,
            "gamma-branch" => RegionKind::GammaBranch,
            "theta-body" => RegionKind::ThetaBody,
            "else-body" => RegionKind::ElseBody,
            "else-handler" => RegionKind::ElseHandler,
            "par-bool-branch" => RegionKind::ParBoolBranch,
            "par-fork-branch" => RegionKind::ParForkBranch,
            "dag-chunk" => RegionKind::DagChunk,
            other => return Err(lex.err(format!("unknown region kind `{other}`"))),
        };
        lex.expect_rparen()?;

        let params = parse_id_vec(lex, "params", 'v', ValueId)?;
        let nodes = parse_id_vec(lex, "nodes", 'n', NodeId)?;
        let results = parse_id_vec(lex, "results", 'v', ValueId)?;
        lex.expect_rparen()?;

        module.regions.push(Region {
            kind,
            params,
            nodes,
            results,
        });
        expected += 1;
    }
    lex.expect_rparen()
}

fn parse_id_vec<T>(
    lex: &mut TextLexer<'_>,
    kw: &str,
    prefix: char,
    ctor: fn(u32) -> T,
) -> Result<Vec<T>, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw(kw)?;
    let mut out = Vec::new();
    while !lex.peek_rparen() {
        out.push(ctor(lex.parse_prefixed_id(prefix)?));
    }
    lex.expect_rparen()?;
    Ok(out)
}

pub(crate) fn parse_funcs_section(
    lex: &mut TextLexer<'_>,
    module: &mut ZirModule,
    interner: &mut Interner,
) -> Result<(), CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("funcs")?;
    let mut expected = 0u32;
    while !lex.peek_rparen() {
        lex.expect_lparen()?;
        let got = lex.parse_prefixed_id('f')?;
        if got != expected {
            return Err(lex.err(format!("expected func id f{expected}, got f{got}")));
        }
        lex.expect_lparen()?;
        lex.expect_kw("name")?;
        let name = interner.intern(&lex.next_string()?);
        lex.expect_rparen()?;

        lex.expect_lparen()?;
        lex.expect_kw("body")?;
        let body = RegionId(lex.parse_prefixed_id('r')?);
        lex.expect_rparen()?;

        lex.expect_lparen()?;
        lex.expect_kw("exported")?;
        let exported = lex.parse_bool()?;
        lex.expect_rparen()?;

        let span = parse_span(lex)?;
        lex.expect_rparen()?;
        module.funcs.push(FuncDef {
            name,
            body,
            exported,
            span,
        });
        expected += 1;
    }
    lex.expect_rparen()
}

pub(crate) fn parse_const_val(
    lex: &mut TextLexer<'_>,
    interner: &mut Interner,
) -> Result<ConstVal, CodecError> {
    if !lex.peek_lparen() {
        lex.expect_kw("unit")?;
        return Ok(ConstVal::Unit);
    }
    lex.expect_lparen()?;
    let val = match lex.next_atom()? {
        "bool" => ConstVal::Bool(lex.parse_bool()?),
        "int" => ConstVal::Int(lex.parse_int()?),
        "rat" => ConstVal::Rat(lex.parse_rat()?),
        "f64" => ConstVal::F64(lex.parse_f64()?),
        "f32" => ConstVal::F32(lex.parse_f32()?),
        "str" => ConstVal::Str(lex.next_string()?),
        "bytes" => ConstVal::Bytes(lex.parse_hex_bytes()?),
        "atom" => {
            let s = lex.next_string()?;
            ConstVal::Atom(interner.intern(&s))
        }
        other => return Err(lex.err(format!("unknown const tag `{other}`"))),
    };
    lex.expect_rparen()?;
    Ok(val)
}

pub(crate) fn parse_span(lex: &mut TextLexer<'_>) -> Result<Span, CodecError> {
    lex.expect_lparen()?;
    lex.expect_kw("span")?;
    let first = lex.next_atom()?;
    let span = if first == "synthetic" {
        Span::synthetic()
    } else {
        let file = first
            .parse::<u32>()
            .map_err(|_| lex.err(format!("invalid span file id `{first}`")))?;
        let start = lex.parse_u32()?;
        let end = lex.parse_u32()?;
        Span::new(FileId(file), BytePos(start), BytePos(end))
    };
    lex.expect_rparen()?;
    Ok(span)
}
