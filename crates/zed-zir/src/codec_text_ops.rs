//! S-expression formatting helpers for constants, types, primitives, and node kinds.

use std::fmt::Write as _;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64, Int};

use crate::error::{CodecError, ZirError};
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, ConstVal, Node, NodeKind, PortOp, PrimOp, ZirModule};

/// Bit-length threshold above which integers serialize in linear-time `#x<hex>` form
/// (~4,094 decimal digits, safely below [`crate::codec_text_lex::MAX_DECIMAL_DIGITS`]).
const HEX_INT_BIT_THRESHOLD: u64 = 13_600;

/// Formats `val` in decimal when compact (`bit_len() <= 13_600`) or linear-time
/// `#x<hex>` / `-#x<hex>` for wide integers.
pub(crate) fn write_int_text(out: &mut String, val: &Int) {
    if val.bit_len() > HEX_INT_BIT_THRESHOLD {
        if val.is_negative() {
            out.push_str("-#x");
        } else {
            out.push_str("#x");
        }
        let hex = val.to_bigint().magnitude().to_str_radix(16);
        out.push_str(&hex);
    } else {
        let _ = write!(out, "{val}");
    }
}

pub(crate) fn write_const_val(out: &mut String, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => out.push_str("unit"),
        ConstVal::Bool(b) => {
            let _ = write!(out, "(bool {b})");
        }
        ConstVal::Int(i) => {
            out.push_str("(int ");
            write_int_text(out, i);
            out.push(')');
        }
        ConstVal::Rat(r) => {
            out.push_str("(rat ");
            write_int_text(out, r.num_ref());
            out.push('/');
            write_int_text(out, r.den_ref());
            out.push(')');
        }
        ConstVal::F64(f) => {
            out.push_str("(f64 ");
            write_f64_token(out, *f);
            out.push(')');
        }
        ConstVal::F32(f) => {
            out.push_str("(f32 ");
            write_f32_token(out, *f);
            out.push(')');
        }
        ConstVal::Str(s) => {
            out.push_str("(str ");
            write_escaped_str(out, s);
            out.push(')');
        }
        ConstVal::Bytes(bytes) => {
            out.push_str("(bytes #x");
            write_hex_bytes(out, bytes);
            out.push(')');
        }
        ConstVal::Atom(sym) => {
            out.push_str("(atom ");
            write_escaped_str(out, interner.resolve_or_empty(*sym));
            out.push(')');
        }
    }
}

fn write_f64_token(out: &mut String, f: CanonF64) {
    if f.is_nan() {
        out.push_str("nanf64");
    } else if f.get() == f64::INFINITY {
        out.push_str("inff64");
    } else if f.get() == f64::NEG_INFINITY {
        out.push_str("-inff64");
    } else if f.is_neg_zero() {
        out.push_str("-0.0");
    } else {
        let s = f.get().to_string();
        out.push_str(&s);
        if !s.contains('.') && !s.contains('e') && !s.contains('E') {
            out.push_str(".0");
        }
    }
}

fn write_f32_token(out: &mut String, f: CanonF32) {
    if f.is_nan() {
        out.push_str("nanf32");
    } else if f.get() == f32::INFINITY {
        out.push_str("inff32");
    } else if f.get() == f32::NEG_INFINITY {
        out.push_str("-inff32");
    } else if f.is_neg_zero() {
        out.push_str("-0.0");
    } else {
        let s = f.get().to_string();
        out.push_str(&s);
        if !s.contains('.') && !s.contains('e') && !s.contains('E') {
            out.push_str(".0");
        }
    }
}

enum TypeEmit<'a> {
    Ty(&'a ZirType),
    Raw(&'static str),
    FieldName(SymId),
}

pub(crate) fn write_zir_type(out: &mut String, root: &ZirType, interner: &Interner) {
    let mut stack: Vec<TypeEmit<'_>> = vec![TypeEmit::Ty(root)];
    while let Some(item) = stack.pop() {
        match item {
            TypeEmit::Raw(s) => out.push_str(s),
            TypeEmit::FieldName(sym) => {
                out.push_str(" (");
                write_escaped_str(out, interner.resolve_or_empty(sym));
                out.push(' ');
            }
            TypeEmit::Ty(ty) => push_type_emit(out, ty, interner, &mut stack),
        }
    }
}

fn push_type_emit<'a>(
    out: &mut String,
    ty: &'a ZirType,
    interner: &Interner,
    stack: &mut Vec<TypeEmit<'a>>,
) {
    match ty {
        ZirType::Unknown => out.push_str("unknown"),
        ZirType::Unit => out.push_str("unit"),
        ZirType::Bool => out.push_str("bool"),
        ZirType::Int => out.push_str("int"),
        ZirType::Rat => out.push_str("rat"),
        ZirType::F64 => out.push_str("f64"),
        ZirType::F32 => out.push_str("f32"),
        ZirType::Str => out.push_str("str"),
        ZirType::Bytes => out.push_str("bytes"),
        ZirType::Atom(None) => out.push_str("(atom any)"),
        ZirType::Atom(Some(sym)) => {
            out.push_str("(atom ");
            write_escaped_str(out, interner.resolve_or_empty(*sym));
            out.push(')');
        }
        ZirType::State(sym) => {
            out.push_str("(state ");
            write_escaped_str(out, interner.resolve_or_empty(*sym));
            out.push(')');
        }
        ZirType::Tuple(items) | ZirType::Union(items) => {
            out.push_str(if matches!(ty, ZirType::Tuple(_)) {
                "(tuple"
            } else {
                "(union"
            });
            stack.push(TypeEmit::Raw(")"));
            push_spaced_types(items, stack);
        }
        ZirType::Array(elem) | ZirType::Set(elem) | ZirType::Range(elem) => {
            out.push_str(match ty {
                ZirType::Array(_) => "(array ",
                ZirType::Set(_) => "(set ",
                _ => "(range ",
            });
            stack.push(TypeEmit::Raw(")"));
            stack.push(TypeEmit::Ty(elem));
        }
        ZirType::Map(k, v) => {
            out.push_str("(map ");
            stack.push(TypeEmit::Raw(")"));
            stack.push(TypeEmit::Ty(v));
            stack.push(TypeEmit::Raw(" "));
            stack.push(TypeEmit::Ty(k));
        }
        ZirType::Function { params, results } => {
            out.push_str("(fn (params");
            stack.push(TypeEmit::Raw("))"));
            push_spaced_types(results, stack);
            stack.push(TypeEmit::Raw(") (results"));
            push_spaced_types(params, stack);
        }
        ZirType::Record(fields) => {
            out.push_str("(record");
            stack.push(TypeEmit::Raw(")"));
            for (name, fty) in fields.iter().rev() {
                stack.push(TypeEmit::Raw(")"));
                stack.push(TypeEmit::Ty(fty));
                stack.push(TypeEmit::FieldName(*name));
            }
        }
    }
}

fn push_spaced_types<'a>(items: &'a [ZirType], stack: &mut Vec<TypeEmit<'a>>) {
    for item in items.iter().rev() {
        stack.push(TypeEmit::Ty(item));
        stack.push(TypeEmit::Raw(" "));
    }
}

pub(crate) fn write_node_kind(
    out: &mut String,
    module: &ZirModule,
    node: &Node,
    interner: &Interner,
) -> Result<(), CodecError> {
    match node.kind {
        NodeKind::Const(cid) => {
            let _ = write!(out, "(const c{})", cid.0);
        }
        NodeKind::Prim(op) => {
            out.push_str("(prim ");
            write_prim_op(out, op, interner);
            out.push(')');
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let _ = write!(out, "(lambda r{} {param_count} {result_count})", body.0);
        }
        NodeKind::Apply { target } => match target {
            ApplyTarget::Direct(fid) => {
                let _ = write!(out, "(apply direct f{})", fid.0);
            }
            ApplyTarget::Indirect => out.push_str("(apply indirect)"),
        },
        NodeKind::Gamma { branches } => write_gamma_text(out, module, branches)?,
        NodeKind::ParBool { .. } | NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            write_par_node_text(out, module, node.kind)?
        }
        NodeKind::Theta { body } => {
            let _ = write!(out, "(theta r{})", body.0);
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => write_else_handle_text(out, module, body, arms, default_arm, interner)?,
        NodeKind::PortCall { port, op } => {
            let op_name = match op {
                PortOp::Read => "read",
                PortOp::Push => "push",
                PortOp::Sync => "sync",
            };
            let _ = write!(out, "(port-call {op_name} ");
            write_escaped_str(out, interner.resolve_or_empty(port));
            out.push(')');
        }
        NodeKind::LoadParam { index } => {
            let _ = write!(out, "(load-param {index})");
        }
        NodeKind::Return => out.push_str("(return)"),
    }
    Ok(())
}

fn write_par_node_text(
    out: &mut String,
    module: &ZirModule,
    kind: NodeKind,
) -> Result<(), CodecError> {
    match kind {
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => crate::par_bool::write_par_bool_text(out, module, op, full_scan, branches),
        NodeKind::ParFork {
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        } => crate::par_fork_codec::write_par_fork_text(
            out,
            module,
            join_mode,
            fork_mode,
            spec_arm_mask,
            branches,
        ),
        NodeKind::DagSchedule {
            fork_mode,
            chunks,
            schedule_idx,
        } => crate::par_fork_codec::write_dag_schedule_text(
            out,
            module,
            fork_mode,
            chunks,
            schedule_idx,
        ),
        _ => Ok(()),
    }
}

fn write_gamma_text(
    out: &mut String,
    module: &ZirModule,
    branches: crate::ir::IdSpan,
) -> Result<(), CodecError> {
    let slice = module
        .gamma_branches(branches)
        .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
            pool: "region_pool",
            start: branches.start,
            len: branches.len,
            pool_len: module.region_pool.len(),
        }))?;
    out.push_str("(gamma");
    for &br in slice {
        let _ = write!(out, " r{}", br.0);
    }
    out.push(')');
    Ok(())
}

fn write_else_handle_text(
    out: &mut String,
    module: &ZirModule,
    body: crate::ir::RegionId,
    arms: crate::ir::IdSpan,
    default_arm: Option<crate::ir::RegionId>,
    interner: &Interner,
) -> Result<(), CodecError> {
    let arm_slice =
        module
            .else_arms(arms)
            .ok_or(CodecError::Validation(ZirError::PoolRangeOutOfBounds {
                pool: "else_arm_pool",
                start: arms.start,
                len: arms.len,
                pool_len: module.else_arm_pool.len(),
            }))?;
    let _ = write!(out, "(else-handle r{} (arms", body.0);
    for arm in arm_slice {
        out.push_str(" (arm ");
        write_escaped_str(out, interner.resolve_or_empty(arm.atom));
        let _ = write!(out, " r{})", arm.handler.0);
    }
    match default_arm {
        Some(def) => {
            let _ = write!(out, ") (default r{}))", def.0);
        }
        None => out.push_str(") (default none))"),
    }
    Ok(())
}

fn write_prim_op(out: &mut String, op: PrimOp, interner: &Interner) {
    if let Some((_, name)) = crate::prim_meta::prim_simple_meta(op) {
        out.push_str(name);
        return;
    }
    match op {
        PrimOp::TupleGet(idx) => {
            let _ = write!(out, "tuple-get {idx}");
        }
        PrimOp::AtomWrap(sym) => {
            out.push_str("atom-wrap ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::AtomIs(sym) => {
            out.push_str("atom-is ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::RecordGet(sym) => {
            out.push_str("record-get ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::RecordWith(sym) => {
            out.push_str("record-with ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::TargetHasIntrinsic(id) => {
            out.push_str("target-has-intrinsic ");
            write_escaped_str(out, id.canonical_name());
        }
        _ => {}
    }
}

pub(crate) fn write_escaped_str(out: &mut String, text: &str) {
    out.push('"');
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            c if c.is_ascii() && !c.is_ascii_control() => out.push(c),
            c => {
                let _ = write!(out, "\\u{{{:x}}}", c as u32);
            }
        }
    }
    out.push('"');
}

pub(crate) fn write_hex_bytes(out: &mut String, bytes: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in bytes {
        out.push(HEX[usize::from(b >> 4)] as char);
        out.push(HEX[usize::from(b & 0x0f)] as char);
    }
}
