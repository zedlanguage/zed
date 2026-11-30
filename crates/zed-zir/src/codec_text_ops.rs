//! S-expression formatting helpers for constants, types, primitives, and node kinds.

use std::fmt::Write as _;

use zed_intern::{Interner, SymId};
use zed_num::{CanonF32, CanonF64};

use crate::error::{CodecError, ZirError};
use crate::facts::ZirType;
use crate::ir::{ApplyTarget, ConstVal, Node, NodeKind, PortOp, PrimOp, ZirModule};

pub(crate) fn write_const_val(out: &mut String, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => out.push_str("unit"),
        ConstVal::Bool(b) => {
            let _ = write!(out, "(bool {b})");
        }
        ConstVal::Int(i) => {
            let _ = write!(out, "(int {i})");
        }
        ConstVal::Rat(r) => {
            let _ = write!(out, "(rat {}/{})", r.num_ref(), r.den_ref());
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
        ZirType::Tuple(elems) => {
            out.push_str("(tuple");
            stack.push(TypeEmit::Raw(")"));
            for elem in elems.iter().rev() {
                stack.push(TypeEmit::Ty(elem));
                stack.push(TypeEmit::Raw(" "));
            }
        }
        ZirType::Array(elem) => {
            out.push_str("(array ");
            stack.push(TypeEmit::Raw(")"));
            stack.push(TypeEmit::Ty(elem));
        }
        ZirType::Function { params, results } => {
            out.push_str("(fn (params");
            stack.push(TypeEmit::Raw("))"));
            for res in results.iter().rev() {
                stack.push(TypeEmit::Ty(res));
                stack.push(TypeEmit::Raw(" "));
            }
            stack.push(TypeEmit::Raw(") (results"));
            for param in params.iter().rev() {
                stack.push(TypeEmit::Ty(param));
                stack.push(TypeEmit::Raw(" "));
            }
        }
        ZirType::Union(alts) => {
            out.push_str("(union");
            stack.push(TypeEmit::Raw(")"));
            for alt in alts.iter().rev() {
                stack.push(TypeEmit::Ty(alt));
                stack.push(TypeEmit::Raw(" "));
            }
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
    match op {
        PrimOp::Add => out.push_str("add"),
        PrimOp::Sub => out.push_str("sub"),
        PrimOp::Mul => out.push_str("mul"),
        PrimOp::Div => out.push_str("div"),
        PrimOp::Mod => out.push_str("mod"),
        PrimOp::Neg => out.push_str("neg"),
        PrimOp::Abs => out.push_str("abs"),
        PrimOp::Pow => out.push_str("pow"),
        PrimOp::Eq => out.push_str("eq"),
        PrimOp::Ne => out.push_str("ne"),
        PrimOp::Lt => out.push_str("lt"),
        PrimOp::Le => out.push_str("le"),
        PrimOp::Gt => out.push_str("gt"),
        PrimOp::Ge => out.push_str("ge"),
        PrimOp::And => out.push_str("and"),
        PrimOp::Or => out.push_str("or"),
        PrimOp::Not => out.push_str("not"),
        PrimOp::Xor => out.push_str("xor"),
        PrimOp::BitAnd => out.push_str("bit-and"),
        PrimOp::BitOr => out.push_str("bit-or"),
        PrimOp::BitXor => out.push_str("bit-xor"),
        PrimOp::BitNot => out.push_str("bit-not"),
        PrimOp::Shl => out.push_str("shl"),
        PrimOp::Shr => out.push_str("shr"),
        PrimOp::TupleMake => out.push_str("tuple-make"),
        PrimOp::TupleGet(idx) => {
            let _ = write!(out, "tuple-get {idx}");
        }
        PrimOp::ArrayMake => out.push_str("array-make"),
        PrimOp::ArrayGet => out.push_str("array-get"),
        PrimOp::ArrayLen => out.push_str("array-len"),
        PrimOp::ArraySlice => out.push_str("array-slice"),
        PrimOp::AtomWrap(sym) => {
            out.push_str("atom-wrap ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::AtomTag => out.push_str("atom-tag"),
        PrimOp::AtomPayload => out.push_str("atom-payload"),
        PrimOp::AtomIs(sym) => {
            out.push_str("atom-is ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::RecordMake => out.push_str("record-make"),
        PrimOp::RecordGet(sym) => {
            out.push_str("record-get ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::RecordWith(sym) => {
            out.push_str("record-with ");
            write_escaped_str(out, interner.resolve_or_empty(sym));
        }
        PrimOp::IsAnyAtom => out.push_str("is-any-atom"),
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

fn write_hex_bytes(out: &mut String, bytes: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for &b in bytes {
        out.push(HEX[usize::from(b >> 4)] as char);
        out.push(HEX[usize::from(b & 0x0f)] as char);
    }
}
