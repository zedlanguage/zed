//! Primitive operator evaluation for the `tc-elab` ZIR test interpreter.

use zed_num::{CanonF64, Int};
use zed_zir::PrimOp;

use super::ZVal;

pub fn eval_prim(op: PrimOp, ins: &[ZVal]) -> Result<ZVal, String> {
    match op {
        PrimOp::Add => match (&ins[0], &ins[1]) {
            (ZVal::Int(a), ZVal::Int(b)) => Ok(ZVal::Int(a.add(b))),
            (ZVal::Rat(a), ZVal::Rat(b)) => Ok(ZVal::Rat(a.add(b))),
            (ZVal::F64(a), ZVal::F64(b)) => Ok(ZVal::F64(CanonF64::new(a.get() + b.get()))),
            (ZVal::Str(a), ZVal::Str(b)) => Ok(ZVal::Str(format!("{a}{b}"))),
            _ => Err(format!("bad Add {ins:?}")),
        },
        PrimOp::Sub => match (&ins[0], &ins[1]) {
            (ZVal::Int(a), ZVal::Int(b)) => Ok(ZVal::Int(a.sub(b))),
            _ => Err(format!("bad Sub {ins:?}")),
        },
        PrimOp::Mul => match (&ins[0], &ins[1]) {
            (ZVal::Int(a), ZVal::Int(b)) => Ok(ZVal::Int(a.mul(b))),
            (ZVal::Rat(a), ZVal::Rat(b)) => Ok(ZVal::Rat(a.mul(b))),
            (ZVal::F64(a), ZVal::F64(b)) => Ok(ZVal::F64(CanonF64::new(a.get() * b.get()))),
            _ => Err(format!("bad Mul {ins:?}")),
        },
        PrimOp::Abs => match &ins[0] {
            ZVal::Int(a) => Ok(ZVal::Int(a.abs())),
            _ => Err(format!("bad Abs {ins:?}")),
        },
        PrimOp::And => match (&ins[0], &ins[1]) {
            (ZVal::Bool(a), ZVal::Bool(b)) => Ok(ZVal::Bool(*a && *b)),
            _ => Err(format!("bad And {ins:?}")),
        },
        PrimOp::Or => match (&ins[0], &ins[1]) {
            (ZVal::Bool(a), ZVal::Bool(b)) => Ok(ZVal::Bool(*a || *b)),
            _ => Err(format!("bad Or {ins:?}")),
        },
        PrimOp::Not => match &ins[0] {
            ZVal::Bool(a) => Ok(ZVal::Bool(!a)),
            _ => Err(format!("bad Not {ins:?}")),
        },
        PrimOp::Eq => Ok(ZVal::Bool(ins[0] == ins[1])),
        PrimOp::Ne => Ok(ZVal::Bool(ins[0] != ins[1])),
        PrimOp::Lt => match (&ins[0], &ins[1]) {
            (ZVal::Int(a), ZVal::Int(b)) => Ok(ZVal::Bool(a < b)),
            _ => Err(format!("bad Lt {ins:?}")),
        },
        PrimOp::Gt => match (&ins[0], &ins[1]) {
            (ZVal::Int(a), ZVal::Int(b)) => Ok(ZVal::Bool(a > b)),
            _ => Err(format!("bad Gt {ins:?}")),
        },
        PrimOp::TupleMake => Ok(ZVal::Tuple(ins.to_vec())),
        PrimOp::TupleGet(idx) => match &ins[0] {
            ZVal::Tuple(xs) => Ok(xs[idx as usize].clone()),
            _ => Err("TupleGet on non-tuple".to_string()),
        },
        PrimOp::ArrayMake => Ok(ZVal::Array(ins.to_vec())),
        PrimOp::ArrayLen => match &ins[0] {
            ZVal::Array(xs) => Ok(ZVal::Int(Int::from(xs.len() as i64))),
            ZVal::Str(s) => Ok(ZVal::Int(Int::from(s.chars().count() as i64))),
            ZVal::Bytes(b) => Ok(ZVal::Int(Int::from(b.len() as i64))),
            _ => Err(format!("bad ArrayLen {ins:?}")),
        },
        PrimOp::ArrayGet => match (&ins[0], &ins[1]) {
            (ZVal::Array(xs), ZVal::Int(i)) => {
                let idx = usize::try_from(i.as_bigint()).map_err(|_| "neg idx")?;
                xs.get(idx).cloned().ok_or_else(|| "array oob".to_string())
            }
            _ => Err("bad ArrayGet".to_string()),
        },
        PrimOp::ArrayConcat => match (&ins[0], &ins[1]) {
            (ZVal::Array(a), ZVal::Array(b)) => {
                let mut out = a.clone();
                out.extend_from_slice(b);
                Ok(ZVal::Array(out))
            }
            _ => Err("bad ArrayConcat".to_string()),
        },
        PrimOp::BytesConcat => match (&ins[0], &ins[1]) {
            (ZVal::Bytes(a), ZVal::Bytes(b)) => {
                let mut out = a.clone();
                out.extend_from_slice(b);
                Ok(ZVal::Bytes(out))
            }
            _ => Err("bad BytesConcat".to_string()),
        },
        PrimOp::MapMake => Ok(ZVal::Map(
            ins.as_chunks::<2>()
                .0
                .iter()
                .map(|c| (c[0].clone(), c[1].clone()))
                .collect(),
        )),
        PrimOp::MapKeys => match &ins[0] {
            ZVal::Map(ps) => Ok(ZVal::Array(ps.iter().map(|(k, _)| k.clone()).collect())),
            _ => Err("MapKeys on non-map".to_string()),
        },
        PrimOp::MapValues => match &ins[0] {
            ZVal::Map(ps) => Ok(ZVal::Array(ps.iter().map(|(_, v)| v.clone()).collect())),
            _ => Err("MapValues on non-map".to_string()),
        },
        PrimOp::MapGet => match &ins[0] {
            ZVal::Map(ps) => ps
                .iter()
                .find(|(k, _)| k == &ins[1])
                .map(|(_, v)| v.clone())
                .ok_or_else(|| "MapGet missing".to_string()),
            _ => Err("MapGet on non-map".to_string()),
        },
        PrimOp::MapSet => match &ins[0] {
            ZVal::Map(ps) => {
                let mut next = ps.clone();
                if let Some(slot) = next.iter_mut().find(|(k, _)| k == &ins[1]) {
                    slot.1 = ins[2].clone();
                } else {
                    next.push((ins[1].clone(), ins[2].clone()));
                }
                Ok(ZVal::Map(next))
            }
            _ => Err("MapSet on non-map".to_string()),
        },
        PrimOp::AtomWrap(tag) => Ok(ZVal::Atom(
            tag,
            if ins.len() > 1 {
                vec![ZVal::Tuple(ins.to_vec())]
            } else {
                ins.to_vec()
            },
        )),
        PrimOp::AtomIs(tag) => Ok(ZVal::Bool(matches!(&ins[0], ZVal::Atom(t, _) if *t == tag))),
        PrimOp::IsAnyAtom => Ok(ZVal::Bool(matches!(&ins[0], ZVal::Atom(_, _)))),
        PrimOp::AtomPayload => match &ins[0] {
            ZVal::Atom(_, p) if p.len() == 1 => Ok(p[0].clone()),
            _ => Err(format!("bad AtomPayload {ins:?}")),
        },
        PrimOp::StrLen => match &ins[0] {
            ZVal::Str(s) => Ok(ZVal::Int(Int::from(s.chars().count() as i64))),
            _ => Err("StrLen on non-string".to_string()),
        },
        PrimOp::StrByteLen => match &ins[0] {
            ZVal::Str(s) => Ok(ZVal::Int(Int::from(s.len() as i64))),
            _ => Err("StrByteLen on non-string".to_string()),
        },
        PrimOp::StrBytes => match &ins[0] {
            ZVal::Str(s) => Ok(ZVal::Bytes(s.as_bytes().to_vec())),
            _ => Err("StrBytes on non-string".to_string()),
        },
        other => Err(format!("unsupported prim {other:?}")),
    }
}
