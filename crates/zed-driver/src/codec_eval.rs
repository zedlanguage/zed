//! Adapter between materialized kernel values and the exact runtime codec implementations.
#![forbid(unsafe_code)]

use zed_kernel::{BuiltinAtoms, Value};
use zed_num::CanonF64;
use zed_rt::codec_value::{CodecValue as V, apply_codec, valid_param};

pub(crate) fn apply(op: i64, param: i64, value: Value, atoms: BuiltinAtoms) -> Value {
    if value.is_atom() {
        return value;
    }
    if !valid_param(op, param) {
        return Value::atom(atoms.invalid);
    }
    let Some(input) = read(&value, op, 0) else {
        return Value::atom(atoms.invalid);
    };
    match apply_codec(op, param, input) {
        Ok(out) => write(out),
        Err(e) => Value::Atom {
            name: atoms.bad_encoding,
            payload: vec![
                Value::Int(e.at.into()),
                Value::Str(e.layer.into()),
                Value::Str(e.why),
            ],
        },
    }
}

fn read(v: &Value, op: i64, depth: u8) -> Option<V<'_>> {
    if depth > 3 {
        return None;
    }
    Some(match v {
        Value::Int(n) => V::Int(
            n.to_i128()
                .filter(|i| i.unsigned_abs() <= u128::from(u64::MAX))?,
        ),
        Value::F64(n) => V::Float(n.get()),
        Value::Bytes(b) => V::Bytes(b.as_slice().into()),
        Value::Str(s) => V::Text(s.clone()),
        Value::Tuple(items) => {
            let vals = items
                .iter()
                .map(|v| read(v, op, depth + 1))
                .collect::<Option<_>>()?;
            if matches!(op, 34 | 35 | 39 | 40) && depth == 1
                || matches!(op.unsigned_abs(), 37 | 38) && depth == 0
            {
                V::Tuple(vals)
            } else {
                V::List(vals)
            }
        }
        _ => return None,
    })
}

fn write(v: V<'_>) -> Value {
    match v {
        V::Int(n) => Value::Int(n.into()),
        V::Float(n) => Value::F64(CanonF64::new(n)),
        V::Bytes(data) => Value::Bytes(data.into_owned()),
        V::Text(s) => Value::Str(s),
        V::Tuple(items) | V::List(items) => Value::Tuple(items.into_iter().map(write).collect()),
    }
}
