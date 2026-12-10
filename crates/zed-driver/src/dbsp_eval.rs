//! Adapter between materialized `zed-kernel` [`Value`]s and the shared
//! pure DBSP evaluator [`zed_rt::abi_dbsp_word::eval_dbsp_value`] (`R5-02a`, `R5-03`).

#![forbid(unsafe_code)]

use zed_kernel::{BuiltinAtoms, Value};
use zed_rt::abi_dbsp_word::{DbspFail, DbspVal, eval_dbsp_value};

/// Evaluates one `Prim::DbspApply` call in `zed-kernel` using the exact same
/// semantics and failure-atom mapping as native `zed_rt_dbsp_apply`.
pub(crate) fn apply(op: i64, a: Value, b: Value, c: Value, atoms: BuiltinAtoms) -> Value {
    for v in [&a, &b, &c] {
        if v.is_atom() {
            return v.clone();
        }
    }
    let (Some(av), Some(bv), Some(cv)) = (read(&a, 0), read(&b, 0), read(&c, 0)) else {
        return Value::atom(atoms.invalid);
    };
    match eval_dbsp_value(op, &av, &bv, &cv) {
        Ok(out) => write(out),
        Err(DbspFail::Invalid) => Value::atom(atoms.invalid),
        Err(DbspFail::Overflow) => Value::atom(atoms.out_of_bounds),
        Err(DbspFail::FuelExhausted) => Value::atom(atoms.boundary),
    }
}

fn read(v: &Value, depth: u8) -> Option<DbspVal> {
    if depth > 5 {
        return None;
    }
    match v {
        Value::Unit => Some(DbspVal::Unit),
        Value::Bool(b) => Some(DbspVal::Bool(*b)),
        Value::Int(n) => n.to_i64().map(DbspVal::Int),
        Value::Tuple(items) => {
            let mut out = Vec::with_capacity(items.len());
            for item in items {
                out.push(read(item, depth + 1)?);
            }
            Some(DbspVal::Tuple(out))
        }
        _ => None,
    }
}

fn write(v: DbspVal) -> Value {
    match v {
        DbspVal::Unit => Value::Unit,
        DbspVal::Bool(b) => Value::Bool(b),
        DbspVal::Int(n) => Value::Int(n.into()),
        DbspVal::Tuple(items) | DbspVal::List(items) => {
            Value::Tuple(items.into_iter().map(write).collect())
        }
    }
}

#[cfg(test)]
#[path = "dbsp_eval_tests.rs"]
mod tests;
