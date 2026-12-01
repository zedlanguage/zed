//! Shared ZIR interpreter and validation/codec helpers for `tc-elab` parity tests.

mod prim;

use std::collections::BTreeMap;
use std::error::Error;

use prim::eval_prim;

use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_num::{CanonF64, Int, Rat};
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, ModuleLiveness, ModuleRcPlan, NodeKind, PrimOp, RegionId,
    ValueId, ZirModule, alpha_hash_module, analyze_liveness, decode_binary, decode_text,
    encode_binary, encode_text, validate_module, verify_rc_balance,
};

pub type TestRes = Result<(), Box<dyn Error>>;

pub fn int_v(n: i64) -> Value {
    Value::Int(Int::from(n))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ZVal {
    Unit,
    Bool(bool),
    Int(Int),
    Rat(Rat),
    F64(CanonF64),
    Str(String),
    Bytes(Vec<u8>),
    Tuple(Vec<ZVal>),
    Array(Vec<ZVal>),
    Map(Vec<(ZVal, ZVal)>),
    Atom(SymId, Vec<ZVal>),
    Closure {
        body: RegionId,
        param_count: usize,
        caps: Vec<ZVal>,
    },
    Unbound,
}

impl ZVal {
    pub fn from_kernel(v: &Value) -> Result<Self, String> {
        match v {
            Value::Unit => Ok(Self::Unit),
            Value::Bool(b) => Ok(Self::Bool(*b)),
            Value::Int(i) => Ok(Self::Int(i.clone())),
            Value::Rat(r) => Ok(Self::Rat(r.clone())),
            Value::F64(f) => Ok(Self::F64(*f)),
            Value::Str(s) => Ok(Self::Str(s.clone())),
            Value::Bytes(b) => Ok(Self::Bytes(b.clone())),
            Value::Tuple(xs) => Ok(Self::Tuple(
                xs.iter().map(Self::from_kernel).collect::<Result<_, _>>()?,
            )),
            Value::Family(map) => {
                let mut pairs = Vec::with_capacity(map.len());
                for (k, val) in map {
                    pairs.push((Self::from_kernel(k)?, Self::from_kernel(val)?));
                }
                Ok(Self::Map(pairs))
            }
            Value::Atom { name, payload } => Ok(Self::Atom(
                *name,
                payload
                    .iter()
                    .map(Self::from_kernel)
                    .collect::<Result<_, _>>()?,
            )),
            other => Err(format!("unsupported kernel value: {other:?}")),
        }
    }

    pub fn to_kernel(&self) -> Result<Value, String> {
        match self {
            Self::Unit => Ok(Value::Unit),
            Self::Bool(b) => Ok(Value::Bool(*b)),
            Self::Int(i) => Ok(Value::Int(i.clone())),
            Self::Rat(r) => Ok(Value::Rat(r.clone())),
            Self::F64(f) => Ok(Value::F64(*f)),
            Self::Str(s) => Ok(Value::Str(s.clone())),
            Self::Bytes(b) => Ok(Value::Bytes(b.clone())),
            Self::Tuple(xs) | Self::Array(xs) => Ok(Value::Tuple(
                xs.iter().map(Self::to_kernel).collect::<Result<_, _>>()?,
            )),
            Self::Map(pairs) => {
                let mut m = BTreeMap::new();
                for (k, v) in pairs {
                    m.insert(k.to_kernel()?, v.to_kernel()?);
                }
                Ok(Value::Family(m))
            }
            Self::Atom(name, payload) => Ok(Value::Atom {
                name: *name,
                payload: payload
                    .iter()
                    .map(Self::to_kernel)
                    .collect::<Result<_, _>>()?,
            }),
            other => Err(format!("cannot convert ZVal to kernel Value: {other:?}")),
        }
    }
}

pub fn assert_zir_valid_and_roundtrips(
    module: &ZirModule,
    rc_plan: &ModuleRcPlan,
    interner: &Interner,
) -> TestRes {
    validate_module(module)?;
    verify_rc_balance(module, rc_plan)?;
    let bin = encode_binary(module, interner)?;
    let mut bi = Interner::new();
    let dec_b = decode_binary(&bin, &mut bi)?;
    validate_module(&dec_b)?;
    assert_eq!(
        alpha_hash_module(module, interner)?,
        alpha_hash_module(&dec_b, &bi)?
    );
    let txt = encode_text(module, interner)?;
    let mut ti = Interner::new();
    let dec_t = decode_text(&txt, &mut ti)?;
    validate_module(&dec_t)?;
    Ok(())
}

pub fn eval_zir_func(module: &ZirModule, fid: FuncId, args: &[ZVal]) -> Result<ZVal, String> {
    let f = module
        .funcs
        .get(fid)
        .ok_or_else(|| "missing func".to_string())?;
    let liveness = analyze_liveness(module).map_err(|e| e.to_string())?;
    let mut env = BTreeMap::new();
    let res = eval_region(module, &liveness, f.body, args, &mut env)?;
    res.into_iter()
        .next()
        .ok_or_else(|| "empty function result".to_string())
}

fn eval_region(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    rid: RegionId,
    params: &[ZVal],
    env: &mut BTreeMap<ValueId, ZVal>,
) -> Result<Vec<ZVal>, String> {
    let reg = module
        .regions
        .get(rid)
        .ok_or_else(|| "bad region".to_string())?;
    let order = liveness
        .region(rid)
        .map_or(reg.nodes.as_slice(), |r| r.node_order.as_slice());
    for (&pv, val) in reg.params.iter().zip(params.iter()) {
        env.insert(pv, val.clone());
    }
    for &nid in order {
        let node = module
            .nodes
            .get(nid)
            .ok_or_else(|| "bad node".to_string())?;
        let ins: Vec<ZVal> = module
            .node_inputs(nid)
            .unwrap_or(&[])
            .iter()
            .map(|v| {
                env.get(v)
                    .cloned()
                    .ok_or_else(|| format!("unbound value {v:?}"))
            })
            .collect::<Result<_, _>>()?;
        let outs = eval_node(module, liveness, node.kind, params, &ins, env)?;
        for (&ov, val) in module.node_outputs(nid).unwrap_or(&[]).iter().zip(outs) {
            env.insert(ov, val);
        }
    }
    reg.results
        .iter()
        .map(|v| {
            env.get(v)
                .cloned()
                .ok_or_else(|| format!("unbound result {v:?}"))
        })
        .collect()
}

fn eval_node(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    kind: NodeKind,
    params: &[ZVal],
    ins: &[ZVal],
    env: &mut BTreeMap<ValueId, ZVal>,
) -> Result<Vec<ZVal>, String> {
    match kind {
        NodeKind::Const(cid) => Ok(vec![match module.const_val(cid) {
            Some(ConstVal::Unit) => ZVal::Unit,
            Some(ConstVal::Bool(b)) => ZVal::Bool(*b),
            Some(ConstVal::Int(i)) => ZVal::Int(i.clone()),
            Some(ConstVal::Rat(r)) => ZVal::Rat(r.clone()),
            Some(ConstVal::F64(f)) => ZVal::F64(*f),
            Some(ConstVal::F32(f)) => ZVal::F64(CanonF64::new(f64::from(f.get()))),
            Some(ConstVal::Str(s)) => ZVal::Str(s.clone()),
            Some(ConstVal::Bytes(b)) => ZVal::Bytes(b.clone()),
            Some(ConstVal::Atom(s)) => ZVal::Atom(*s, Vec::new()),
            other => return Err(format!("unsupported const {other:?}")),
        }]),
        NodeKind::Prim(PrimOp::Reindex) => Ok(vec![eval_reindex(module, liveness, ins, env)?]),
        NodeKind::Prim(op) => Ok(vec![eval_prim(op, ins)?]),
        NodeKind::LoadParam { index } => Ok(vec![params[index as usize].clone()]),
        NodeKind::Return => Ok(Vec::new()),
        NodeKind::Lambda {
            body, param_count, ..
        } => Ok(vec![ZVal::Closure {
            body,
            param_count: param_count as usize,
            caps: ins.to_vec(),
        }]),
        NodeKind::Apply {
            target: ApplyTarget::Direct(fid),
        } => {
            let f = module
                .funcs
                .get(fid)
                .ok_or_else(|| "bad direct fid".to_string())?;
            eval_region(module, liveness, f.body, ins, env)
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => eval_indirect(module, liveness, &ins[0], &ins[1..], env),
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            let idx = match &ins[0] {
                ZVal::Bool(b) => usize::from(*b),
                ZVal::Int(i) => usize::try_from(i.as_bigint()).unwrap_or(brs.len() - 1),
                _ => 0,
            };
            let chosen = brs.get(idx).copied().unwrap_or(brs[brs.len() - 1]);
            eval_region(module, liveness, chosen, &ins[1..], env)
        }
        NodeKind::Theta { body } => {
            let mut cur = ins.to_vec();
            for _ in 0..10_000 {
                let res = eval_region(module, liveness, body, &cur, env)?;
                cur = res[1..].to_vec();
                match res[0] {
                    ZVal::Bool(true) => continue,
                    ZVal::Bool(false) => return Ok(cur),
                    _ => return Err("non-bool theta predicate".to_string()),
                }
            }
            Err("theta limit".to_string())
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let b_res = eval_region(module, liveness, body, ins, env)?;
            if let Some(ZVal::Atom(sym, _)) = b_res.first().cloned() {
                let mut h_params = Vec::with_capacity(ins.len() + 1);
                h_params.push(b_res[0].clone());
                h_params.extend_from_slice(ins);
                if let Some(arm) = module
                    .else_arms(arms)
                    .unwrap_or(&[])
                    .iter()
                    .find(|a| a.atom == sym)
                {
                    eval_region(module, liveness, arm.handler, &h_params, env)
                } else if let Some(def) = default_arm {
                    eval_region(module, liveness, def, &h_params, env)
                } else {
                    Ok(b_res)
                }
            } else {
                Ok(b_res)
            }
        }
        other => Err(format!("unsupported node {other:?}")),
    }
}

fn eval_indirect(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    callee: &ZVal,
    args: &[ZVal],
    env: &mut BTreeMap<ValueId, ZVal>,
) -> Result<Vec<ZVal>, String> {
    let ZVal::Closure {
        body,
        param_count,
        caps,
    } = callee
    else {
        return Err("indirect apply on non-closure".to_string());
    };
    if args.len() != *param_count {
        return Err(format!("arity mismatch: {} vs {}", args.len(), param_count));
    }
    let mut full = args.to_vec();
    full.extend_from_slice(caps);
    eval_region(module, liveness, *body, &full, env)
}

fn flatten_zmap(val: &ZVal, target_depth: usize) -> Vec<(Vec<ZVal>, ZVal)> {
    let mut out = Vec::new();
    let mut stack = vec![(Vec::new(), val.clone())];
    while let Some((prefix, cur)) = stack.pop() {
        if prefix.len() == target_depth {
            out.push((prefix, cur));
            continue;
        }
        match cur {
            ZVal::Map(pairs) if pairs.is_empty() && !prefix.is_empty() => {
                let mut p = prefix;
                while p.len() < target_depth {
                    p.push(ZVal::Unbound);
                }
                out.push((p, ZVal::Unbound));
            }
            ZVal::Map(pairs) => {
                for (k, v) in pairs.into_iter().rev() {
                    if prefix.is_empty()
                        && let ZVal::Tuple(elems) = &k
                        && elems.len() == target_depth
                    {
                        stack.push((elems.clone(), v));
                    } else {
                        let mut next = prefix.clone();
                        next.push(k);
                        stack.push((next, v));
                    }
                }
            }
            leaf => out.push((prefix, leaf)),
        }
    }
    out
}

fn insert_nested(map: &mut Vec<(ZVal, ZVal)>, path: &[ZVal], leaf: ZVal) -> Result<(), String> {
    let Some((head, rest)) = path.split_first() else {
        return Err("empty keypath".to_string());
    };
    if rest.is_empty() {
        if let Some(slot) = map.iter_mut().find(|(k, _)| k == head) {
            slot.1 = leaf;
        } else {
            map.push((head.clone(), leaf));
        }
        return Ok(());
    }
    if let Some((_, existing)) = map.iter_mut().find(|(k, _)| k == head) {
        let ZVal::Map(sub) = existing else {
            return Err("expected nested map".to_string());
        };
        insert_nested(sub, rest, leaf)
    } else {
        let mut sub = Vec::new();
        insert_nested(&mut sub, rest, leaf)?;
        map.push((head.clone(), ZVal::Map(sub)));
        Ok(())
    }
}

fn eval_reindex(
    module: &ZirModule,
    liveness: &ModuleLiveness,
    ins: &[ZVal],
    env: &mut BTreeMap<ValueId, ZVal>,
) -> Result<ZVal, String> {
    let ZVal::Closure { param_count, .. } = &ins[1] else {
        return Err("reindex key_fn not closure".to_string());
    };
    let flat = flatten_zmap(&ins[0], param_count.saturating_sub(1));
    let mut out = Vec::new();
    for (path, leaf) in flat {
        let mut call_args = path;
        call_args.push(leaf.clone());
        let raw_key = eval_indirect(module, liveness, &ins[1], &call_args, env)?
            .into_iter()
            .next()
            .ok_or_else(|| "empty key_fn".to_string())?;
        let key_parts = match raw_key {
            ZVal::Tuple(xs) => xs,
            other => vec![other],
        };
        let mut cut = Vec::new();
        let mut hit_unbound = false;
        for part in key_parts {
            if part == ZVal::Unbound {
                hit_unbound = true;
                break;
            }
            cut.push(part);
        }
        if cut.is_empty() {
            continue;
        }
        let out_leaf = if hit_unbound || leaf == ZVal::Unbound {
            ZVal::Map(Vec::new())
        } else if let Some(val_fn) = ins.get(2) {
            eval_indirect(module, liveness, val_fn, &call_args, env)?
                .into_iter()
                .next()
                .ok_or_else(|| "empty val_fn".to_string())?
        } else {
            leaf
        };
        insert_nested(&mut out, &cut, out_leaf)?;
    }
    Ok(ZVal::Map(out))
}
