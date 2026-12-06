//! Shared ZIR operational semantic oracle and contification contract verifier
//! for `zed-zir` integration tests.

#![expect(
    dead_code,
    reason = "shared test oracle helpers are selectively used across test binaries"
)]

use std::collections::BTreeMap;
use std::error::Error;

use zed_intern::{Interner, SymId};
use zed_zir::{
    ApplyTarget, ConstVal, ContifyStats, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
    alpha_hash_module, analyze_contification, contify_module, contify_module_in_place,
    decode_binary, decode_text, encode_binary, encode_text, plan_module_rc, validate_module,
    verify_rc_balance,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EvalVal {
    Unit,
    Bool(bool),
    Int(i64),
    Str(String),
    Tuple(Vec<EvalVal>),
    Atom(SymId, Vec<EvalVal>),
    Closure {
        body: RegionId,
        param_count: usize,
        caps: Vec<EvalVal>,
    },
}

pub fn eval_entry(module: &ZirModule, args: &[EvalVal]) -> Result<Vec<EvalVal>, String> {
    let entry = module.entry.ok_or_else(|| "missing entry".to_string())?;
    let f = module
        .funcs
        .get(entry)
        .ok_or_else(|| "bad entry func".to_string())?;
    let liveness = zed_zir::analyze_liveness(module).map_err(|e| e.to_string())?;
    let mut env = BTreeMap::new();
    eval_region(module, &liveness, f.body, args, &mut env)
}

fn eval_region(
    module: &ZirModule,
    liveness: &zed_zir::ModuleLiveness,
    rid: RegionId,
    params: &[EvalVal],
    env: &mut BTreeMap<ValueId, EvalVal>,
) -> Result<Vec<EvalVal>, String> {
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
        let ins: Vec<EvalVal> = module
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
    liveness: &zed_zir::ModuleLiveness,
    kind: NodeKind,
    params: &[EvalVal],
    ins: &[EvalVal],
    env: &mut BTreeMap<ValueId, EvalVal>,
) -> Result<Vec<EvalVal>, String> {
    match kind {
        NodeKind::Const(cid) => Ok(vec![match module.const_val(cid) {
            Some(ConstVal::Unit) => EvalVal::Unit,
            Some(ConstVal::Bool(b)) => EvalVal::Bool(*b),
            Some(ConstVal::Int(i)) => EvalVal::Int(i64::try_from(i.as_bigint()).unwrap_or(0)),
            Some(ConstVal::Str(s)) => EvalVal::Str(s.clone()),
            Some(ConstVal::Atom(s)) => EvalVal::Atom(*s, Vec::new()),
            _ => EvalVal::Unit,
        }]),
        NodeKind::Prim(op) => Ok(vec![eval_prim(op, ins)?]),
        NodeKind::LoadParam { index } => Ok(vec![params[index as usize].clone()]),
        NodeKind::Return => Ok(Vec::new()),
        NodeKind::Lambda {
            body, param_count, ..
        } => Ok(vec![EvalVal::Closure {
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
        } => {
            let EvalVal::Closure {
                body,
                param_count,
                caps,
            } = ins[0].clone()
            else {
                return Err("indirect apply on non-closure".to_string());
            };
            if ins.len() - 1 != param_count {
                return Err("arity mismatch".to_string());
            }
            let mut full = ins[1..].to_vec();
            full.extend(caps);
            eval_region(module, liveness, body, &full, env)
        }
        NodeKind::Gamma { branches } => {
            let brs = module.gamma_branches(branches).unwrap_or(&[]);
            let idx = match &ins[0] {
                EvalVal::Bool(b) => usize::from(*b),
                EvalVal::Int(i) => usize::try_from(*i).unwrap_or(brs.len() - 1),
                _ => 0,
            };
            let chosen = brs.get(idx).copied().unwrap_or(brs[brs.len() - 1]);
            eval_region(module, liveness, chosen, &ins[1..], env)
        }
        NodeKind::ParBool {
            op,
            full_scan,
            branches,
        } => {
            let brs = module.par_bool_branches(branches).unwrap_or(&[]);
            let absorb = op.absorbing_bool();
            let mut acc = op.identity_bool();
            let mut first_atom: Option<EvalVal> = None;
            for &br in brs {
                let b_res = eval_region(module, liveness, br, ins, env)?;
                match b_res.first().cloned() {
                    Some(EvalVal::Bool(b)) => {
                        if b == absorb {
                            acc = absorb;
                            if !full_scan {
                                return Ok(vec![EvalVal::Bool(absorb)]);
                            }
                        }
                    }
                    Some(a @ EvalVal::Atom(_, _)) => {
                        if !full_scan {
                            return Ok(vec![a]);
                        }
                        if first_atom.is_none() {
                            first_atom = Some(a);
                        }
                    }
                    _ => return Err("non-bool par_bool branch".to_string()),
                }
            }
            if let Some(a) = first_atom {
                Ok(vec![a])
            } else {
                Ok(vec![EvalVal::Bool(acc)])
            }
        }
        NodeKind::ParFork { .. } | NodeKind::DagSchedule { .. } => {
            Err("par-fork / dag-schedule not evaluated in legacy test helper".to_string())
        }
        NodeKind::Theta { body } => {
            let mut cur = ins.to_vec();
            let mut steps = 0usize;
            loop {
                steps += 1;
                if steps > 10_000 {
                    return Err("theta step limit exceeded".to_string());
                }
                let res = eval_region(module, liveness, body, &cur, env)?;
                cur = res[1..].to_vec();
                match res[0] {
                    EvalVal::Bool(true) => continue,
                    EvalVal::Bool(false) => break Ok(cur),
                    _ => return Err("non-bool theta predicate".to_string()),
                }
            }
        }
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            let b_res = eval_region(module, liveness, body, ins, env)?;
            if let Some(EvalVal::Atom(sym, _)) = b_res.first().cloned() {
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
        NodeKind::PortCall { .. } => Err("port call not eval'd".to_string()),
    }
}

fn eval_prim(op: PrimOp, ins: &[EvalVal]) -> Result<EvalVal, String> {
    let as_int = |v: &EvalVal| match v {
        EvalVal::Int(i) => Ok(*i),
        _ => Err(format!("expected int, got {v:?}")),
    };
    match op {
        PrimOp::Add => Ok(EvalVal::Int(as_int(&ins[0])? + as_int(&ins[1])?)),
        PrimOp::Sub => Ok(EvalVal::Int(as_int(&ins[0])? - as_int(&ins[1])?)),
        PrimOp::Mul => Ok(EvalVal::Int(as_int(&ins[0])? * as_int(&ins[1])?)),
        PrimOp::Eq => Ok(EvalVal::Bool(ins[0] == ins[1])),
        PrimOp::Ne => Ok(EvalVal::Bool(ins[0] != ins[1])),
        PrimOp::Lt => Ok(EvalVal::Bool(as_int(&ins[0])? < as_int(&ins[1])?)),
        PrimOp::Gt => Ok(EvalVal::Bool(as_int(&ins[0])? > as_int(&ins[1])?)),
        PrimOp::TupleMake => Ok(EvalVal::Tuple(ins.to_vec())),
        PrimOp::TupleGet(idx) => match &ins[0] {
            EvalVal::Tuple(items) => Ok(items[idx as usize].clone()),
            _ => Err("TupleGet on non-tuple".to_string()),
        },
        PrimOp::AtomWrap(sym) => Ok(EvalVal::Atom(sym, ins.to_vec())),
        _ => Err(format!("unsupported prim {op:?}")),
    }
}

pub fn count_kind(module: &ZirModule, pred: impl Fn(NodeKind) -> bool) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| pred(n.kind))
        .count()
}

pub fn assert_contify_contract(
    before: &ZirModule,
    interner: &Interner,
    expected_lambdas_after: usize,
    test_inputs: &[Vec<EvalVal>],
) -> Result<(ZirModule, ContifyStats), Box<dyn Error>> {
    validate_module(before)?;
    let plan = analyze_contification(before)?;
    let (after, stats) = contify_module(before)?;
    assert_eq!(plan.stats(), stats);
    assert_eq!(
        stats.lambdas_contified,
        stats.single_call_inlined + stats.join_points_lowered + stats.recursive_lambdas_lowered
    );
    assert_eq!(
        stats.lambdas_inspected,
        stats.lambdas_contified + stats.lambdas_kept
    );
    assert_eq!(
        count_kind(&after, |k| matches!(k, NodeKind::Lambda { .. })),
        expected_lambdas_after
    );

    validate_module(&after)?;
    let rc_plan = plan_module_rc(&after)?;
    verify_rc_balance(&after, &rc_plan)?;

    let hash_after = alpha_hash_module(&after, interner)?;
    let text = encode_text(&after, interner)?;
    let mut t_int = Interner::new();
    let dec_text = decode_text(&text, &mut t_int)?;
    assert_eq!(alpha_hash_module(&dec_text, &t_int)?, hash_after);

    let bin = encode_binary(&after, interner)?;
    let mut b_int = Interner::new();
    let dec_bin = decode_binary(&bin, &mut b_int)?;
    assert_eq!(alpha_hash_module(&dec_bin, &b_int)?, hash_after);

    let (after2, stats2) = contify_module(&after)?;
    assert_eq!(stats2.lambdas_contified, 0);
    assert_eq!(alpha_hash_module(&after2, interner)?, hash_after);

    let mut inplace = before.clone();
    let in_stats = contify_module_in_place(&mut inplace)?;
    assert_eq!(in_stats, stats);
    assert_eq!(alpha_hash_module(&inplace, interner)?, hash_after);

    for args in test_inputs {
        let want = eval_entry(before, args).map_err(std::io::Error::other)?;
        let got = eval_entry(&after, args).map_err(std::io::Error::other)?;
        assert_eq!(got, want, "semantic mismatch for inputs {args:?}");
    }
    Ok((after, stats))
}
