//! Shared iterative ZIR test VM for generation-loop integration tests.

#![expect(
    dead_code,
    reason = "shared across gen_zir_bridge and gen_zir_parity_round3"
)]

use std::collections::BTreeMap;

use zed_check::check_module_source;
use zed_check::elab::{ElabError, LoweredGenUnit, lower_gen_unit_to_zir};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_zir::{ApplyTarget, ConstVal, FuncId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) enum RVal {
    Unit,
    Bool(bool),
    Int(i64),
    Str(String),
    Atom(SymId),
    Tuple(Vec<RVal>),
    Array(Vec<RVal>),
    Map(BTreeMap<i64, RVal>),
    Record(Vec<(SymId, RVal)>),
    Range {
        start: i64,
        end: i64,
        inclusive: bool,
    },
}

impl RVal {
    pub(crate) fn as_int(&self) -> Result<i64, String> {
        match *self {
            Self::Int(v) => Ok(v),
            _ => Err(format!("expected Int, got {self:?}")),
        }
    }
    pub(crate) fn as_bool(&self) -> Result<bool, String> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(format!("expected Bool, got {self:?}")),
        }
    }
    pub(crate) fn field(&self, sym: SymId) -> Result<&RVal, String> {
        match self {
            Self::Record(fs) => fs
                .iter()
                .find(|(k, _)| *k == sym)
                .map(|(_, v)| v)
                .ok_or_else(|| format!("missing field {sym:?}")),
            _ => Err(format!("expected Record, got {self:?}")),
        }
    }
}

enum EvalFrame {
    Region {
        rid: RegionId,
        next_node: usize,
    },
    GammaOut {
        branch: RegionId,
        out_vids: Vec<ValueId>,
    },
    ThetaStep {
        body: RegionId,
        out_vids: Vec<ValueId>,
        steps_left: usize,
    },
    ElseBody {
        body: RegionId,
        arms: Vec<(SymId, RegionId)>,
        default_arm: Option<RegionId>,
        out_vid: ValueId,
    },
    ElseHandlerOut {
        handler: RegionId,
        out_vid: ValueId,
    },
    CallOut {
        callee_body: RegionId,
        saved_env: Vec<Option<RVal>>,
        out_vid: ValueId,
    },
}

pub(crate) fn eval_zir_func(
    module: &ZirModule,
    func_id: FuncId,
    args: &[RVal],
    interner: &Interner,
) -> Result<RVal, String> {
    let func = module
        .funcs
        .get(func_id)
        .ok_or_else(|| format!("missing func {func_id:?}"))?;
    let body_reg = module
        .regions
        .get(func.body)
        .ok_or_else(|| format!("missing body region {:?}", func.body))?;
    let mut env: Vec<Option<RVal>> = vec![None; module.values.len()];
    for (&pid, arg) in body_reg.params.iter().zip(args.iter()) {
        env[pid.index()] = Some(arg.clone());
    }
    let oob = interner.get("outOfBounds").unwrap_or(SymId(0));
    let mut frames = vec![EvalFrame::Region {
        rid: func.body,
        next_node: 0,
    }];
    while let Some(frame) = frames.pop() {
        match frame {
            EvalFrame::Region { rid, next_node } => {
                let reg = module
                    .regions
                    .get(rid)
                    .ok_or_else(|| format!("missing region {rid:?}"))?;
                if next_node >= reg.nodes.len() {
                    continue;
                }
                let nid = reg.nodes[next_node];
                frames.push(EvalFrame::Region {
                    rid,
                    next_node: next_node + 1,
                });
                let node = module
                    .nodes
                    .get(nid)
                    .ok_or_else(|| format!("missing node {nid:?}"))?;
                let inputs: Vec<RVal> = module
                    .node_inputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .map(|vid| {
                        env[vid.index()]
                            .clone()
                            .ok_or_else(|| format!("uninitialized value {vid:?}"))
                    })
                    .collect::<Result<_, _>>()?;
                let outputs: Vec<ValueId> = module.node_outputs(nid).unwrap_or(&[]).to_vec();
                match node.kind {
                    NodeKind::Const(cid) => {
                        let cv = module
                            .consts
                            .get(cid)
                            .ok_or_else(|| format!("missing const {cid:?}"))?;
                        let val = match cv {
                            ConstVal::Unit => RVal::Unit,
                            ConstVal::Bool(b) => RVal::Bool(*b),
                            ConstVal::Int(n) => RVal::Int(n.to_i64().ok_or("int overflow")?),
                            ConstVal::Str(s) => RVal::Str(s.clone()),
                            ConstVal::Atom(sym) => RVal::Atom(*sym),
                            other => return Err(format!("unsupported const {other:?}")),
                        };
                        env[outputs[0].index()] = Some(val);
                    }
                    NodeKind::Prim(op) => {
                        let val = eval_prim_op(op, &inputs, oob)?;
                        env[outputs[0].index()] = Some(val);
                    }
                    NodeKind::Gamma { branches } => {
                        let pred = inputs[0].as_bool()?;
                        let br_slice = module
                            .gamma_branches(branches)
                            .ok_or("missing gamma branches")?;
                        let chosen = br_slice[usize::from(pred)];
                        let br_reg = module
                            .regions
                            .get(chosen)
                            .ok_or("missing gamma branch region")?;
                        for (&pid, val) in br_reg.params.iter().zip(inputs.iter().skip(1)) {
                            env[pid.index()] = Some(val.clone());
                        }
                        frames.push(EvalFrame::GammaOut {
                            branch: chosen,
                            out_vids: outputs,
                        });
                        frames.push(EvalFrame::Region {
                            rid: chosen,
                            next_node: 0,
                        });
                    }
                    NodeKind::Theta { body } => {
                        let b_reg = module.regions.get(body).ok_or("missing theta body")?;
                        for (&pid, val) in b_reg.params.iter().zip(inputs.iter()) {
                            env[pid.index()] = Some(val.clone());
                        }
                        frames.push(EvalFrame::ThetaStep {
                            body,
                            out_vids: outputs,
                            steps_left: 4096,
                        });
                        frames.push(EvalFrame::Region {
                            rid: body,
                            next_node: 0,
                        });
                    }
                    NodeKind::ElseHandle {
                        body,
                        arms,
                        default_arm,
                    } => {
                        let arm_list = module
                            .else_arms(arms)
                            .unwrap_or(&[])
                            .iter()
                            .map(|a| (a.atom, a.handler))
                            .collect();
                        frames.push(EvalFrame::ElseBody {
                            body,
                            arms: arm_list,
                            default_arm,
                            out_vid: outputs[0],
                        });
                        frames.push(EvalFrame::Region {
                            rid: body,
                            next_node: 0,
                        });
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(callee_fid),
                    } => {
                        let callee = module.funcs.get(callee_fid).ok_or("missing callee")?;
                        let c_reg = module
                            .regions
                            .get(callee.body)
                            .ok_or("missing callee body")?;
                        let mut callee_env: Vec<Option<RVal>> = vec![None; module.values.len()];
                        for (&pid, val) in c_reg.params.iter().zip(inputs.iter()) {
                            callee_env[pid.index()] = Some(val.clone());
                        }
                        let saved_env = std::mem::replace(&mut env, callee_env);
                        frames.push(EvalFrame::CallOut {
                            callee_body: callee.body,
                            saved_env,
                            out_vid: outputs[0],
                        });
                        frames.push(EvalFrame::Region {
                            rid: callee.body,
                            next_node: 0,
                        });
                    }
                    other => return Err(format!("unsupported node {other:?}")),
                }
            }
            EvalFrame::GammaOut { branch, out_vids } => {
                let reg = module.regions.get(branch).ok_or("missing gamma out")?;
                for (&out_v, &res_v) in out_vids.iter().zip(reg.results.iter()) {
                    env[out_v.index()] = env[res_v.index()].clone();
                }
            }
            EvalFrame::ThetaStep {
                body,
                out_vids,
                steps_left,
            } => {
                let reg = module.regions.get(body).ok_or("missing theta out")?;
                let cont = env[reg.results[0].index()]
                    .as_ref()
                    .ok_or("missing theta cont")?
                    .as_bool()?;
                let next_vals: Vec<RVal> = reg
                    .results
                    .iter()
                    .skip(1)
                    .map(|vid| {
                        env[vid.index()]
                            .clone()
                            .ok_or_else(|| format!("missing theta res {vid:?}"))
                    })
                    .collect::<Result<_, _>>()?;
                if cont {
                    if steps_left == 0 {
                        return Err("theta exceeded iteration budget".to_owned());
                    }
                    for (&pid, val) in reg.params.iter().zip(next_vals) {
                        env[pid.index()] = Some(val);
                    }
                    frames.push(EvalFrame::ThetaStep {
                        body,
                        out_vids,
                        steps_left: steps_left - 1,
                    });
                    frames.push(EvalFrame::Region {
                        rid: body,
                        next_node: 0,
                    });
                } else {
                    for (&out_v, val) in out_vids.iter().zip(next_vals) {
                        env[out_v.index()] = Some(val);
                    }
                }
            }
            EvalFrame::ElseBody {
                body,
                arms,
                default_arm,
                out_vid,
            } => {
                let b_reg = module.regions.get(body).ok_or("missing else body")?;
                let res = env[b_reg.results[0].index()]
                    .clone()
                    .ok_or("missing else body result")?;
                if let RVal::Atom(tag) = res {
                    let chosen = arms
                        .iter()
                        .find(|(a, _)| *a == tag)
                        .map(|(_, h)| *h)
                        .or(default_arm);
                    if let Some(h_rid) = chosen {
                        let h_reg = module.regions.get(h_rid).ok_or("missing handler")?;
                        if let Some(&pid) = h_reg.params.first() {
                            env[pid.index()] = Some(RVal::Atom(tag));
                        }
                        frames.push(EvalFrame::ElseHandlerOut {
                            handler: h_rid,
                            out_vid,
                        });
                        frames.push(EvalFrame::Region {
                            rid: h_rid,
                            next_node: 0,
                        });
                        continue;
                    }
                }
                env[out_vid.index()] = Some(res);
            }
            EvalFrame::ElseHandlerOut { handler, out_vid } => {
                let h_reg = module.regions.get(handler).ok_or("missing handler out")?;
                env[out_vid.index()] = env[h_reg.results[0].index()].clone();
            }
            EvalFrame::CallOut {
                callee_body,
                saved_env,
                out_vid,
            } => {
                let c_reg = module
                    .regions
                    .get(callee_body)
                    .ok_or("missing callee out")?;
                let res = env[c_reg.results[0].index()].clone();
                env = saved_env;
                env[out_vid.index()] = res;
            }
        }
    }
    let out_vid = *body_reg.results.first().ok_or("func has no result")?;
    env[out_vid.index()]
        .clone()
        .ok_or_else(|| "missing func return value".to_owned())
}

fn eval_prim_op(op: PrimOp, inputs: &[RVal], oob: SymId) -> Result<RVal, String> {
    match op {
        PrimOp::Add => Ok(RVal::Int(inputs[0].as_int()? + inputs[1].as_int()?)),
        PrimOp::Sub => Ok(RVal::Int(inputs[0].as_int()? - inputs[1].as_int()?)),
        PrimOp::Mul => Ok(RVal::Int(inputs[0].as_int()? * inputs[1].as_int()?)),
        PrimOp::Div => {
            let rhs = inputs[1].as_int()?;
            if rhs == 0 {
                return Err("div_by_zero".to_owned());
            }
            Ok(RVal::Int(inputs[0].as_int()? / rhs))
        }
        PrimOp::Mod => {
            let rhs = inputs[1].as_int()?;
            if rhs == 0 {
                return Err("mod_by_zero".to_owned());
            }
            Ok(RVal::Int(inputs[0].as_int()? % rhs))
        }
        PrimOp::Neg => Ok(RVal::Int(-inputs[0].as_int()?)),
        PrimOp::Eq => Ok(RVal::Bool(inputs[0] == inputs[1])),
        PrimOp::Ne => Ok(RVal::Bool(inputs[0] != inputs[1])),
        PrimOp::Lt => Ok(RVal::Bool(inputs[0].as_int()? < inputs[1].as_int()?)),
        PrimOp::Le => Ok(RVal::Bool(inputs[0].as_int()? <= inputs[1].as_int()?)),
        PrimOp::Gt => Ok(RVal::Bool(inputs[0].as_int()? > inputs[1].as_int()?)),
        PrimOp::Ge => Ok(RVal::Bool(inputs[0].as_int()? >= inputs[1].as_int()?)),
        PrimOp::And => Ok(RVal::Bool(inputs[0].as_bool()? && inputs[1].as_bool()?)),
        PrimOp::Or => Ok(RVal::Bool(inputs[0].as_bool()? || inputs[1].as_bool()?)),
        PrimOp::Not => Ok(RVal::Bool(!inputs[0].as_bool()?)),
        PrimOp::TupleMake => Ok(RVal::Tuple(inputs.to_vec())),
        PrimOp::TupleGet(i) => match &inputs[0] {
            RVal::Tuple(xs) => xs
                .get(i as usize)
                .cloned()
                .ok_or_else(|| format!("tuple index {i} out of bounds")),
            other => Err(format!("TupleGet on {other:?}")),
        },
        PrimOp::ArrayMake => Ok(RVal::Array(inputs.to_vec())),
        PrimOp::ArrayLen => match &inputs[0] {
            RVal::Array(xs) => Ok(RVal::Int(i64::try_from(xs.len()).unwrap_or(0))),
            other => Err(format!("ArrayLen on {other:?}")),
        },
        PrimOp::ArrayGet => match &inputs[0] {
            RVal::Array(xs) => {
                let idx = inputs[1].as_int()?;
                if idx < 0 || usize::try_from(idx).is_ok_and(|u| u >= xs.len()) {
                    Ok(RVal::Atom(oob))
                } else {
                    Ok(xs[usize::try_from(idx).unwrap_or(0)].clone())
                }
            }
            other => Err(format!("ArrayGet on {other:?}")),
        },
        PrimOp::ArraySet => match &inputs[0] {
            RVal::Array(xs) => {
                let idx = inputs[1].as_int()?;
                let mut next = xs.clone();
                if let Ok(u) = usize::try_from(idx)
                    && u < next.len()
                {
                    next[u] = inputs[2].clone();
                    Ok(RVal::Array(next))
                } else {
                    Ok(RVal::Atom(oob))
                }
            }
            other => Err(format!("ArraySet on {other:?}")),
        },
        PrimOp::ArrayPush => match &inputs[0] {
            RVal::Array(xs) => {
                let mut next = xs.clone();
                next.push(inputs[1].clone());
                Ok(RVal::Array(next))
            }
            other => Err(format!("ArrayPush on {other:?}")),
        },
        PrimOp::ArraySlice => match &inputs[0] {
            RVal::Array(xs) => {
                let lo = usize::try_from(inputs[1].as_int()?.max(0)).unwrap_or(0);
                let hi = usize::try_from(inputs[2].as_int()?.max(0)).unwrap_or(0);
                let s = lo.min(xs.len());
                let e = hi.min(xs.len()).max(s);
                Ok(RVal::Array(xs[s..e].to_vec()))
            }
            other => Err(format!("ArraySlice on {other:?}")),
        },
        PrimOp::RangeMake { inclusive } => Ok(RVal::Range {
            start: inputs[0].as_int()?,
            end: inputs[1].as_int()?,
            inclusive,
        }),
        PrimOp::RangeLen => match inputs[0] {
            RVal::Range {
                start,
                end,
                inclusive,
            } => {
                let raw = if inclusive {
                    end - start + 1
                } else {
                    end - start
                };
                Ok(RVal::Int(raw.max(0)))
            }
            ref other => Err(format!("RangeLen on {other:?}")),
        },
        PrimOp::RangeGet => match inputs[0] {
            RVal::Range {
                start,
                end,
                inclusive,
            } => {
                let idx = inputs[1].as_int()?;
                let len = (if inclusive {
                    end - start + 1
                } else {
                    end - start
                })
                .max(0);
                if idx < 0 || idx >= len {
                    Ok(RVal::Atom(oob))
                } else {
                    Ok(RVal::Int(start + idx))
                }
            }
            ref other => Err(format!("RangeGet on {other:?}")),
        },
        PrimOp::RecordMake => {
            let mut fields = Vec::with_capacity(inputs.len() / 2);
            for pair in inputs.as_chunks::<2>().0 {
                let RVal::Atom(k) = pair[0] else {
                    return Err(format!("RecordMake non-atom key {:?}", pair[0]));
                };
                fields.push((k, pair[1].clone()));
            }
            Ok(RVal::Record(fields))
        }
        PrimOp::RecordGet(sym) => Ok(inputs[0].field(sym)?.clone()),
        PrimOp::MapMake => {
            let mut m = BTreeMap::new();
            for pair in inputs.as_chunks::<2>().0 {
                m.insert(pair[0].as_int()?, pair[1].clone());
            }
            Ok(RVal::Map(m))
        }
        PrimOp::MapSet => match &inputs[0] {
            RVal::Map(m) => {
                let mut next = m.clone();
                next.insert(inputs[1].as_int()?, inputs[2].clone());
                Ok(RVal::Map(next))
            }
            other => Err(format!("MapSet on {other:?}")),
        },
        PrimOp::MapRemove => match &inputs[0] {
            RVal::Map(m) => {
                let mut next = m.clone();
                next.remove(&inputs[1].as_int()?);
                Ok(RVal::Map(next))
            }
            other => Err(format!("MapRemove on {other:?}")),
        },
        PrimOp::MapGet => match &inputs[0] {
            RVal::Map(m) => Ok(m
                .get(&inputs[1].as_int()?)
                .cloned()
                .unwrap_or(RVal::Atom(oob))),
            other => Err(format!("MapGet on {other:?}")),
        },
        PrimOp::MapContains => match &inputs[0] {
            RVal::Map(m) => Ok(RVal::Bool(m.contains_key(&inputs[1].as_int()?))),
            other => Err(format!("MapContains on {other:?}")),
        },
        PrimOp::MapKeys => match &inputs[0] {
            RVal::Map(m) => Ok(RVal::Array(m.keys().copied().map(RVal::Int).collect())),
            other => Err(format!("MapKeys on {other:?}")),
        },
        PrimOp::AtomIs(sym) => Ok(RVal::Bool(matches!(inputs[0], RVal::Atom(a) if a == sym))),
        PrimOp::IsAnyAtom => Ok(RVal::Bool(matches!(inputs[0], RVal::Atom(_)))),
        other => Err(format!("unsupported PrimOp {other:?}")),
    }
}

pub(crate) fn find_func_id(
    module: &ZirModule,
    interner: &Interner,
    name: &str,
) -> Result<FuncId, String> {
    let sym = interner
        .get(name)
        .ok_or_else(|| format!("uninterned fn {name}"))?;
    module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .map(|(fid, _)| fid)
        .ok_or_else(|| format!("missing ZIR func {name}"))
}

pub(crate) fn lower_source(src: &str) -> Result<(LoweredGenUnit, Interner), ElabError> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    let lowered = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    Ok((lowered, interner))
}

pub(crate) fn count_theta_nodes(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
        .count()
}
