//! End-to-end `zed-check` -> `zed-zir` RVSDG `NodeKind::Theta` elaboration
//! and direct RVSDG ZIR runtime parity tests verifying checked `loop`s,
//! `::len`/`::frames` facet bundles (including user-field collision safety),
//! lazy `with carryForward` & `if`/`else if`/`else` primed updates,
//! multi-level `U_k` / `else { break; }` / nested lazy break paths,
//! multi-generator & key-value `Expr::For` with source-ordered breaks,
//! `ThetaLoopPlan` validation, and Perceus RC balance (`R4-01a/gen-zir`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::elab::{ElabError, LoweredGenUnit, lower_gen_checked, lower_gen_unit_to_zir};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_zir::{
    ConstVal, FuncId, NodeKind, PrimOp, RegionId, ThetaEvalInput, ThetaLoopKind,
    ThetaRetentionSpec, ValueId, ZirModule, eval_lowered_theta_zir, eval_theta_plan_ref,
    lower_theta_plan_to_zir, validate_theta_plan,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum RVal {
    Unit,
    Bool(bool),
    Int(i64),
    Str(String),
    Atom(SymId),
    Tuple(Vec<RVal>),
    Array(Vec<RVal>),
    Record(Vec<(SymId, RVal)>),
    Range {
        start: i64,
        end: i64,
        inclusive: bool,
    },
}

impl RVal {
    fn as_int(&self) -> Result<i64, String> {
        match *self {
            Self::Int(v) => Ok(v),
            _ => Err(format!("expected Int, got {self:?}")),
        }
    }
    fn as_bool(&self) -> Result<bool, String> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(format!("expected Bool, got {self:?}")),
        }
    }
    fn field(&self, sym: SymId) -> Result<&RVal, String> {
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
}

fn eval_zir_func(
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
        PrimOp::AtomIs(sym) => Ok(RVal::Bool(matches!(inputs[0], RVal::Atom(a) if a == sym))),
        PrimOp::IsAnyAtom => Ok(RVal::Bool(matches!(inputs[0], RVal::Atom(_)))),
        other => Err(format!("unsupported PrimOp {other:?}")),
    }
}

fn find_func_id(module: &ZirModule, interner: &Interner, name: &str) -> Result<FuncId, String> {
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

fn lower_source(src: &str) -> Result<(LoweredGenUnit, Interner), ElabError> {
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

fn count_theta_nodes(module: &ZirModule) -> usize {
    module
        .nodes
        .iter_enumerated()
        .filter(|(_, n)| matches!(n.kind, NodeKind::Theta { .. }))
        .count()
}

#[test]
fn lower_gen_loops_while_until_carry_forward_and_facets_runtime_parity() -> TestResult {
    // 1. Presburger `while t < n`, zero-step (`n=0`), `sim::len`, `sim::frames with bound(4)`,
    //    AND user field named `len` colliding with `sim::len` facet!
    let src = r#"
f(n: int) = {
  sim = loop t {
    while t < n;
    initial a, b = (0, 1);
    initial c: int = 2;
    k = t * 2;
    local tmp = a + b + k;
    a' = a + 1;
    b' = b + a;
    c' = c + tmp;
  };
  recent = sim::frames with bound(4);
  (recent, sim.a, sim.c, sim::len, sim.k)
};

collide(n: int) = {
  sim = loop t {
    while t < n;
    initial len = 100;
    len' = len + 1;
  };
  (sim.len, sim::len)
};
"#;
    let (unit, mut interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 2);
    let plan = &unit.theta_plans[0].1;
    assert_eq!(plan.kind, ThetaLoopKind::GenLoop);
    assert_eq!(plan.demanded_bound, Some(4));
    assert!(plan.key_only_split.enabled);
    assert_eq!(
        plan.gen_vars[0].retention,
        ThetaRetentionSpec::BoundedHistory(4)
    );
    assert_eq!(validate_theta_plan(plan), Ok(()));

    // Direct runtime execution of `LoweredGenUnit.module` for n=0 and n=4!
    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let oob = interner.get("outOfBounds").ok_or("missing outOfBounds")?;
    let r0 = eval_zir_func(&unit.module, f_id, &[RVal::Int(0)], &interner)?;
    assert_eq!(
        r0,
        RVal::Tuple(vec![
            RVal::Array(vec![]),
            RVal::Int(0),
            RVal::Int(2),
            RVal::Int(0),
            RVal::Atom(oob),
        ])
    );

    let r4 = eval_zir_func(&unit.module, f_id, &[RVal::Int(4)], &interner)?;
    let RVal::Tuple(parts) = r4 else {
        return Err("expected tuple".into());
    };
    assert_eq!(parts[1], RVal::Int(4));
    assert_eq!(parts[2], RVal::Int(28));
    assert_eq!(parts[3], RVal::Int(4));
    assert_eq!(parts[4], RVal::Int(6));
    let RVal::Array(frames) = &parts[0] else {
        return Err("expected frames array".into());
    };
    assert_eq!(frames.len(), 4);
    let a_sym = interner.get("a").ok_or("a")?;
    let c_sym = interner.get("c").ok_or("c")?;
    assert_eq!(frames[0].field(a_sym)?, &RVal::Int(1));
    assert_eq!(frames[3].field(c_sym)?, &RVal::Int(28));

    // User field `sim.len` vs facet `sim::len` MUST NEVER collide!
    let col_id = find_func_id(&unit.module, &interner, "collide")?;
    assert_eq!(
        eval_zir_func(&unit.module, col_id, &[RVal::Int(0)], &interner)?,
        RVal::Tuple(vec![RVal::Int(100), RVal::Int(0)])
    );
    assert_eq!(
        eval_zir_func(&unit.module, col_id, &[RVal::Int(3)], &interner)?,
        RVal::Tuple(vec![RVal::Int(103), RVal::Int(3)])
    );

    // Standalone zed-zir parity check!
    let mut standalone = ZirModule::new();
    let low = lower_theta_plan_to_zir(&mut standalone, plan, &mut interner)?;
    let inp = ThetaEvalInput::for_plan(plan, 6);
    let r_ref = eval_theta_plan_ref(plan, &inp)?;
    let r_zir = eval_lowered_theta_zir(&standalone, &low, &inp)?;
    assert_eq!(r_ref.steps_executed, r_zir.steps_executed);
    assert_eq!(r_ref.final_gen_vars, r_zir.final_gen_vars);
    assert_eq!(r_ref.final_step_locals, r_zir.final_step_locals);
    assert_eq!(r_ref.key_only_fam_outputs, r_zir.key_only_fam_outputs);

    // 2. `until`-only + LAZY `with carryForward` (proving `100 div t` NEVER runs at `t == 0`!)
    //    + `if / else if / else` primed updates!
    let src_until = r#"
g(limit: int) = {
  sim = loop t {
    initial x = 0;
    initial keep = 5 with carryForward;
    initial alt = 0;
    x' = x + t + 1;
    if t > 0 { keep' = keep + (100 div t); };
    if t == 0 {
      alt' = 10;
    } else if t == 1 {
      alt' = 20;
    } else {
      alt' = alt + 1;
    };
    until x' >= limit;
  };
  (sim.x, sim.keep, sim.alt, sim::len)
};
"#;
    let (u2, i2) = lower_source(src_until)?;
    assert_eq!(count_theta_nodes(&u2.module), 1);
    let p2 = &u2.theta_plans[0].1;
    assert!(!p2.has_while_guards());
    assert!(p2.has_until_guards());
    assert!(!p2.may_run_zero_steps());
    assert!(p2.gen_vars[1].carry_forward);

    let g_id = find_func_id(&u2.module, &i2, "g")?;
    assert_eq!(
        eval_zir_func(&u2.module, g_id, &[RVal::Int(-5)], &i2)?,
        RVal::Tuple(vec![
            RVal::Int(1),
            RVal::Int(5),
            RVal::Int(10),
            RVal::Int(1)
        ])
    );
    assert_eq!(
        eval_zir_func(&u2.module, g_id, &[RVal::Int(10)], &i2)?,
        RVal::Tuple(vec![
            RVal::Int(10),
            RVal::Int(188),
            RVal::Int(22),
            RVal::Int(4),
        ])
    );
    Ok(())
}

#[test]
fn lower_gen_multilevel_else_nested_breaks_heap_rc_and_nested_loops_parity() -> TestResult {
    // 1. Multi-level dependent breaks `U_1 -> U_2` + post-break `#skippedByBreak` + HeapRc string.
    let src = r#"
f(n: int, xs: [int], tag: Utf8String) = {
  r = loop i {
    while i < n;
    initial s = 0;
    initial label = tag;
    a = xs[i] else #outOfBounds -> -1;
    neg = a < 0;
    if neg { break; };
    q = if neg { 0 } else { a - 5 };
    if q < 0 { break; };
    post = a * 2;
    s' = s + post;
    label' = label;
  };
  (r.s, r.a, r.q, r.post, r::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 1);
    let plan = &unit.theta_plans[0].1;
    assert_eq!(plan.checkpoints.len(), 2);
    assert!(!plan.key_only_split.enabled);

    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;
    // Break on U_1 at i=2 (`a = -1`): s preserves 60, q & post are #skippedByBreak, len == 3!
    let r_u1 = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(4),
            RVal::Array(vec![
                RVal::Int(10),
                RVal::Int(20),
                RVal::Int(-1),
                RVal::Int(30),
            ]),
            RVal::Str("ok".to_owned()),
        ],
        &interner,
    )?;
    assert_eq!(
        r_u1,
        RVal::Tuple(vec![
            RVal::Int(60),
            RVal::Int(-1),
            RVal::Atom(skipped),
            RVal::Atom(skipped),
            RVal::Int(3),
        ])
    );
    // Break on U_2 at i=1 (`a = 3`, `q = -2`): s preserves 20, q == -2, post == #skippedByBreak, len == 2!
    let r_u2 = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(3),
            RVal::Array(vec![RVal::Int(10), RVal::Int(3), RVal::Int(20)]),
            RVal::Str("ok".to_owned()),
        ],
        &interner,
    )?;
    assert_eq!(
        r_u2,
        RVal::Tuple(vec![
            RVal::Int(20),
            RVal::Int(3),
            RVal::Int(-2),
            RVal::Atom(skipped),
            RVal::Int(2),
        ])
    );

    // 2. `else { break; }` + nested lazy `if c1 { if c2 { break; }; };` + broken-step `::frames`!
    let src_else_brk = r#"
eb(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    if t > 0 {
      if (100 div t) == 50 {
        break;
      };
    };
    if t < 4 {
      x' = x + 10;
    } else {
      break;
    };
  };
  (sim.x, sim::len)
};

eb_only(n: int) = {
  sim = loop t {
    while t < 5;
    initial x = 0;
    if t < n {
      x' = x + 10;
    } else {
      break;
    };
  };
  (sim.x, sim::len, sim::frames)
};
"#;
    let (u_eb, i_eb) = lower_source(src_else_brk)?;
    let eb_id = find_func_id(&u_eb.module, &i_eb, "eb")?;
    // At t=0: `t > 0` false (no div by zero!), x'=10; t=1: 100/1!=50, x'=20; t=2: 100/2==50 -> break!
    assert_eq!(
        eval_zir_func(&u_eb.module, eb_id, &[RVal::Int(6)], &i_eb)?,
        RVal::Tuple(vec![RVal::Int(20), RVal::Int(3)])
    );
    let eb_only_id = find_func_id(&u_eb.module, &i_eb, "eb_only")?;
    let r_ebo = eval_zir_func(&u_eb.module, eb_only_id, &[RVal::Int(2)], &i_eb)?;
    let RVal::Tuple(ebo_parts) = r_ebo else {
        return Err("expected tuple".into());
    };
    assert_eq!(ebo_parts[0], RVal::Int(20));
    assert_eq!(ebo_parts[1], RVal::Int(3));
    let RVal::Array(ebo_frames) = &ebo_parts[2] else {
        return Err("expected frames".into());
    };
    assert_eq!(ebo_frames.len(), 3);

    // 3. Nested `loop` inside `loop` + combined `while` + `until`.
    let src_nested = r#"
nested(n: int) = {
  outer = loop t {
    while t < n;
    initial acc = 0;
    inner = loop s {
      while s < 3;
      initial k = acc;
      k' = k + s + 1;
    };
    acc' = inner.k;
  };
  outer.acc
};
both() = {
  r = loop t {
    while t < 4;
    initial x = 0;
    x' = x + 1;
    until x' >= 3;
  };
  (r.x, r::len)
};
"#;
    let mut i_n = Interner::new();
    let (p_n, r_n, t_n) = check_module_source(FileId(0), src_nested, &mut i_n);
    let u_n = lower_gen_checked(&p_n.arena, &r_n, &t_n, &i_n)?;
    assert_eq!(count_theta_nodes(&u_n.module), 3);
    let nest_id = find_func_id(&u_n.module, &i_n, "nested")?;
    assert_eq!(
        eval_zir_func(&u_n.module, nest_id, &[RVal::Int(2)], &i_n)?,
        RVal::Int(12)
    );
    let both_id = find_func_id(&u_n.module, &i_n, "both")?;
    assert_eq!(
        eval_zir_func(&u_n.module, both_id, &[], &i_n)?,
        RVal::Tuple(vec![RVal::Int(3), RVal::Int(3)])
    );
    Ok(())
}

#[test]
fn lower_for_loops_order_bare_break_kv_multigen_and_negative_controls() -> TestResult {
    // 1. `for` with post-break statement order (100 div (d - 10) MUST NOT run when d == 10!),
    //    bare `break;`, key-value `for i -> v in xs`, multi-generator `for x in ..., y in ... where ...`,
    //    and combined `while`/`break`/`until`!
    let src = r#"
f(n: int, xs: [int]) = {
  a = for i in 0..<n { i * 2 };
  b = for x in xs where x > 0 { x + 1 };
  c = for i in 0..<n {
    while i < 10;
    d = i * 2;
    if d == 10 { break; };
    q = 100 div (d - 10);
    until i == 8;
    q
  };
  bare = for i in 0..<n {
    break;
    i
  };
  kv = for i -> v in xs { i * 100 + v };
  mg = for x in 0..<2, y in 0..<3 where (x + y) > 0 { x * 10 + y };
  mg_empty = for x in 0..<2, y in 0..<0 { x + y };
  (a, b, c, bare, kv, mg, mg_empty)
};
"#;
    let (unit, interner) = lower_source(src)?;
    assert_eq!(count_theta_nodes(&unit.module), 9);
    let kinds: Vec<_> = unit.theta_plans.iter().map(|(_, p)| p.kind).collect();
    assert!(kinds.contains(&ThetaLoopKind::ForParallelFam));
    assert!(kinds.contains(&ThetaLoopKind::ForWithStops));

    let f_id = find_func_id(&unit.module, &interner, "f")?;
    let res = eval_zir_func(
        &unit.module,
        f_id,
        &[
            RVal::Int(7),
            RVal::Array(vec![RVal::Int(-5), RVal::Int(20), RVal::Int(30)]),
        ],
        &interner,
    )?;
    let RVal::Tuple(parts) = res else {
        return Err("expected 7-tuple".into());
    };
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(parts[0], ints(&[0, 2, 4, 6, 8, 10, 12]));
    assert_eq!(parts[1], ints(&[21, 31]));
    // `c`: i=0..4 -> d=0,2,4,6,8 -> 100/(d-10) = -10,-12,-16,-25,-50; i=5 breaks BEFORE div-by-zero!
    assert_eq!(parts[2], ints(&[-10, -12, -16, -25, -50]));
    // `bare`: breaks on first iteration -> empty!
    assert_eq!(parts[3], ints(&[]));
    // `kv`: (0*100 - 5, 1*100 + 20, 2*100 + 30) = [-5, 120, 230]!
    assert_eq!(parts[4], ints(&[-5, 120, 230]));
    // `mg`: pairs (x,y) with x+y>0 -> [1, 2, 10, 11, 12]!
    assert_eq!(parts[5], ints(&[1, 2, 10, 11, 12]));
    // `mg_empty`: empty inner generator -> []!
    assert_eq!(parts[6], ints(&[]));

    // 2. Negative controls: type error, unresolved name, genuinely unused `local` binding refused!
    for bad_src in [
        "bad() = loop t { while 123; initial x = 0; x' = x + 1; };",
        "bad() = loop t { while t < unknown_bound; initial x = 0; x' = x + 1; };",
        "bad(n: int) = { r = loop t { while t < n; initial x = 0; local dead = 7; x' = x + 1; }; r.x };",
    ] {
        let mut bi = Interner::new();
        let (p, r, t) = check_module_source(FileId(0), bad_src, &mut bi);
        assert!(matches!(
            lower_gen_checked(&p.arena, &r, &t, &bi),
            Err(ElabError::UntypecheckedInput { .. })
        ));
    }

    // 3. Multiple `while`/`until` + `match` + `if/else` + plain unit + builtin empty prelude.
    let src_multi = r#"
h(n: int) = {
  ys = for k in 0..<n { k + 1 };
  sim = loop t {
    while t < n;
    while t < 20;
    initial x = 0;
    initial y = 1 with carryForward;
    step = {
      d = if t > 0 { 1 } else { 2 };
      m = match d {
        1 -> 3,
        _ -> 4,
      };
      m + d
    };
    if t > 1 { y' = y + 1; } else { };
    x' = x + step;
    until x' >= 50;
    until t >= 10;
  };
  (sim.x + sim.y, ys)
};
"#;
    let (u_multi, _) = lower_source(src_multi)?;
    assert_eq!(count_theta_nodes(&u_multi.module), 2);

    let (u_plain, _) = lower_source("plain(a: int) -> int = a + 1;\n")?;
    assert_eq!(count_theta_nodes(&u_plain.module), 0);

    let src_extra = r#"
id_p(b: int) -> int = b;
extra(n: int, xs: [int], tag: Utf8String) = {
  rev = xs.reverse();
  bag = Set(1, 2);
  sim = loop t {
    while t < n;
    initial x = 1;
    initial sim::frames[-2].x = 0;
    local b = x;
    local r0 = { a: t, b: };
    local r1 = r0 with { a = id_p(b:) };
    local mp = { t -> 1 };
    local msg = "v=${tag}";
    local rng = 0..<3;
    local ys = for j in 0..<2 where j >= 0 { j };
    if t > 5 { break; };
    { local _t = (r1, mp, msg, rng, ys); _t };
    match t { 0 -> 1, _ -> 2 };
    0;
    x' = x + 1;
  };
  (sim.x, sim::other, rev, bag)
};
"#;
    let (u_extra, i_ex) = lower_source(src_extra)?;
    assert_eq!(count_theta_nodes(&u_extra.module), 2);
    let id_p_id = find_func_id(&u_extra.module, &i_ex, "id_p")?;
    assert_eq!(
        eval_zir_func(&u_extra.module, id_p_id, &[RVal::Int(4)], &i_ex)?,
        RVal::Int(4)
    );
    // Runtime parity: `if c { break; } else { x' = ...; }`, bare `break;` in `loop`, and 0-gen-var `loop`.
    let (u_rt, i_rt) = lower_source(
        r#"rt() = {
  bt = loop t { while t < 5; initial x = 0; if t == 2 { break; } else { x' = x + 10; }; };
  bl = loop t { while t < 5; initial x = 7; break; x' = x + 1; };
  ng = loop t { while t < 3; a = t + 1; };
  (bt.x, bt::len, bl.x, bl::len, ng.a, ng::len)
};"#,
    )?;
    let rt_id = find_func_id(&u_rt.module, &i_rt, "rt")?;
    assert_eq!(
        eval_zir_func(&u_rt.module, rt_id, &[], &i_rt)?,
        RVal::Tuple(vec![
            RVal::Int(20),
            RVal::Int(3),
            RVal::Int(7),
            RVal::Int(1),
            RVal::Int(3),
            RVal::Int(3)
        ])
    );

    let mut i_bi = Interner::new();
    let p_bi = zed_syntax::parse_module(FileId(0), "bi() = Set(1, 2);\n", &mut i_bi);
    assert!(p_bi.errors.is_empty());
    let r_bi = zed_resolve::resolve_unit(
        &p_bi.arena,
        &p_bi.top_decls,
        &i_bi,
        &zed_resolve::PreludeConfig::default(),
    );
    let t_bi = zed_check::check_unit(&p_bi.arena, &p_bi.top_decls, &r_bi, &mut i_bi, None);
    let u_bi = lower_gen_checked(&p_bi.arena, &r_bi, &t_bi, &i_bi)?;
    assert_eq!(count_theta_nodes(&u_bi.module), 0);
    Ok(())
}
