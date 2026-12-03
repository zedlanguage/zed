//! Round-3 runtime parity & codec round-trip verification tests covering:
//! 1. Binary/text codec & `alpha_hash_module` round-trips + cross-function
//!    `mk(n)::len` and internal facet-bundle field collision immunity,
//! 2. `sim::frames with bound(n)` sliding-window retention, `bound(0)`,
//!    per-site slicing, dynamic bounds, and broken-step `n > bound` parity,
//! 3. Lazy next-step `while` evaluation guarded by `until` termination,
//! 4. Source pre-order `break_idx`, branch-local bindings inside `if`/`match`
//!    breaks and primed updates in both `loop` and `for`, and lazy block
//!    short-circuiting,
//! 5. Multi-generator `Expr::For` inner `break`/`while`/`until` stop
//!    propagation (while `where` and empty inner ranges continue).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::check_module_source;
use zed_check::elab::{ElabError, LoweredGenUnit, lower_gen_unit_to_zir};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_span::FileId;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
    alpha_hash_module, decode_binary, decode_text, encode_binary, encode_text,
};

type TestResult = Result<(), Box<dyn Error>>;

#[derive(Clone, Debug, PartialEq, Eq)]
enum RVal {
    Unit,
    Bool(bool),
    Int(i64),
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
    CallOut {
        callee_body: RegionId,
        saved_env: Vec<Option<RVal>>,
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
                        let cv = module.consts.get(cid).ok_or("missing const")?;
                        let val = match cv {
                            ConstVal::Unit => RVal::Unit,
                            ConstVal::Bool(b) => RVal::Bool(*b),
                            ConstVal::Int(n) => RVal::Int(n.to_i64().ok_or("int overflow")?),
                            ConstVal::Atom(sym) => RVal::Atom(*sym),
                            other => return Err(format!("unsupported const {other:?}")),
                        };
                        env[outputs[0].index()] = Some(val);
                    }
                    NodeKind::Prim(op) => {
                        env[outputs[0].index()] = Some(eval_prim_op(op, &inputs, oob)?);
                    }
                    NodeKind::Gamma { branches } => {
                        let pred = inputs[0].as_bool()?;
                        let brs = module
                            .gamma_branches(branches)
                            .ok_or("missing gamma branches")?;
                        let chosen = brs[usize::from(pred)];
                        let br_reg = module.regions.get(chosen).ok_or("missing gamma branch")?;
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

#[test]
fn defect1_codec_binary_text_alpha_hash_cross_fn_and_collision_parity() -> TestResult {
    let src = r#"
mk(n: int) = loop t {
  while t < n;
  initial x = 10;
  x' = x + t;
};

call_mk(n: int) = {
  s = mk(n);
  (s.x, s::len)
};

collide_bundle(n: int) = {
  s = loop t {
    while t < n;
    initial emptyLevelDropped = 77;
    emptyLevelDropped' = emptyLevelDropped + 1;
  };
  (s.emptyLevelDropped, s::len, s::frames)
};
"#;
    let (unit, mut interner) = lower_source(src)?;
    // Full binary codec round-trip (must NOT OOM or drop interned symbols!).
    let bin = encode_binary(&unit.module, &interner)?;
    let dec_bin = decode_binary(&bin, &mut interner)?;
    assert_eq!(
        alpha_hash_module(&unit.module, &interner)?,
        alpha_hash_module(&dec_bin, &interner)?
    );

    // Full text codec round-trip!
    let txt = encode_text(&unit.module, &interner)?;
    let dec_txt = decode_text(&txt, &mut interner)?;
    assert_eq!(
        alpha_hash_module(&unit.module, &interner)?,
        alpha_hash_module(&dec_txt, &interner)?
    );

    // Cross-function `mk(n)::len` parity on both original and binary-decoded modules!
    for m in [&unit.module, &dec_bin] {
        let fid = find_func_id(m, &interner, "call_mk")?;
        assert_eq!(
            eval_zir_func(m, fid, &[RVal::Int(0)], &interner)?,
            RVal::Tuple(vec![RVal::Int(10), RVal::Int(0)])
        );
        assert_eq!(
            eval_zir_func(m, fid, &[RVal::Int(5)], &interner)?,
            RVal::Tuple(vec![RVal::Int(20), RVal::Int(5)])
        );
    }

    // Internal bundle-slot name collision immunity!
    let col_id = find_func_id(&unit.module, &interner, "collide_bundle")?;
    let col_res = eval_zir_func(&unit.module, col_id, &[RVal::Int(3)], &interner)?;
    let RVal::Tuple(cp) = col_res else {
        return Err("expected tuple".into());
    };
    assert_eq!(cp[0], RVal::Int(80));
    assert_eq!(cp[1], RVal::Int(3));
    let RVal::Array(cframes) = &cp[2] else {
        return Err("expected frames".into());
    };
    assert_eq!(cframes.len(), 3);
    Ok(())
}

#[test]
fn defect2_frames_with_bound_sliding_window_zero_per_site_and_broken_step() -> TestResult {
    let src = r#"
bounded_sites(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  f4 = sim::frames with bound(4);
  f2 = sim::frames with bound(2);
  (f4, f2, sim::len)
};

bound_zero(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  (sim::frames with bound(0), sim::len)
};

big_bound(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    x' = x + 1;
  };
  sim::frames with bound(20)
};

broken_bounded(n: int, stop_at: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    if t == stop_at { break; };
    post = t * 10;
    x' = x + 1;
  };
  (sim::frames with bound(4), sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let x_sym = interner.get("x").ok_or("x")?;
    let post_sym = interner.get("post").ok_or("post")?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;

    // 1. n=10 with bound(4) -> last 4 frames (x=7,8,9,10) AND per-site bound(2) -> (x=9,10)!
    let bs_id = find_func_id(&unit.module, &interner, "bounded_sites")?;
    let RVal::Tuple(bp) = eval_zir_func(&unit.module, bs_id, &[RVal::Int(10)], &interner)? else {
        return Err("expected tuple".into());
    };
    let RVal::Array(f4) = &bp[0] else {
        return Err("expected f4".into());
    };
    let RVal::Array(f2) = &bp[1] else {
        return Err("expected f2".into());
    };
    assert_eq!(f4.len(), 4);
    assert_eq!(f4[0].field(x_sym)?, &RVal::Int(7));
    assert_eq!(f4[3].field(x_sym)?, &RVal::Int(10));
    assert_eq!(f2.len(), 2);
    assert_eq!(f2[0].field(x_sym)?, &RVal::Int(9));
    assert_eq!(f2[1].field(x_sym)?, &RVal::Int(10));
    assert_eq!(bp[2], RVal::Int(10));

    // 2. bound(0) -> empty array!
    let bz_id = find_func_id(&unit.module, &interner, "bound_zero")?;
    assert_eq!(
        eval_zir_func(&unit.module, bz_id, &[RVal::Int(5)], &interner)?,
        RVal::Tuple(vec![RVal::Array(vec![]), RVal::Int(5)])
    );

    // 3. Large bound(20) when n=5 -> retains all 5 frames without truncation!
    let db_id = find_func_id(&unit.module, &interner, "big_bound")?;
    let RVal::Array(d5) = eval_zir_func(&unit.module, db_id, &[RVal::Int(5)], &interner)? else {
        return Err("expected d5".into());
    };
    assert_eq!(d5.len(), 5);
    assert_eq!(d5[0].field(x_sym)?, &RVal::Int(1));
    assert_eq!(d5[4].field(x_sym)?, &RVal::Int(5));

    // 4. Loop with barrier + bound(4):
    //    (a) n=10 without breaking (`stop_at = 99`): MUST retain exact last 4 (x=7,8,9,10), NO dup!
    let bb_id = find_func_id(&unit.module, &interner, "broken_bounded")?;
    let RVal::Tuple(nb) = eval_zir_func(
        &unit.module,
        bb_id,
        &[RVal::Int(10), RVal::Int(99)],
        &interner,
    )?
    else {
        return Err("expected nb".into());
    };
    let RVal::Array(nb_f) = &nb[0] else {
        return Err("expected nb_f".into());
    };
    assert_eq!(nb_f.len(), 4);
    assert_eq!(nb_f[0].field(x_sym)?, &RVal::Int(7));
    assert_eq!(nb_f[3].field(x_sym)?, &RVal::Int(10));
    assert_eq!(nb_f[3].field(post_sym)?, &RVal::Int(90));
    assert_eq!(nb[1], RVal::Int(10));

    //    (b) n=10 breaking at t=6: retains steps 3, 4, 5, and broken step 6 (x=6, post=#skippedByBreak)!
    let RVal::Tuple(yb) = eval_zir_func(
        &unit.module,
        bb_id,
        &[RVal::Int(10), RVal::Int(6)],
        &interner,
    )?
    else {
        return Err("expected yb".into());
    };
    let RVal::Array(yb_f) = &yb[0] else {
        return Err("expected yb_f".into());
    };
    assert_eq!(yb_f.len(), 4);
    assert_eq!(yb_f[0].field(x_sym)?, &RVal::Int(4));
    assert_eq!(yb_f[2].field(x_sym)?, &RVal::Int(6));
    assert_eq!(yb_f[2].field(post_sym)?, &RVal::Int(50));
    assert_eq!(yb_f[3].field(x_sym)?, &RVal::Int(6));
    assert_eq!(yb_f[3].field(post_sym)?, &RVal::Atom(skipped));
    assert_eq!(yb[1], RVal::Int(7));
    Ok(())
}

#[test]
fn defect3_lazy_next_while_guarded_by_until_never_divides_by_zero() -> TestResult {
    let src = r#"
guarded(init_x: int) = {
  sim = loop t {
    initial x = init_x;
    while (100 div x) > 0;
    x' = x - 10;
    until x' == 0;
  };
  (sim.x, sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "guarded")?;
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(10)], &interner)?,
        RVal::Tuple(vec![RVal::Int(0), RVal::Int(1)])
    );
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(20)], &interner)?,
        RVal::Tuple(vec![RVal::Int(0), RVal::Int(2)])
    );
    Ok(())
}

#[test]
fn defect4_preorder_breaks_branch_locals_nested_if_and_match_in_loop_and_for() -> TestResult {
    let src = r#"
branch_local_break(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    if t > 1 {
      local k = t - 2;
      if k == 1 { break; };
    };
    x' = x + 10;
  };
  (sim.x, sim::len)
};

branch_local_and_nested_primed(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    initial y = 0;
    if t > 0 {
      local d = t * 2;
      x' = x + d;
    } else {
      x' = 1;
    };
    if t >= 1 {
      if t == 2 {
        y' = y + 100;
      } else {
        y' = y + 10;
      };
    } else {
      y' = 1;
    };
  };
  (sim.x, sim.y)
};

seq_lazy_breaks(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    if t >= 1 {
      local k = t - 1;
      if k == 0 { break; };
      local m = 100 div k;
      if m == 50 { break; };
    };
    x' = x + 1;
  };
  (sim.x, sim::len)
};

match_loop_primed_and_break(n: int, stop_on_guard: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    match t {
      0 -> { },
      k where k == stop_on_guard -> { break; },
      _ -> { },
    };
    match t {
      0 -> { x' = 5; },
      k where k > 2 -> { x' = x + k * 10; },
      k -> { x' = x + k; },
    };
  };
  (sim.x, sim::len)
};

for_branch_local_and_match(n: int) = {
  a = for x in 0..<n {
    if x > 1 {
      local k = x - 2;
      if k == 1 { break; };
    };
    x * 10
  };
  b = for x in 0..<n {
    match x {
      k where k == 3 -> { break; },
      _ -> { },
    };
    x + 1
  };
  (a, b)
};

multi_level_nested(n: int, a: int, b: int) = {
  sim = loop t {
    while t < n;
    initial x = 0;
    u = t + a;
    c = u == 3;
    if c {
      if b == 1 { break; };
      break;
    };
    v = if c { 0 } else { u * 2 };
    if v == 10 { break; };
    w = v + 1;
    x' = x + w;
  };
  (sim.x, sim.u, sim.v, sim.w, sim::len)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let skipped = interner.get("skippedByBreak").ok_or("skippedByBreak")?;

    // 1. Branch-local break in `loop`: t=0,1,2 run (`x=30`), t=3 has `k=1` -> breaks (`len=4`).
    let blb_id = find_func_id(&unit.module, &interner, "branch_local_break")?;
    assert_eq!(
        eval_zir_func(&unit.module, blb_id, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![RVal::Int(30), RVal::Int(4)])
    );

    // 2. Branch-local primed update + nested `if` primed update:
    //    t=0: x=1, y=1; t=1: x=3, y=11; t=2: x=7, y=111; t=3: x=13, y=121!
    let bnp_id = find_func_id(&unit.module, &interner, "branch_local_and_nested_primed")?;
    assert_eq!(
        eval_zir_func(&unit.module, bnp_id, &[RVal::Int(4)], &interner)?,
        RVal::Tuple(vec![RVal::Int(13), RVal::Int(121)])
    );

    // 3. Sequential lazy breaks inside one block: t=0 runs (`x=1`), t=1 has `k=0` -> breaks
    //    WITHOUT evaluating `100 div k`!
    let slb_id = find_func_id(&unit.module, &interner, "seq_lazy_breaks")?;
    assert_eq!(
        eval_zir_func(&unit.module, slb_id, &[RVal::Int(5)], &interner)?,
        RVal::Tuple(vec![RVal::Int(1), RVal::Int(2)])
    );

    // 4. `match` arms with pattern bindings + `where` guards for BOTH breaks and primed updates!
    //    No break (`stop_on_guard = 99`), n=5:
    //    t=0 -> 5, t=1 -> 6, t=2 -> 8, t=3 -> 38, t=4 -> 78!
    let ml_id = find_func_id(&unit.module, &interner, "match_loop_primed_and_break")?;
    assert_eq!(
        eval_zir_func(
            &unit.module,
            ml_id,
            &[RVal::Int(5), RVal::Int(99)],
            &interner
        )?,
        RVal::Tuple(vec![RVal::Int(78), RVal::Int(5)])
    );
    //    Break at t=3 (`stop_on_guard = 3`): t=0..2 ran (`x=8`), t=3 broke (`len=4`)!
    assert_eq!(
        eval_zir_func(
            &unit.module,
            ml_id,
            &[RVal::Int(5), RVal::Int(3)],
            &interner
        )?,
        RVal::Tuple(vec![RVal::Int(8), RVal::Int(4)])
    );

    // 5. Branch-local `if` break AND `match` guarded break inside `for`!
    let fb_id = find_func_id(&unit.module, &interner, "for_branch_local_and_match")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(
        eval_zir_func(&unit.module, fb_id, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![ints(&[0, 10, 20]), ints(&[1, 2, 3])])
    );

    // 6. Multi-level pre-order `break_idx` across nested `if` breaks at level 1 & level 2!
    let mln_id = find_func_id(&unit.module, &interner, "multi_level_nested")?;
    assert_eq!(
        eval_zir_func(
            &unit.module,
            mln_id,
            &[RVal::Int(5), RVal::Int(1), RVal::Int(0)],
            &interner
        )?,
        RVal::Tuple(vec![
            RVal::Int(8),
            RVal::Int(3),
            RVal::Atom(skipped),
            RVal::Atom(skipped),
            RVal::Int(3),
        ])
    );
    assert_eq!(
        eval_zir_func(
            &unit.module,
            mln_id,
            &[RVal::Int(5), RVal::Int(4), RVal::Int(0)],
            &interner
        )?,
        RVal::Tuple(vec![
            RVal::Int(9),
            RVal::Int(5),
            RVal::Int(10),
            RVal::Atom(skipped),
            RVal::Int(2),
        ])
    );
    Ok(())
}

#[test]
fn defect5_multigen_for_inner_break_while_until_stops_outer_generators() -> TestResult {
    let src = r#"
mg_stops() = {
  brk = for x in 0..<3, y in 0..<3 {
    if x == 1 && y == 1 { break; };
    x * 10 + y
  };
  wh = for x in 0..<3, y in 0..<3 {
    while !(x == 1 && y == 2);
    x * 10 + y
  };
  un = for x in 0..<3, y in 0..<3 {
    until x == 1 && y == 1;
    x * 10 + y
  };
  fl = for x in 0..<3, y in 0..<3 where y != 1 {
    x * 10 + y
  };
  emp = for x in 0..<3, y in 0..<0 {
    x * 10 + y
  };
  d3 = for x in 0..<2, y in 0..<2, z in 0..<2 {
    if x == 0 && y == 1 && z == 1 { break; };
    x * 100 + y * 10 + z
  };
  (brk, wh, un, fl, emp, d3)
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "mg_stops")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[], &interner)?,
        RVal::Tuple(vec![
            ints(&[0, 1, 2, 10]),
            ints(&[0, 1, 2, 10, 11]),
            ints(&[0, 1, 2, 10, 11]),
            ints(&[0, 2, 10, 12, 20, 22]),
            ints(&[]),
            ints(&[0, 1, 10]),
        ])
    );
    Ok(())
}

#[test]
fn defect4_tree_edge_forms_blocks_tails_decls_and_guarded_match() -> TestResult {
    let src = r#"
edge_trees(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0 with carryForward;
    initial y = 0 with carryForward;
    initial z = 1 with carryForward;
    { local k = t - 1; if k == 4 { break; }; };
    if t > 0 { local k = t - 1; if k == 3 { break; } };
    match t {
      k where k == 0 -> { },
      k where k > 0 -> if k == 3 { break; },
      _ -> { },
    };
    if t >= 0 {
      local d = t + 1;
      0;
      if t == 9 { break; };
      z' = z + d;
      if t == 0 { x' = d; } else { x' = x + d; }
    };
    if t >= 0 {
      match t {
        0 -> { y' = 10; },
        _ -> { 0; y' = y + 1; },
      };
    };
  };
  f_blk = for i in 0..<n {
    { local k = i - 1; 0; if k == 2 { break; }; };
    i * 2
  };
  (sim.x, sim.y, sim.z, sim::len, f_blk)
};

edge_decls(n: int) = {
  sim = loop t {
    while t < n;
    initial x = 0 with carryForward;
    inner = loop s { while s < 2; initial a = t; a' = a + 1; };
    local _f = inner::frames with bound(1);
    if t >= 0 {
      bump(v: int) -> int = v + 1;
      local p, q = (t, t + 1);
      local rec = { x: };
      x' = bump(rec.x) + p + q;
    };
  };
  sim.x
};
"#;
    let (unit, interner) = lower_source(src)?;
    let fid = find_func_id(&unit.module, &interner, "edge_trees")?;
    let ints = |xs: &[i64]| RVal::Array(xs.iter().copied().map(RVal::Int).collect());
    // t=0: x=1, y=10, z=2; t=1: x=3, y=11, z=4; t=2: x=6, y=12, z=7; t=3: breaks -> len=4!
    assert_eq!(
        eval_zir_func(&unit.module, fid, &[RVal::Int(6)], &interner)?,
        RVal::Tuple(vec![
            RVal::Int(6),
            RVal::Int(12),
            RVal::Int(7),
            RVal::Int(4),
            ints(&[0, 2, 4]),
        ])
    );
    Ok(())
}
