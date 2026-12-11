//! Shared constant-stack ZIR test VM and differential parity harness.

mod coll_patch;

use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;

use zed_check::check_module_source;
use zed_check::elab::{lower_gen_unit_to_zir, lower_unit_to_kernel};
use zed_ds::Id;
use zed_intern::{Interner, SymId};
use zed_kernel::Value;
use zed_span::FileId;
use zed_zir::{ApplyTarget, ConstVal, FuncId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum V {
    Unit,
    Bool(bool),
    Int(i64),
    Str(String),
    Atom(SymId, Option<usize>),
    Tuple(Vec<V>),
    Array(Vec<V>),
    Set(BTreeSet<V>),
    Map(BTreeMap<V, V>),
    Record(Vec<(SymId, V)>),
    Range {
        start: i64,
        end: i64,
        inclusive: bool,
    },
    Closure {
        body: RegionId,
        captures: Vec<V>,
    },
}

impl V {
    pub(super) fn as_int(&self) -> Result<i64, String> {
        match *self {
            Self::Int(n) => Ok(n),
            _ => Err(format!("expected Int, got {self:?}")),
        }
    }
    fn as_bool(&self) -> Result<bool, String> {
        match *self {
            Self::Bool(b) => Ok(b),
            _ => Err(format!("expected Bool, got {self:?}")),
        }
    }
}

enum ZFrame {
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
    },
    CallOut {
        callee_body: RegionId,
        saved_env: Vec<Option<V>>,
        saved_reads: Vec<u32>,
        out_vid: ValueId,
    },
    IndirectOut {
        callee_body: RegionId,
        out_vid: ValueId,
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

pub(crate) fn eval_zir_entry(module: &ZirModule, interner: &Interner) -> Result<V, String> {
    let main_sym = interner.get("main").ok_or("missing main sym")?;
    let (fid, _) = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == main_sym)
        .ok_or("missing main func")?;
    eval_zir_fn(module, fid, &[], interner)
}

fn compute_cross_region_vids(module: &ZirModule) -> Vec<bool> {
    let mut def_reg: Vec<Option<RegionId>> = vec![None; module.values.len()];
    let mut tail_gamma_parent: Vec<Option<RegionId>> = vec![None; module.regions.len()];
    let mut use_regs: Vec<Vec<RegionId>> = vec![Vec::new(); module.values.len()];
    for (rid, reg) in module.regions.iter_enumerated() {
        for &pid in &reg.params {
            def_reg[pid.index()] = Some(rid);
        }
        for (pos, &nid) in reg.nodes.iter().enumerate() {
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                def_reg[ov.index()] = Some(rid);
            }
            for &iv in module.node_inputs(nid).unwrap_or(&[]) {
                if use_regs[iv.index()].last() != Some(&rid) {
                    use_regs[iv.index()].push(rid);
                }
            }
            if pos + 1 == reg.nodes.len()
                && let Some(node) = module.nodes.get(nid)
                && let NodeKind::Gamma { branches } = node.kind
            {
                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                    tail_gamma_parent[br.index()] = Some(rid);
                }
            }
        }
        for &rv in &reg.results {
            if use_regs[rv.index()].last() != Some(&rid) {
                use_regs[rv.index()].push(rid);
            }
        }
    }
    (0..module.values.len())
        .map(|vi| !is_movable_vid(def_reg[vi], &use_regs[vi], &tail_gamma_parent))
        .collect()
}

fn is_movable_vid(
    def_r: Option<RegionId>,
    u_regs: &[RegionId],
    tail_gamma_parent: &[Option<RegionId>],
) -> bool {
    let Some(d_rid) = def_r else {
        return false;
    };
    if u_regs.is_empty() || u_regs == [d_rid] {
        return true;
    }
    if u_regs.contains(&d_rid) {
        return false;
    }
    u_regs.iter().all(|&u_rid| {
        let mut cur = u_rid;
        while let Some(p) = tail_gamma_parent[cur.index()] {
            if p == d_rid {
                return true;
            }
            if u_regs.contains(&p) {
                return false;
            }
            cur = p;
        }
        false
    })
}

fn init_region_reads(module: &ZirModule, rid: RegionId, cross: &[bool], reads: &mut [u32]) {
    let Some(reg) = module.regions.get(rid) else {
        return;
    };
    for &pid in &reg.params {
        reads[pid.index()] = 0;
    }
    for &nid in &reg.nodes {
        for &ov in module.node_outputs(nid).unwrap_or(&[]) {
            reads[ov.index()] = 0;
        }
    }
    for &nid in &reg.nodes {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            if !cross[iv.index()] {
                reads[iv.index()] = 0;
            }
        }
    }
    for &rv in &reg.results {
        if !cross[rv.index()] {
            reads[rv.index()] = 0;
        }
    }
    for &nid in &reg.nodes {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            if !cross[iv.index()] {
                reads[iv.index()] += 1;
            }
        }
    }
    for &rv in &reg.results {
        if !cross[rv.index()] {
            reads[rv.index()] += 1;
        }
    }
}

fn consume_vid(
    env: &mut [Option<V>],
    cross: &[bool],
    reads: &mut [u32],
    vid: ValueId,
) -> Result<V, String> {
    let i = vid.index();
    if cross[i] {
        return env[i].clone().ok_or_else(|| format!("uninit {vid:?}"));
    }
    reads[i] = reads[i].saturating_sub(1);
    if reads[i] == 0 {
        env[i].take().ok_or_else(|| format!("uninit {vid:?}"))
    } else {
        env[i].clone().ok_or_else(|| format!("uninit {vid:?}"))
    }
}

fn eval_zir_fn(
    module: &ZirModule,
    fid: FuncId,
    args: &[V],
    interner: &Interner,
) -> Result<V, String> {
    let func = module.funcs.get(fid).ok_or("missing func")?;
    let mut atom_heap: Vec<Vec<V>> = Vec::new();
    eval_zir_region(module, func.body, args, interner, &mut atom_heap)
}

fn eval_zir_closure(
    module: &ZirModule,
    body: RegionId,
    captures: &[V],
    arg: V,
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
) -> Result<V, String> {
    let mut full = Vec::with_capacity(1 + captures.len());
    full.push(arg);
    full.extend_from_slice(captures);
    eval_zir_region(module, body, &full, interner, atom_heap)
}

fn eval_zir_region(
    module: &ZirModule,
    entry_body: RegionId,
    args: &[V],
    interner: &Interner,
    atom_heap: &mut Vec<Vec<V>>,
) -> Result<V, String> {
    let body_reg = module.regions.get(entry_body).ok_or("missing body")?;
    let cross = compute_cross_region_vids(module);
    let mut reads = vec![0u32; module.values.len()];
    let mut env: Vec<Option<V>> = vec![None; module.values.len()];
    for (&pid, arg) in body_reg.params.iter().zip(args.iter()) {
        env[pid.index()] = Some(arg.clone());
    }
    init_region_reads(module, entry_body, &cross, &mut reads);
    let oob = interner.get("outOfBounds").unwrap_or(SymId(0));
    let nf = interner.get("notFound").unwrap_or(SymId(0));
    let empty_a = interner.get("empty").unwrap_or(SymId(0));
    let dz = interner.get("divByZero").unwrap_or(SymId(0));
    let mut frames = vec![ZFrame::Region {
        rid: entry_body,
        next_node: 0,
    }];

    while let Some(frame) = frames.pop() {
        match frame {
            ZFrame::Region { rid, next_node } => {
                let reg = module.regions.get(rid).ok_or("missing region")?;
                if next_node >= reg.nodes.len() {
                    continue;
                }
                let nid = reg.nodes[next_node];
                frames.push(ZFrame::Region {
                    rid,
                    next_node: next_node + 1,
                });
                let node = module.nodes.get(nid).ok_or("missing node")?;
                let in_vids = module.node_inputs(nid).unwrap_or(&[]);
                let outputs: Vec<ValueId> = module.node_outputs(nid).unwrap_or(&[]).to_vec();
                if let NodeKind::Prim(PrimOp::ArrayLen) = node.kind
                    && let [arr_vid] = in_vids
                {
                    let len = match env[arr_vid.index()].as_ref().ok_or("arr len")? {
                        V::Array(xs) => xs.len() as i64,
                        other => return Err(format!("ArrayLen on {other:?}")),
                    };
                    if !cross[arr_vid.index()] {
                        let ri = arr_vid.index();
                        reads[ri] = reads[ri].saturating_sub(1);
                        if reads[ri] == 0 {
                            env[ri] = None;
                        }
                    }
                    env[outputs[0].index()] = Some(V::Int(len));
                    continue;
                }
                if let NodeKind::Prim(PrimOp::TupleGet(slot)) = node.kind
                    && let [tup_vid] = in_vids
                {
                    let ti = tup_vid.index();
                    let can_steal = !cross[ti]
                        && !reg.results.contains(tup_vid)
                        && reg.nodes[next_node + 1..].iter().all(|&later| {
                            let lins = module.node_inputs(later).unwrap_or(&[]);
                            !lins.contains(tup_vid)
                                || matches!(
                                    module.nodes.get(later).map(|n| &n.kind),
                                    Some(NodeKind::Prim(PrimOp::TupleGet(s2))) if *s2 != slot
                                )
                        });
                    let out_v = if can_steal {
                        let item = match env[ti].as_mut().ok_or("tup steal")? {
                            V::Tuple(xs) => xs
                                .get_mut(slot as usize)
                                .map(|x| std::mem::replace(x, V::Unit))
                                .ok_or("tuple oob")?,
                            other => return Err(format!("TupleGet on {other:?}")),
                        };
                        reads[ti] = reads[ti].saturating_sub(1);
                        if reads[ti] == 0 {
                            env[ti] = None;
                        }
                        item
                    } else {
                        let item = match env[ti].as_ref().ok_or("tup ref")? {
                            V::Tuple(xs) => xs.get(slot as usize).cloned().ok_or("tuple oob")?,
                            other => return Err(format!("TupleGet on {other:?}")),
                        };
                        if !cross[ti] {
                            reads[ti] = reads[ti].saturating_sub(1);
                            if reads[ti] == 0 {
                                env[ti] = None;
                            }
                        }
                        item
                    };
                    env[outputs[0].index()] = Some(out_v);
                    continue;
                }
                if let NodeKind::Prim(op @ (PrimOp::ArrayPop | PrimOp::ArrayPush)) = node.kind
                    && let Some(&src_vid) = in_vids.first()
                    && !cross[src_vid.index()]
                    && reads[src_vid.index()] == 1
                {
                    let arg1 = match in_vids.get(1) {
                        Some(&v1) => Some(consume_vid(&mut env, &cross, &mut reads, v1)?),
                        None => None,
                    };
                    reads[src_vid.index()] = 0;
                    if let Some(owned) = env[src_vid.index()].take() {
                        let (next_val, keep) =
                            eval_owned_array_op(op, owned, arg1.as_ref(), empty_a)?;
                        env[src_vid.index()] = keep;
                        env[outputs[0].index()] = Some(next_val);
                        continue;
                    }
                }
                let mut inputs: Vec<V> = Vec::with_capacity(in_vids.len());
                for &vid in in_vids {
                    inputs.push(consume_vid(&mut env, &cross, &mut reads, vid)?);
                }
                match node.kind {
                    NodeKind::Const(cid) => {
                        let cv = module.consts.get(cid).ok_or("missing const")?;
                        let val = match cv {
                            ConstVal::Unit => V::Unit,
                            ConstVal::Bool(b) => V::Bool(*b),
                            ConstVal::Int(n) => V::Int(n.to_i64().ok_or("i64")?),
                            ConstVal::Str(s) => V::Str(s.clone()),
                            ConstVal::Atom(s) => V::Atom(*s, None),
                            other => return Err(format!("unsupported const {other:?}")),
                        };
                        env[outputs[0].index()] = Some(val);
                    }
                    NodeKind::Lambda { body, .. } => {
                        env[outputs[0].index()] = Some(V::Closure {
                            body,
                            captures: inputs,
                        });
                    }
                    NodeKind::Prim(PrimOp::CollPatch) => {
                        let out_v = coll_patch::eval_coll_patch(
                            module,
                            &inputs,
                            interner,
                            atom_heap,
                            &mut eval_zir_closure,
                        )?;
                        env[outputs[0].index()] = Some(out_v);
                    }
                    NodeKind::Prim(op) => {
                        env[outputs[0].index()] =
                            Some(eval_zprim(op, &inputs, (oob, nf, empty_a, dz), atom_heap)?);
                    }
                    NodeKind::Gamma { branches } => {
                        let brs = module.gamma_branches(branches).ok_or("gamma branches")?;
                        let sel_idx = match inputs[0] {
                            V::Bool(b) => usize::from(b),
                            V::Int(n) => usize::try_from(n.max(0)).unwrap_or(0).min(brs.len() - 1),
                            ref other => return Err(format!("gamma sel {other:?}")),
                        };
                        let chosen = brs[sel_idx.min(brs.len() - 1)];
                        let br_reg = module.regions.get(chosen).ok_or("gamma reg")?;
                        for (&pid, val) in br_reg.params.iter().zip(inputs.into_iter().skip(1)) {
                            env[pid.index()] = Some(val);
                        }
                        init_region_reads(module, chosen, &cross, &mut reads);
                        frames.push(ZFrame::GammaOut {
                            branch: chosen,
                            out_vids: outputs,
                        });
                        frames.push(ZFrame::Region {
                            rid: chosen,
                            next_node: 0,
                        });
                    }
                    NodeKind::Theta { body } => {
                        let b_reg = module.regions.get(body).ok_or("theta body")?;
                        for (&pid, val) in b_reg.params.iter().zip(inputs) {
                            env[pid.index()] = Some(val);
                        }
                        init_region_reads(module, body, &cross, &mut reads);
                        frames.push(ZFrame::ThetaStep {
                            body,
                            out_vids: outputs,
                        });
                        frames.push(ZFrame::Region {
                            rid: body,
                            next_node: 0,
                        });
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(cfid),
                    } => {
                        let callee = module.funcs.get(cfid).ok_or("callee")?;
                        let c_reg = module.regions.get(callee.body).ok_or("callee body")?;
                        let mut c_env = vec![None; module.values.len()];
                        for (&pid, val) in c_reg.params.iter().zip(inputs) {
                            c_env[pid.index()] = Some(val);
                        }
                        let saved_reads = reads.clone();
                        init_region_reads(module, callee.body, &cross, &mut reads);
                        let saved = std::mem::replace(&mut env, c_env);
                        frames.push(ZFrame::CallOut {
                            callee_body: callee.body,
                            saved_env: saved,
                            saved_reads,
                            out_vid: outputs[0],
                        });
                        frames.push(ZFrame::Region {
                            rid: callee.body,
                            next_node: 0,
                        });
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    } => {
                        let V::Closure {
                            body: cbody,
                            captures,
                        } = &inputs[0]
                        else {
                            return Err(format!("indirect on non-closure {:?}", inputs[0]));
                        };
                        let cbody = *cbody;
                        let c_reg = module.regions.get(cbody).ok_or("closure body")?;
                        let call_args = &inputs[1..];
                        for (&pid, val) in c_reg
                            .params
                            .iter()
                            .zip(call_args.iter().chain(captures.iter()))
                        {
                            env[pid.index()] = Some(val.clone());
                        }
                        init_region_reads(module, cbody, &cross, &mut reads);
                        frames.push(ZFrame::IndirectOut {
                            callee_body: cbody,
                            out_vid: outputs[0],
                        });
                        frames.push(ZFrame::Region {
                            rid: cbody,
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
                        init_region_reads(module, body, &cross, &mut reads);
                        frames.push(ZFrame::ElseBody {
                            body,
                            arms: arm_list,
                            default_arm,
                            out_vid: outputs[0],
                        });
                        frames.push(ZFrame::Region {
                            rid: body,
                            next_node: 0,
                        });
                    }
                    other => return Err(format!("unsupported ZIR node {other:?}")),
                }
            }
            ZFrame::GammaOut { branch, out_vids } => {
                let reg = module.regions.get(branch).ok_or("gamma out")?;
                for (&ov, &rv) in out_vids.iter().zip(reg.results.iter()) {
                    env[ov.index()] = Some(consume_vid(&mut env, &cross, &mut reads, rv)?);
                }
            }
            ZFrame::ThetaStep { body, out_vids } => {
                let reg = module.regions.get(body).ok_or("theta out")?;
                let cont = consume_vid(&mut env, &cross, &mut reads, reg.results[0])?.as_bool()?;
                let mut next_vals = Vec::with_capacity(reg.results.len() - 1);
                for &vid in reg.results.iter().skip(1) {
                    next_vals.push(consume_vid(&mut env, &cross, &mut reads, vid)?);
                }
                if cont {
                    for (&pid, val) in reg.params.iter().zip(next_vals) {
                        env[pid.index()] = Some(val);
                    }
                    init_region_reads(module, body, &cross, &mut reads);
                    frames.push(ZFrame::ThetaStep { body, out_vids });
                    frames.push(ZFrame::Region {
                        rid: body,
                        next_node: 0,
                    });
                } else {
                    for (&ov, val) in out_vids.iter().zip(next_vals) {
                        env[ov.index()] = Some(val);
                    }
                }
            }
            ZFrame::CallOut {
                callee_body,
                saved_env,
                saved_reads,
                out_vid,
            } => {
                let c_reg = module.regions.get(callee_body).ok_or("call out")?;
                let res = consume_vid(&mut env, &cross, &mut reads, c_reg.results[0])?;
                env = saved_env;
                reads = saved_reads;
                env[out_vid.index()] = Some(res);
            }
            ZFrame::IndirectOut {
                callee_body,
                out_vid,
            } => {
                let c_reg = module.regions.get(callee_body).ok_or("indirect out")?;
                let res = consume_vid(&mut env, &cross, &mut reads, c_reg.results[0])?;
                env[out_vid.index()] = Some(res);
            }
            ZFrame::ElseBody {
                body,
                arms,
                default_arm,
                out_vid,
            } => {
                let b_reg = module.regions.get(body).ok_or("else body")?;
                let res = consume_vid(&mut env, &cross, &mut reads, b_reg.results[0])?;
                if let V::Atom(tag, None) = res
                    && let Some(h_rid) = arms
                        .iter()
                        .find(|(a, _)| *a == tag)
                        .map(|(_, h)| *h)
                        .or(default_arm)
                {
                    let h_reg = module.regions.get(h_rid).ok_or("else handler")?;
                    if let Some(&pid) = h_reg.params.first() {
                        env[pid.index()] = Some(V::Atom(tag, None));
                    }
                    init_region_reads(module, h_rid, &cross, &mut reads);
                    frames.push(ZFrame::ElseHandlerOut {
                        handler: h_rid,
                        out_vid,
                    });
                    frames.push(ZFrame::Region {
                        rid: h_rid,
                        next_node: 0,
                    });
                    continue;
                }
                env[out_vid.index()] = Some(res);
            }
            ZFrame::ElseHandlerOut { handler, out_vid } => {
                let h_reg = module.regions.get(handler).ok_or("handler out")?;
                let res = consume_vid(&mut env, &cross, &mut reads, h_reg.results[0])?;
                env[out_vid.index()] = Some(res);
            }
        }
    }
    let out_vid = *body_reg.results.first().ok_or("no func result")?;
    consume_vid(&mut env, &cross, &mut reads, out_vid)
}

fn eval_owned_array_op(
    op: PrimOp,
    mut owned: V,
    arg1: Option<&V>,
    empty_a: SymId,
) -> Result<(V, Option<V>), String> {
    let V::Array(ref mut xs_ref) = owned else {
        return Err("expected Array".to_owned());
    };
    let mut xs = std::mem::take(xs_ref);
    match op {
        PrimOp::ArrayPush => {
            xs.push(arg1.cloned().ok_or("push arg")?);
            Ok((V::Array(xs), None))
        }
        PrimOp::ArrayPop => match xs.pop() {
            Some(last) => Ok((V::Tuple(vec![V::Array(xs), last]), None)),
            None => Ok((V::Atom(empty_a, None), Some(V::Array(xs)))),
        },
        _ => unreachable!(),
    }
}

fn eval_zprim(
    op: PrimOp,
    ins: &[V],
    atoms: (SymId, SymId, SymId, SymId),
    atom_heap: &mut Vec<Vec<V>>,
) -> Result<V, String> {
    let (oob, nf, empty_a, dz) = atoms;
    if matches!(
        op,
        PrimOp::Add
            | PrimOp::Sub
            | PrimOp::Mul
            | PrimOp::Div
            | PrimOp::Mod
            | PrimOp::Neg
            | PrimOp::Lt
            | PrimOp::Le
            | PrimOp::Gt
            | PrimOp::Ge
    ) && let Some(atom) = ins.iter().find(|v| matches!(v, V::Atom(..)))
    {
        return Ok(atom.clone());
    }
    match op {
        PrimOp::Add => match (&ins[0], &ins[1]) {
            (V::Str(a), V::Str(b)) => Ok(V::Str(format!("{a}{b}"))),
            _ => Ok(V::Int(ins[0].as_int()? + ins[1].as_int()?)),
        },
        PrimOp::Sub => Ok(V::Int(ins[0].as_int()? - ins[1].as_int()?)),
        PrimOp::Mul => Ok(V::Int(ins[0].as_int()? * ins[1].as_int()?)),
        PrimOp::Div => {
            let r = ins[1].as_int()?;
            if r == 0 {
                return Ok(V::Atom(dz, None));
            }
            Ok(V::Int(ins[0].as_int()?.div_euclid(r)))
        }
        PrimOp::Mod => {
            let r = ins[1].as_int()?;
            if r == 0 {
                return Ok(V::Atom(dz, None));
            }
            Ok(V::Int(ins[0].as_int()?.rem_euclid(r)))
        }
        PrimOp::Neg => Ok(V::Int(-ins[0].as_int()?)),
        PrimOp::Eq => Ok(V::Bool(ins[0] == ins[1])),
        PrimOp::Ne => Ok(V::Bool(ins[0] != ins[1])),
        PrimOp::Lt => Ok(V::Bool(ins[0].as_int()? < ins[1].as_int()?)),
        PrimOp::Le => Ok(V::Bool(ins[0].as_int()? <= ins[1].as_int()?)),
        PrimOp::Gt => Ok(V::Bool(ins[0].as_int()? > ins[1].as_int()?)),
        PrimOp::Ge => Ok(V::Bool(ins[0].as_int()? >= ins[1].as_int()?)),
        PrimOp::And => Ok(V::Bool(ins[0].as_bool()? && ins[1].as_bool()?)),
        PrimOp::Or => Ok(V::Bool(ins[0].as_bool()? || ins[1].as_bool()?)),
        PrimOp::Not => Ok(V::Bool(!ins[0].as_bool()?)),
        PrimOp::TupleMake => Ok(V::Tuple(ins.to_vec())),
        PrimOp::TupleGet(i) => match &ins[0] {
            V::Tuple(xs) => xs
                .get(i as usize)
                .cloned()
                .ok_or_else(|| "tuple oob".to_owned()),
            other => Err(format!("TupleGet on {other:?}")),
        },
        PrimOp::ArrayMake | PrimOp::SeqMake => Ok(V::Array(ins.to_vec())),
        PrimOp::ArrayLen => match &ins[0] {
            V::Array(xs) => Ok(V::Int(xs.len() as i64)),
            other => Err(format!("ArrayLen on {other:?}")),
        },
        PrimOp::ArrayGet => match &ins[0] {
            V::Array(xs) => {
                let i = ins[1].as_int()?;
                if i < 0 || (i as usize) >= xs.len() {
                    Ok(V::Atom(oob, None))
                } else {
                    Ok(xs[i as usize].clone())
                }
            }
            other => Err(format!("ArrayGet on {other:?}")),
        },
        PrimOp::ArraySet => match &ins[0] {
            V::Array(xs) => {
                let i = ins[1].as_int()?;
                if i < 0 || (i as usize) >= xs.len() {
                    Ok(V::Atom(oob, None))
                } else {
                    let mut ys = xs.clone();
                    ys[i as usize] = ins[2].clone();
                    Ok(V::Array(ys))
                }
            }
            other => Err(format!("ArraySet on {other:?}")),
        },
        PrimOp::ArrayPush => match &ins[0] {
            V::Array(xs) => {
                let mut ys = xs.clone();
                ys.push(ins[1].clone());
                Ok(V::Array(ys))
            }
            other => Err(format!("ArrayPush on {other:?}")),
        },
        PrimOp::ArrayPop => match &ins[0] {
            V::Array(xs) => {
                let mut ys = xs.clone();
                match ys.pop() {
                    Some(v) => Ok(V::Tuple(vec![V::Array(ys), v])),
                    None => Ok(V::Atom(empty_a, None)),
                }
            }
            other => Err(format!("ArrayPop on {other:?}")),
        },
        PrimOp::RangeMake { inclusive } => Ok(V::Range {
            start: ins[0].as_int()?,
            end: ins[1].as_int()?,
            inclusive,
        }),
        PrimOp::RangeLen => match ins[0] {
            V::Range {
                start,
                end,
                inclusive,
            } => {
                let n = if inclusive {
                    end - start + 1
                } else {
                    end - start
                };
                Ok(V::Int(n.max(0)))
            }
            ref other => Err(format!("RangeLen on {other:?}")),
        },
        PrimOp::RangeGet => match ins[0] {
            V::Range {
                start,
                end,
                inclusive,
            } => {
                let idx = ins[1].as_int()?;
                let n = (if inclusive {
                    end - start + 1
                } else {
                    end - start
                })
                .max(0);
                if idx < 0 || idx >= n {
                    Ok(V::Atom(oob, None))
                } else {
                    Ok(V::Int(start + idx))
                }
            }
            ref other => Err(format!("RangeGet on {other:?}")),
        },
        PrimOp::SetMake => Ok(V::Set(ins.iter().cloned().collect())),
        PrimOp::SeqOrderedValues => match &ins[0] {
            V::Set(s) => Ok(V::Array(s.iter().cloned().collect())),
            V::Map(m) => Ok(V::Array(m.values().cloned().collect())),
            V::Array(xs) => Ok(V::Array(xs.clone())),
            other => Err(format!("SeqOrderedValues on {other:?}")),
        },
        PrimOp::MapMake => {
            let mut m = BTreeMap::new();
            for pair in ins.as_chunks::<2>().0 {
                m.insert(pair[0].clone(), pair[1].clone());
            }
            Ok(V::Map(m))
        }
        PrimOp::MapSet => match &ins[0] {
            V::Map(m) => {
                let mut next = m.clone();
                next.insert(ins[1].clone(), ins[2].clone());
                Ok(V::Map(next))
            }
            other => Err(format!("MapSet on {other:?}")),
        },
        PrimOp::MapRemove => match &ins[0] {
            V::Map(m) => {
                let mut next = m.clone();
                next.remove(&ins[1]);
                Ok(V::Map(next))
            }
            other => Err(format!("MapRemove on {other:?}")),
        },
        PrimOp::MapGet => match &ins[0] {
            V::Map(m) => Ok(m.get(&ins[1]).cloned().unwrap_or(V::Atom(nf, None))),
            other => Err(format!("MapGet on {other:?}")),
        },
        PrimOp::MapContains => match &ins[0] {
            V::Map(m) => Ok(V::Bool(m.contains_key(&ins[1]))),
            other => Err(format!("MapContains on {other:?}")),
        },
        PrimOp::MapKeys => match &ins[0] {
            V::Map(m) => Ok(V::Array(m.keys().cloned().collect())),
            other => Err(format!("MapKeys on {other:?}")),
        },
        PrimOp::MapValues => match &ins[0] {
            V::Map(m) => Ok(V::Array(m.values().cloned().collect())),
            other => Err(format!("MapValues on {other:?}")),
        },
        PrimOp::RecordMake => {
            let mut fs = Vec::with_capacity(ins.len() / 2);
            for pair in ins.as_chunks::<2>().0 {
                let V::Atom(k, _) = pair[0] else {
                    return Err("RecordMake key".to_owned());
                };
                fs.push((k, pair[1].clone()));
            }
            fs.sort_by_key(|(s, _)| s.0);
            Ok(V::Record(fs))
        }
        PrimOp::RecordGet(sym) => match &ins[0] {
            V::Record(fs) => fs
                .iter()
                .find(|(k, _)| *k == sym)
                .map(|(_, v)| v.clone())
                .ok_or_else(|| format!("missing field {sym:?}")),
            other => Err(format!("RecordGet on {other:?}")),
        },
        PrimOp::AtomWrap(tag) => {
            if ins.is_empty() {
                Ok(V::Atom(tag, None))
            } else {
                let slot = atom_heap.len();
                atom_heap.push(ins.to_vec());
                Ok(V::Atom(tag, Some(slot)))
            }
        }
        PrimOp::AtomPayload => match &ins[0] {
            V::Atom(_, Some(slot)) => {
                let xs = &atom_heap[*slot];
                if xs.len() == 1 {
                    Ok(xs[0].clone())
                } else {
                    Ok(V::Tuple(xs.clone()))
                }
            }
            V::Atom(_, None) => Ok(V::Tuple(Vec::new())),
            other => Err(format!("AtomPayload on {other:?}")),
        },
        PrimOp::AtomIs(tag) => Ok(V::Bool(matches!(&ins[0], V::Atom(t, _) if *t == tag))),
        PrimOp::IsAnyAtom => Ok(V::Bool(matches!(&ins[0], V::Atom(_, _)))),
        other => Err(format!("unsupported PrimOp {other:?}")),
    }
}

fn kernel_to_v(val: &Value, atom_heap: &mut Vec<Vec<V>>) -> Result<V, String> {
    match val {
        Value::Unit => Ok(V::Unit),
        Value::Bool(b) => Ok(V::Bool(*b)),
        Value::Int(n) => Ok(V::Int(n.to_i64().unwrap_or(0))),
        Value::Str(s) => Ok(V::Str(s.clone())),
        Value::Atom { name, payload } => {
            let items: Vec<V> = match payload.as_slice() {
                [Value::Tuple(xs)] if xs.len() > 1 => xs
                    .iter()
                    .map(|x| kernel_to_v(x, atom_heap))
                    .collect::<Result<Vec<_>, _>>()?,
                other => other
                    .iter()
                    .map(|x| kernel_to_v(x, atom_heap))
                    .collect::<Result<Vec<_>, _>>()?,
            };
            if items.is_empty() {
                Ok(V::Atom(*name, None))
            } else {
                let slot = atom_heap.len();
                atom_heap.push(items);
                Ok(V::Atom(*name, Some(slot)))
            }
        }
        Value::Tuple(xs) => Ok(V::Tuple(
            xs.iter()
                .map(|x| kernel_to_v(x, atom_heap))
                .collect::<Result<Vec<_>, _>>()?,
        )),
        Value::Family(m) => {
            let mut out = BTreeMap::new();
            for (k, v) in m {
                out.insert(kernel_to_v(k, atom_heap)?, kernel_to_v(v, atom_heap)?);
            }
            Ok(V::Map(out))
        }
        Value::Record(fs) => {
            let mut out = Vec::with_capacity(fs.len());
            for (k, v) in fs {
                out.push((*k, kernel_to_v(v, atom_heap)?));
            }
            out.sort_by_key(|(s, _)| s.0);
            Ok(V::Record(out))
        }
        other => Err(format!("unexpected kernel value in test: {other:?}")),
    }
}

fn canon_v(val: &V) -> V {
    match val {
        V::Tuple(xs) | V::Array(xs) => V::Tuple(xs.iter().map(canon_v).collect()),
        V::Set(xs) => V::Map(
            xs.iter()
                .map(|x| {
                    let cx = canon_v(x);
                    (cx.clone(), cx)
                })
                .collect(),
        ),
        V::Map(m) => V::Map(m.iter().map(|(k, v)| (canon_v(k), canon_v(v))).collect()),
        V::Record(fs) => V::Record(fs.iter().map(|(k, v)| (*k, canon_v(v))).collect()),
        other => other.clone(),
    }
}

/// Asserts zero parse/resolve/type errors, Perceus-RC-verified ZIR lowering,
/// AND exact ZIR == `zed-kernel` differential parity on `main()`.
pub(crate) fn assert_zir_kernel_parity(src: &str) -> Result<(V, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let (parsed, resolved, typed) = check_module_source(FileId(0), src, &mut interner);
    assert!(
        parsed.errors.is_empty(),
        "parse errors: {:?}",
        parsed.errors
    );
    assert!(
        resolved.errors.is_empty(),
        "resolve errors: {:?}",
        resolved.errors
    );
    assert!(!typed.has_errors(), "type errors: {:?}", typed.diags);

    let z_unit = lower_gen_unit_to_zir(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let z_val = eval_zir_entry(&z_unit.module, &interner)?;

    let k_oracle = lower_unit_to_kernel(
        &parsed.arena,
        &parsed.top_decls,
        &resolved,
        &typed,
        &interner,
    )?;
    let k_raw = k_oracle
        .eval_entry(&mut interner)?
        .ok_or("expected main() entry value")?;
    let mut k_heap = Vec::new();
    let k_val = kernel_to_v(&k_raw, &mut k_heap)?;
    assert_eq!(
        canon_v(&z_val),
        canon_v(&k_val),
        "ZIR vs Kernel parity mismatch on:\n{src}"
    );
    Ok((z_val, interner))
}
