//! Structural ZIR verifier for compiler-synthesized Euler-tour `.fold`/`.map`
//! worklist drivers (`crates/zed-zir/src/rec/{emit,lower,exit}.rs`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    ApplyTarget, ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule,
};

struct EulerDispatch {
    pred: ValueId,
    fwd0: ValueId,
    fwd2: ValueId,
    branches: [RegionId; 2],
    next_work: ValueId,
}

#[derive(Default)]
struct EulerThetaScan {
    zero_vals: FastHashSet<ValueId>,
    array_pops: FastHashMap<ValueId, ValueId>,
    tuple_gets: FastHashMap<ValueId, (u32, ValueId)>,
    ne_inputs: FastHashMap<ValueId, (ValueId, ValueId)>,
    array_lens: FastHashMap<ValueId, ValueId>,
    gt_inputs: FastHashMap<ValueId, (ValueId, ValueId)>,
    dispatch: Option<EulerDispatch>,
}

#[derive(Clone, Default)]
struct EnterEnv {
    work_chain: FastHashSet<ValueId>,
    node_vals: FastHashSet<ValueId>,
    subterm_vals: FastHashSet<ValueId>,
    /// `true` => nonzero `ConstVal::Int` (exit phase); `false` => `ConstVal::Int(0)` (enter phase).
    int_consts: FastHashMap<ValueId, bool>,
    valid_frames: FastHashSet<ValueId>,
}

struct PendingGamma {
    out_v: Option<ValueId>,
    remaining: Vec<(RegionId, EnterEnv)>,
    all_ok: bool,
}

struct EnterFrame {
    rid: RegionId,
    node_idx: usize,
    env: EnterEnv,
    pending_gamma: Option<PendingGamma>,
}

/// Independently verifies that `fid` is a compiler-synthesized non-exported
/// Euler-tour `.fold`/`.map` driver matching `crates/zed-zir/src/rec/emit.rs`.
pub(crate) fn is_verified_euler_driver(
    module: &ZirModule,
    fid: FuncId,
    interner: &Interner,
    known_user_funcs: &FastHashSet<FuncId>,
) -> bool {
    if known_user_funcs.contains(&fid) {
        return false;
    }
    module.funcs.get(fid).is_some_and(|func| {
        !func.exported
            && matches!(interner.resolve(func.name), Some("fold" | "map"))
            && module.regions.get(func.body).is_some_and(|root| {
                if root.params.len() != 2 {
                    return false;
                }
                let mut theta_body = None;
                for &nid in &root.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        match node.kind {
                            NodeKind::Theta { body } => {
                                if theta_body.is_some() {
                                    return false;
                                }
                                theta_body = Some(body);
                            }
                            NodeKind::Apply { .. }
                            | NodeKind::Gamma { .. }
                            | NodeKind::Lambda { .. }
                            | NodeKind::ElseHandle { .. } => return false,
                            _ => {}
                        }
                    }
                }
                theta_body.is_some_and(|tb| verify_euler_theta(module, fid, tb, known_user_funcs))
            })
    })
}

fn verify_euler_theta(
    module: &ZirModule,
    driver_fid: FuncId,
    tb: RegionId,
    known_user_funcs: &FastHashSet<FuncId>,
) -> bool {
    module.regions.get(tb).is_some_and(|reg| {
        if reg.params.len() < 4 || reg.results.len() != reg.params.len() + 1 {
            return false;
        }
        let work_p = reg.params[0];
        let mut scan = EulerThetaScan::default();
        for &nid in &reg.nodes {
            if !scan_euler_theta_node(module, nid, &mut scan) {
                return false;
            }
        }
        let Some(ref disp) = scan.dispatch else {
            return false;
        };
        if !verify_euler_pop_and_pred(&scan, work_p, disp) || reg.results[1] != disp.next_work {
            return false;
        }
        let Some(&(len_v, rhs_v)) = scan.gt_inputs.get(&reg.results[0]) else {
            return false;
        };
        let [br_enter, br_exit] = disp.branches;
        scan.zero_vals.contains(&rhs_v)
            && scan.array_lens.get(&len_v) == Some(&disp.next_work)
            && verify_dispatch_branch(module, driver_fid, br_enter, false, known_user_funcs)
            && verify_dispatch_branch(module, driver_fid, br_exit, true, known_user_funcs)
    })
}

fn verify_euler_pop_and_pred(scan: &EulerThetaScan, work_p: ValueId, disp: &EulerDispatch) -> bool {
    let (Some(&(0, popped)), Some(&(2, frame)), Some(&(lhs, rhs))) = (
        scan.tuple_gets.get(&disp.fwd0),
        scan.tuple_gets.get(&disp.fwd2),
        scan.ne_inputs.get(&disp.pred),
    ) else {
        return false;
    };
    let is_phase = |v: ValueId| scan.tuple_gets.get(&v) == Some(&(0, frame));
    scan.array_pops.get(&popped) == Some(&work_p)
        && scan.tuple_gets.get(&frame) == Some(&(1, popped))
        && ((is_phase(lhs) && scan.zero_vals.contains(&rhs))
            || (is_phase(rhs) && scan.zero_vals.contains(&lhs)))
}

fn scan_euler_theta_node(module: &ZirModule, nid: NodeId, scan: &mut EulerThetaScan) -> bool {
    module.nodes.get(nid).is_some_and(|node| {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        let out0 = outs.first().copied();
        match (node.kind, out0) {
            (NodeKind::Const(cid), Some(o))
                if matches!(module.const_val(cid), Some(ConstVal::Int(n)) if n == &Int::zero()) =>
            {
                scan.zero_vals.insert(o);
            }
            (NodeKind::Prim(PrimOp::ArrayPop), Some(o)) if ins.len() == 1 => {
                scan.array_pops.insert(o, ins[0]);
            }
            (NodeKind::Prim(PrimOp::TupleGet(idx)), Some(o)) if ins.len() == 1 => {
                scan.tuple_gets.insert(o, (idx, ins[0]));
            }
            (NodeKind::Prim(PrimOp::Ne), Some(o)) if ins.len() == 2 => {
                scan.ne_inputs.insert(o, (ins[0], ins[1]));
            }
            (NodeKind::Prim(PrimOp::ArrayLen), Some(o)) if ins.len() == 1 => {
                scan.array_lens.insert(o, ins[0]);
            }
            (NodeKind::Prim(PrimOp::Gt), Some(o)) if ins.len() == 2 => {
                scan.gt_inputs.insert(o, (ins[0], ins[1]));
            }
            (NodeKind::Gamma { branches }, Some(o)) => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                if scan.dispatch.is_some() || brs.len() != 2 || outs.len() != 2 || ins.len() < 4 {
                    return false;
                }
                scan.dispatch = Some(EulerDispatch {
                    pred: ins[0],
                    fwd0: ins[1],
                    fwd2: ins[3],
                    branches: [brs[0], brs[1]],
                    next_work: o,
                });
            }
            (
                NodeKind::Theta { .. }
                | NodeKind::Apply { .. }
                | NodeKind::Lambda { .. }
                | NodeKind::ElseHandle { .. },
                _,
            ) => return false,
            _ => {}
        }
        true
    })
}

fn verify_dispatch_branch(
    module: &ZirModule,
    driver_fid: FuncId,
    br: RegionId,
    is_exit: bool,
    known_user_funcs: &FastHashSet<FuncId>,
) -> bool {
    module.regions.get(br).is_some_and(|reg| {
        if reg.params.len() < 3 || reg.results.len() != 2 {
            return false;
        }
        let mut helper: Option<(FuncId, ValueId, Vec<ValueId>)> = None;
        for &nid in &reg.nodes {
            if let Some(node) = module.nodes.get(nid) {
                let ins = module.node_inputs(nid).unwrap_or(&[]);
                let outs = module.node_outputs(nid).unwrap_or(&[]);
                match node.kind {
                    NodeKind::Apply {
                        target: ApplyTarget::Direct(callee),
                    } => {
                        if helper.is_some()
                            || callee == driver_fid
                            || known_user_funcs.contains(&callee)
                        {
                            return false;
                        }
                        helper = outs.first().map(|&o| (callee, o, ins.to_vec()));
                    }
                    NodeKind::Apply {
                        target: ApplyTarget::Indirect,
                    }
                    | NodeKind::Theta { .. }
                    | NodeKind::Gamma { .. }
                    | NodeKind::Lambda { .. }
                    | NodeKind::ElseHandle { .. } => return false,
                    _ => {}
                }
            }
        }
        helper.is_some_and(|(callee, out0, args)| {
            if is_exit {
                reg.results[0] == reg.params[0]
                    && reg.results[1] == out0
                    && is_verified_euler_exit(module, callee, known_user_funcs)
            } else {
                reg.results[0] == out0
                    && args.len() >= 2
                    && args[0] == reg.params[0]
                    && args[1] == reg.params[2]
                    && verify_euler_enter_fn(module, callee, known_user_funcs)
            }
        })
    })
}

fn verify_euler_enter_fn(
    module: &ZirModule,
    fid: FuncId,
    known_user_funcs: &FastHashSet<FuncId>,
) -> bool {
    module.funcs.get(fid).is_some_and(|func| {
        !func.exported
            && !known_user_funcs.contains(&fid)
            && module.regions.get(func.body).is_some_and(|root| {
                root.params.len() >= 2
                    && root.results.len() == 1
                    && walk_euler_enter(module, func.body, root.params[0], root.params[1])
            })
    })
}

fn walk_euler_enter(module: &ZirModule, body: RegionId, work_p: ValueId, node_p: ValueId) -> bool {
    let mut env = EnterEnv::default();
    env.work_chain.insert(work_p);
    env.node_vals.insert(node_p);
    let mut visited: FastHashSet<RegionId> = [body].into_iter().collect();
    let mut stack = vec![EnterFrame {
        rid: body,
        node_idx: 0,
        env,
        pending_gamma: None,
    }];
    let mut final_ok = false;
    while let Some(top) = stack.last_mut() {
        if let Some(ref mut pg) = top.pending_gamma {
            if let Some((br, cenv)) = pg.remaining.pop() {
                if !visited.insert(br) {
                    return false;
                }
                stack.push(EnterFrame {
                    rid: br,
                    node_idx: 0,
                    env: cenv,
                    pending_gamma: None,
                });
                continue;
            }
            if let Some(PendingGamma {
                out_v: Some(ov),
                all_ok: true,
                ..
            }) = top.pending_gamma.take()
            {
                top.env.work_chain.insert(ov);
            }
            continue;
        }
        let Some(reg) = module.regions.get(top.rid) else {
            return false;
        };
        if let Some(&nid) = reg.nodes.get(top.node_idx) {
            top.node_idx += 1;
            if !step_enter_node(module, reg, nid, top) {
                return false;
            }
            continue;
        }
        let res_ok = reg.results.len() == 1 && top.env.work_chain.contains(&reg.results[0]);
        stack.pop();
        if let Some(parent) = stack.last_mut() {
            if let Some(ref mut pg) = parent.pending_gamma {
                pg.all_ok &= res_ok;
            }
        } else {
            final_ok = res_ok;
        }
    }
    final_ok
}

fn step_enter_node(
    module: &ZirModule,
    reg: &zed_zir::Region,
    nid: NodeId,
    frame: &mut EnterFrame,
) -> bool {
    module.nodes.get(nid).is_some_and(|node| {
        let ins = module.node_inputs(nid).unwrap_or(&[]);
        let outs = module.node_outputs(nid).unwrap_or(&[]);
        match (node.kind, outs.first().copied()) {
            (NodeKind::Const(cid), Some(o)) => {
                if let Some(ConstVal::Int(n)) = module.const_val(cid) {
                    frame.env.int_consts.insert(o, n != &Int::zero());
                }
            }
            (NodeKind::LoadParam { index }, Some(o)) => {
                if let Some(&p) = reg.params.get(index as usize) {
                    copy_enter_val(&mut frame.env, p, o);
                }
            }
            (NodeKind::Prim(op), Some(o)) => step_enter_prim(op, ins, o, &mut frame.env),
            (NodeKind::Gamma { branches }, out0) => {
                let brs = module.gamma_branches(branches).unwrap_or(&[]);
                let fwd = ins.get(1..).unwrap_or(&[]);
                let mut children = Vec::with_capacity(brs.len());
                for &br in brs.iter().rev() {
                    if let Some(breg) = module.regions.get(br) {
                        let mut cenv = frame.env.clone();
                        for (&src, &dst) in fwd.iter().zip(breg.params.iter()) {
                            copy_enter_val(&mut cenv, src, dst);
                        }
                        children.push((br, cenv));
                    }
                }
                if brs.is_empty() || children.len() != brs.len() {
                    return false;
                }
                frame.pending_gamma = Some(PendingGamma {
                    out_v: (outs.len() == 1).then_some(out0).flatten(),
                    remaining: children,
                    all_ok: true,
                });
            }
            (
                NodeKind::Theta { .. }
                | NodeKind::Apply { .. }
                | NodeKind::Lambda { .. }
                | NodeKind::ElseHandle { .. },
                _,
            ) => return false,
            _ => {}
        }
        true
    })
}

fn copy_enter_val(env: &mut EnterEnv, src: ValueId, dst: ValueId) {
    if env.work_chain.contains(&src) {
        env.work_chain.insert(dst);
    }
    if env.node_vals.contains(&src) {
        env.node_vals.insert(dst);
    }
    if env.subterm_vals.contains(&src) {
        env.subterm_vals.insert(dst);
    }
    if let Some(&nz) = env.int_consts.get(&src) {
        env.int_consts.insert(dst, nz);
    }
    if env.valid_frames.contains(&src) {
        env.valid_frames.insert(dst);
    }
}

fn step_enter_prim(op: PrimOp, ins: &[ValueId], o: ValueId, env: &mut EnterEnv) {
    match op {
        PrimOp::AtomPayload
            if ins.len() == 1
                && (env.node_vals.contains(&ins[0]) || env.subterm_vals.contains(&ins[0])) =>
        {
            env.subterm_vals.insert(o);
        }
        PrimOp::TupleGet(_) if ins.len() == 1 && env.subterm_vals.contains(&ins[0]) => {
            env.subterm_vals.insert(o);
        }
        PrimOp::TupleMake
            if ins.len() == 4
                && env
                    .int_consts
                    .get(&ins[0])
                    .is_some_and(|&is_exit| is_exit || env.subterm_vals.contains(&ins[2])) =>
        {
            env.valid_frames.insert(o);
        }
        PrimOp::ArrayPush
            if ins.len() == 2
                && env.work_chain.contains(&ins[0])
                && env.valid_frames.contains(&ins[1]) =>
        {
            env.work_chain.insert(o);
        }
        _ => {}
    }
}

fn is_verified_euler_exit(
    module: &ZirModule,
    fid: FuncId,
    known_user_funcs: &FastHashSet<FuncId>,
) -> bool {
    module.funcs.get(fid).is_some_and(|func| {
        if func.exported || known_user_funcs.contains(&fid) {
            return false;
        }
        let mut stack = vec![func.body];
        let mut visited: FastHashSet<RegionId> = FastHashSet::default();
        while let Some(rid) = stack.pop() {
            if !visited.insert(rid) {
                return false;
            }
            if let Some(reg) = module.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = module.nodes.get(nid) {
                        match node.kind {
                            NodeKind::Gamma { branches } => {
                                for &br in module.gamma_branches(branches).unwrap_or(&[]) {
                                    stack.push(br);
                                }
                            }
                            NodeKind::Apply {
                                target: ApplyTarget::Indirect,
                            } => {}
                            NodeKind::Theta { .. }
                            | NodeKind::Lambda { .. }
                            | NodeKind::ElseHandle { .. }
                            | NodeKind::Apply { .. } => return false,
                            _ => {}
                        }
                    }
                }
            }
        }
        true
    })
}
