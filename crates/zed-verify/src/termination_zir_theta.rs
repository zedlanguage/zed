//! Iterative ZIR `Theta` loop progress extractor (`design/03-04`).

use zed_hash::{FastHashMap, FastHashSet};
use zed_num::Int;
use zed_zir::{ConstVal, NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule};

use crate::linear::LinearIneq;
use crate::termination_zir_ineq::{
    AffineArena, FlatArg, ValModel, build_theta_order_ineqs, eval_prim_model,
};
use crate::termination_zir_theta_check::{apply_pred_assumption, finalize_theta_leaf};
use crate::termination_zir_walk::is_non_int_numeric;

const MAX_THETA_PATHS: usize = 256;

/// Loop-carried state slot tracked inside a `Theta` body.
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) enum ThetaSlot {
    Param(u32),
    ArraySlot { param: u32, index: u64 },
}

/// Dependency classification for one RHS operand of a monotone fixpoint join.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum JoinDep {
    OuterOrConst,
    Param(u32),
    NonInvariant,
}

/// Abstract update of a carried `ThetaSlot` on one continuation path.
pub(crate) enum ThetaSlotUpdate {
    Invariant,
    Expr(FlatArg),
    MonotoneJoin(Vec<JoinDep>),
    DeterministicOverwrite(Vec<JoinDep>),
    Unknown,
}

/// Summary of one continuation exit path (`cont != ConstVal::Bool(false)`).
pub(crate) struct ThetaContPath {
    pub(crate) cont_guards: Vec<LinearIneq>,
    pub(crate) cont_fix_stops: Vec<ThetaSlot>,
    pub(crate) slot_updates: FastHashMap<ThetaSlot, ThetaSlotUpdate>,
    pub(crate) slot_var: FastHashMap<ThetaSlot, u32>,
    pub(crate) inv_params: FastHashSet<u32>,
    pub(crate) preserved_arr_params: FastHashSet<u32>,
    pub(crate) outer_inv_vars: Vec<u32>,
}

/// Extracted progress summary for a single ZIR `NodeKind::Theta { body }`.
pub(crate) struct ZirThetaInfo {
    pub(crate) param_count: u32,
    pub(crate) path_overflow: bool,
    pub(crate) cont_paths: Vec<ThetaContPath>,
}

#[derive(Clone)]
pub(crate) enum BoolPred {
    Const(bool),
    Cmp {
        true_ineq: LinearIneq,
        false_ineq: LinearIneq,
    },
    Not(Box<BoolPred>),
    And(Vec<BoolPred>),
    FixEq(ThetaSlot, ValueId),
    Unknown,
}

#[derive(Clone)]
struct GammaOutInfo {
    nid: NodeId,
    out_idx: usize,
    pred: ValueId,
    fwd: Vec<ValueId>,
    brs: Vec<RegionId>,
}

#[derive(Clone, Default)]
pub(crate) struct ThetaFrame {
    pub(crate) region: RegionId,
    pub(crate) guards: Vec<LinearIneq>,
    pub(crate) fix_stops: Vec<(ThetaSlot, ValueId)>,
    pub(crate) models: FastHashMap<ValueId, ValModel>,
    pub(crate) slot_origin: FastHashMap<ValueId, ThetaSlot>,
    pub(crate) slot_var: FastHashMap<ThetaSlot, u32>,
    pub(crate) next_var: u32,
    pub(crate) arr_writes: FastHashMap<(ValueId, u64), ValueId>,
    pub(crate) arr_base: FastHashMap<ValueId, u32>,
    pub(crate) monotone_vals: FastHashMap<ValueId, (ThetaSlot, bool, Vec<ValueId>)>,
    pub(crate) bool_preds: FastHashMap<ValueId, BoolPred>,
    pub(crate) val_alias: FastHashMap<ValueId, ValueId>,
    pub(crate) local_vals: FastHashSet<ValueId>,
    pub(crate) outer_inv_vars: Vec<u32>,
}

pub(crate) fn canonical_val(frame: &ThetaFrame, vid: ValueId) -> ValueId {
    frame.val_alias.get(&vid).copied().unwrap_or(vid)
}

/// Iteratively extracts all continuation paths (`cont != false`) of a `Theta` body.
pub(crate) fn extract_theta_info(module: &ZirModule, body: RegionId) -> ZirThetaInfo {
    let mut info = ZirThetaInfo {
        param_count: 0,
        path_overflow: true,
        cont_paths: Vec::new(),
    };
    let Some(root_reg) = module.regions.get(body) else {
        return info;
    };
    let param_count = root_reg.params.len() as u32;
    info.param_count = param_count;
    info.path_overflow = false;
    let mut arena = AffineArena::default();
    let mut work = vec![build_init_frame(module, body, &root_reg.params)];
    let mut visited = 0usize;
    while let Some(mut frame) = work.pop() {
        visited += 1;
        if visited > MAX_THETA_PATHS || info.cont_paths.len() + work.len() >= MAX_THETA_PATHS {
            info.path_overflow = true;
            break;
        }
        let Some(reg) = module
            .regions
            .get(frame.region)
            .filter(|r| !r.results.is_empty())
        else {
            info.path_overflow = true;
            continue;
        };
        let mut gamma_outs: FastHashMap<ValueId, GammaOutInfo> = FastHashMap::default();
        for &nid in &reg.nodes {
            step_theta_node(module, nid, &mut frame, &mut arena, &mut gamma_outs);
        }
        if let Some(first) = matching_single_gamma(&reg.results, root_reg.params.len(), &gamma_outs)
        {
            expand_theta_gamma(module, &frame, &first, &mut work);
            continue;
        }
        if let Some(path) = finalize_theta_leaf(&frame, &arena, &reg.results, param_count) {
            info.cont_paths.push(path);
        }
    }
    info
}

fn build_init_frame(module: &ZirModule, body: RegionId, params: &[ValueId]) -> ThetaFrame {
    let mut init = ThetaFrame {
        region: body,
        next_var: params.len() as u32,
        ..ThetaFrame::default()
    };
    for (idx, &p_vid) in params.iter().enumerate() {
        let p = idx as u32;
        init.local_vals.insert(p_vid);
        if !is_non_int_numeric(module, p_vid) {
            init.models.insert(p_vid, ValModel::Param(p));
        }
        init.slot_origin.insert(p_vid, ThetaSlot::Param(p));
        init.slot_var.insert(ThetaSlot::Param(p), p);
        init.arr_base.insert(p_vid, p);
    }
    init
}

fn matching_single_gamma(
    results: &[ValueId],
    param_len: usize,
    gamma_outs: &FastHashMap<ValueId, GammaOutInfo>,
) -> Option<GammaOutInfo> {
    if results.len() != param_len + 1 {
        return None;
    }
    let first = gamma_outs.get(&results[0])?;
    let all_match = results.iter().enumerate().all(|(k, r)| {
        gamma_outs
            .get(r)
            .is_some_and(|g| g.nid == first.nid && g.out_idx == k)
    });
    all_match.then(|| first.clone())
}

fn step_theta_node(
    module: &ZirModule,
    nid: NodeId,
    frame: &mut ThetaFrame,
    arena: &mut AffineArena,
    gamma_outs: &mut FastHashMap<ValueId, GammaOutInfo>,
) {
    let Some(node) = module.nodes.get(nid) else {
        return;
    };
    let inputs = module.node_inputs(nid).unwrap_or(&[]);
    let outputs = module.node_outputs(nid).unwrap_or(&[]);
    for &out in outputs {
        frame.local_vals.insert(out);
    }
    match node.kind {
        NodeKind::LoadParam { index } => {
            if let Some(p_vid) = module
                .regions
                .get(node.region)
                .and_then(|r| r.params.get(index as usize))
                .copied()
                && let Some(&out) = outputs.first()
            {
                copy_val_state(frame, p_vid, out);
            }
        }
        NodeKind::Const(cid) => {
            if let (Some(cv), Some(&out)) = (module.const_val(cid), outputs.first()) {
                match cv {
                    ConstVal::Int(n) => {
                        let id = arena.push_const(n.clone());
                        frame.models.insert(out, ValModel::Affine(id));
                    }
                    ConstVal::Bool(b) => {
                        frame.bool_preds.insert(out, BoolPred::Const(*b));
                    }
                    _ => {}
                }
            }
        }
        NodeKind::Prim(op) => step_theta_prim(module, op, inputs, outputs, frame, arena),
        NodeKind::Gamma { branches } => {
            if let Some(&pred) = inputs.first() {
                let fwd = inputs.get(1..).unwrap_or(&[]).to_vec();
                let brs = module.gamma_branches(branches).unwrap_or(&[]).to_vec();
                for (out_idx, &out) in outputs.iter().enumerate() {
                    gamma_outs.insert(
                        out,
                        GammaOutInfo {
                            nid,
                            out_idx,
                            pred,
                            fwd: fwd.clone(),
                            brs: brs.clone(),
                        },
                    );
                }
            }
        }
        _ => {}
    }
}

fn copy_val_state(frame: &mut ThetaFrame, src: ValueId, dst: ValueId) {
    frame.val_alias.insert(dst, canonical_val(frame, src));
    if let Some(&m) = frame.models.get(&src) {
        frame.models.insert(dst, m);
    }
    if let Some(&s) = frame.slot_origin.get(&src) {
        frame.slot_origin.insert(dst, s);
    }
    if let Some(&b) = frame.arr_base.get(&src) {
        frame.arr_base.insert(dst, b);
        let copied: Vec<(u64, ValueId)> = frame
            .arr_writes
            .iter()
            .filter_map(|(&(vid, i), &v)| (vid == src).then_some((i, v)))
            .collect();
        for (i, v) in copied {
            frame.arr_writes.insert((dst, i), v);
        }
    }
    if let Some(mv) = frame.monotone_vals.get(&src).cloned() {
        frame.monotone_vals.insert(dst, mv);
    }
    if let Some(p) = frame.bool_preds.get(&src).cloned() {
        frame.bool_preds.insert(dst, p);
    }
}

fn step_theta_prim(
    module: &ZirModule,
    op: PrimOp,
    inputs: &[ValueId],
    outputs: &[ValueId],
    frame: &mut ThetaFrame,
    arena: &mut AffineArena,
) {
    let Some(&out) = outputs.first() else {
        return;
    };
    let non_int =
        is_non_int_numeric(module, out) || inputs.iter().any(|&v| is_non_int_numeric(module, v));
    if !non_int && let Some(m) = eval_prim_model(op, inputs, &frame.models, arena) {
        frame.models.insert(out, m);
    }
    match op {
        PrimOp::ArrayGet if inputs.len() == 2 => record_theta_array_get(inputs, out, frame, arena),
        PrimOp::ArraySet if inputs.len() == 3 => record_theta_array_set(inputs, out, frame, arena),
        PrimOp::ArrayMake => {
            // A fresh generation-state array: every slot is written explicitly.
            for (idx, &v) in (0u64..).zip(inputs) {
                frame.arr_writes.insert((out, idx), v);
            }
        }
        PrimOp::SetUnion | PrimOp::SetInsert | PrimOp::BitOr | PrimOp::Or if inputs.len() >= 2 => {
            record_monotone_join(inputs[0], &[inputs[1]], false, out, frame);
        }
        PrimOp::MapSet if inputs.len() >= 3 => {
            record_monotone_join(inputs[0], &[inputs[1], inputs[2]], true, out, frame);
        }
        PrimOp::Not if inputs.len() == 1 => {
            if let Some(inner) = frame.bool_preds.get(&inputs[0]).cloned() {
                frame.bool_preds.insert(out, BoolPred::Not(Box::new(inner)));
            }
        }
        PrimOp::And if inputs.len() == 2 => {
            let p0 = frame
                .bool_preds
                .get(&inputs[0])
                .cloned()
                .unwrap_or(BoolPred::Unknown);
            let p1 = frame
                .bool_preds
                .get(&inputs[1])
                .cloned()
                .unwrap_or(BoolPred::Unknown);
            frame.bool_preds.insert(out, BoolPred::And(vec![p0, p1]));
        }
        PrimOp::Lt | PrimOp::Le | PrimOp::Gt | PrimOp::Ge | PrimOp::Eq | PrimOp::Ne
            if inputs.len() == 2 && !non_int =>
        {
            let pred = build_theta_cmp_pred(op, inputs[0], inputs[1], frame, arena);
            frame.bool_preds.insert(out, pred);
        }
        _ => {}
    }
}

fn record_monotone_join(
    base_v: ValueId,
    rhs_vals: &[ValueId],
    is_overwrite: bool,
    out: ValueId,
    frame: &mut ThetaFrame,
) {
    if let Some(&slot) = frame.slot_origin.get(&base_v) {
        let v = (slot, is_overwrite, rhs_vals.to_vec());
        frame.monotone_vals.insert(out, v);
    } else if let Some((slot, prev_ow, mut deps)) = frame.monotone_vals.get(&base_v).cloned() {
        deps.extend_from_slice(rhs_vals);
        frame
            .monotone_vals
            .insert(out, (slot, prev_ow || is_overwrite, deps));
    }
}

fn record_theta_array_get(
    inputs: &[ValueId],
    out: ValueId,
    frame: &mut ThetaFrame,
    arena: &AffineArena,
) {
    let Some(idx_i) = frame
        .models
        .get(&inputs[1])
        .and_then(|&m| arena.as_const_int(m))
        .and_then(Int::as_small)
        .and_then(|v| u64::try_from(v).ok())
    else {
        return;
    };
    if let Some(&written_v) = frame.arr_writes.get(&(inputs[0], idx_i)) {
        copy_val_state(frame, written_v, out);
        return;
    }
    let Some(&arr_p) = frame.arr_base.get(&inputs[0]) else {
        return;
    };
    let slot = ThetaSlot::ArraySlot {
        param: arr_p,
        index: idx_i,
    };
    let var = *frame.slot_var.entry(slot).or_insert_with(|| {
        let v = frame.next_var;
        frame.next_var = frame.next_var.saturating_add(1);
        v
    });
    frame.models.insert(out, ValModel::Param(var));
    frame.slot_origin.insert(out, slot);
}

fn record_theta_array_set(
    inputs: &[ValueId],
    out: ValueId,
    frame: &mut ThetaFrame,
    arena: &AffineArena,
) {
    let Some(idx_i) = frame
        .models
        .get(&inputs[1])
        .and_then(|&m| arena.as_const_int(m))
        .and_then(Int::as_small)
        .and_then(|v| u64::try_from(v).ok())
    else {
        return;
    };
    let Some(&arr_p) = frame.arr_base.get(&inputs[0]) else {
        return;
    };
    frame.arr_base.insert(out, arr_p);
    let prev: Vec<_> = frame
        .arr_writes
        .iter()
        .filter_map(|(&(vid, i), &v)| (vid == inputs[0]).then_some((i, v)))
        .collect();
    frame
        .arr_writes
        .extend(prev.into_iter().map(|(i, v)| ((out, i), v)));
    frame.arr_writes.insert((out, idx_i), inputs[2]);
}

fn ensure_var_for_value(frame: &mut ThetaFrame, vid: ValueId) -> ValModel {
    if let Some(&m) = frame.models.get(&vid) {
        return m;
    }
    let var = frame.next_var;
    frame.next_var = frame.next_var.saturating_add(1);
    if !frame.local_vals.contains(&vid) {
        frame.outer_inv_vars.push(var);
    }
    let m = ValModel::Param(var);
    frame.models.insert(vid, m);
    m
}

fn match_fix_pair(
    frame: &ThetaFrame,
    mono_v: ValueId,
    orig_v: ValueId,
) -> Option<(ThetaSlot, ValueId)> {
    let (ms, _, _) = frame.monotone_vals.get(&mono_v)?;
    let os = frame.slot_origin.get(&orig_v)?;
    (ms == os).then_some((*ms, canonical_val(frame, mono_v)))
}

fn build_theta_cmp_pred(
    op: PrimOp,
    lhs: ValueId,
    rhs: ValueId,
    frame: &mut ThetaFrame,
    arena: &AffineArena,
) -> BoolPred {
    if matches!(op, PrimOp::Eq | PrimOp::Ne) {
        if let Some((slot, new_v)) =
            match_fix_pair(frame, lhs, rhs).or_else(|| match_fix_pair(frame, rhs, lhs))
        {
            let eq = BoolPred::FixEq(slot, new_v);
            return if op == PrimOp::Eq {
                eq
            } else {
                BoolPred::Not(Box::new(eq))
            };
        }
        return BoolPred::Unknown;
    }
    let (lm_v, rm_v) = (
        ensure_var_for_value(frame, lhs),
        ensure_var_for_value(frame, rhs),
    );
    build_theta_order_ineqs(op, lm_v, rm_v, arena).map_or(
        BoolPred::Unknown,
        |(true_ineq, false_ineq)| BoolPred::Cmp {
            true_ineq,
            false_ineq,
        },
    )
}

fn expand_theta_gamma(
    module: &ZirModule,
    frame: &ThetaFrame,
    ginfo: &GammaOutInfo,
    work: &mut Vec<ThetaFrame>,
) {
    let pred = frame
        .bool_preds
        .get(&ginfo.pred)
        .cloned()
        .unwrap_or(BoolPred::Unknown);
    let is_binary = ginfo.brs.len() == 2;
    for (idx, &br) in ginfo.brs.iter().enumerate() {
        let mut child = frame.clone();
        child.region = br;
        if let Some(br_reg) = module.regions.get(br) {
            for (p_idx, &p_vid) in br_reg.params.iter().enumerate() {
                child.local_vals.insert(p_vid);
                if let Some(&src) = ginfo.fwd.get(p_idx) {
                    copy_val_state(&mut child, src, p_vid);
                }
            }
        }
        if is_binary {
            apply_pred_assumption(&pred, idx == 1, &mut child.guards, &mut child.fix_stops);
        }
        work.push(child);
    }
}
