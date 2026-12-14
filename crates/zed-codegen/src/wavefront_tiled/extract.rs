//! Fail-closed ZIR extractor for declarative 2D `Ring2` `(1, 1)` hyperplane
//! wavefront families (`Wave O3-B` / `P0-5`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::extract_body::BodyLowerCtx;
use crate::loop_gen_body::{BodyInst, LoopBodyKind, LoopBodyProgram, compute_loop_body_digest};
use crate::proof_opts::ModuleOptPlan;
use crate::wavefront_tiled::unswitch::{SeqElemKind, WavefrontTileInputSpec};

/// Extracted read-only 1D sequence binding (`a[i - 1]` or `b[j - 1]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SeqInputBinding {
    /// Loop-invariant ZIR sequence value (`[int]` or `Bytes`).
    pub value: ValueId,
    /// Element representation (`I64` or `U8`).
    pub kind: SeqElemKind,
    /// Optional constant default from `else #outOfBounds -> k`.
    pub default_val: Option<i64>,
}

/// Verified declarative 2D `Ring2` hyperplane family ready for `W7` tiled dispatch.
#[derive(Clone, Debug)]
pub struct ExtractedWavefront2DFamily {
    /// Outer `NodeKind::Theta` (`i in 1..=m`) replaced by the fast path.
    pub outer_theta: NodeId,
    /// Nested inner `NodeKind::Theta` (`j in 1..=n`).
    pub inner_theta: NodeId,
    /// Outer upper bound `m` (`i <= hi0_v`).
    pub hi0_v: ValueId,
    /// Inner upper bound `n` (`j <= hi1_v`).
    pub hi1_v: ValueId,
    /// Whether outer `Theta` carries and returns `last_col` (`outputs[3]`).
    pub needs_last_col: bool,
    /// Optional row sequence `a[i - 1]`.
    pub a_seq: Option<SeqInputBinding>,
    /// Optional column sequence `b[j - 1]`.
    pub b_seq: Option<SeqInputBinding>,
    /// Loop-invariant captured scalar `i64`/`bool` values passed via `extras_ptr`.
    pub extra_vals: Vec<ValueId>,
    /// Verified left-column boundary `D[i][0]` program (`params = [i, extras...]`).
    pub col0_body: LoopBodyProgram,
    /// Verified 2D cell recurrence `D[r][c]` program (`params = [ca, cb, up, left, diag, r, c, extras...]`).
    pub cell_body: LoopBodyProgram,
    /// True iff `proof_opts` proved all cell/boundary arithmetic `UnboxedI64`.
    pub unboxed_proven: bool,
}

impl ExtractedWavefront2DFamily {
    /// Builds the [`WavefrontTileInputSpec`] for lowering this family's tile callback.
    #[must_use]
    pub fn input_spec(&self) -> WavefrontTileInputSpec {
        WavefrontTileInputSpec {
            a_kind: self.a_seq.map_or(SeqElemKind::None, |s| s.kind),
            b_kind: self.b_seq.map_or(SeqElemKind::None, |s| s.kind),
            extra_count: self.extra_vals.len(),
        }
    }
}

pub(super) fn const_int(zir: &ZirModule, vid: ValueId) -> Option<i64> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Int(n) => n.to_i64(),
        _ => None,
    }
}

pub(super) fn const_bool(zir: &ZirModule, vid: ValueId) -> Option<bool> {
    let ValueOrigin::NodeOutput { node, .. } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Const(cid) = zir.nodes.get(node)?.kind else {
        return None;
    };
    match zir.const_val(cid)? {
        ConstVal::Bool(b) => Some(*b),
        _ => None,
    }
}

pub(super) fn prim_node(zir: &ZirModule, vid: ValueId) -> Option<(NodeId, PrimOp, &[ValueId])> {
    let ValueOrigin::NodeOutput { node, index: 0 } = zir.values.get(vid)?.origin else {
        return None;
    };
    let NodeKind::Prim(op) = zir.nodes.get(node)?.kind else {
        return None;
    };
    Some((node, op, zir.node_inputs(node).unwrap_or(&[])))
}

pub(super) fn is_var_minus_one(zir: &ZirModule, vid: ValueId, target: ValueId) -> bool {
    let Some((_, op, ins)) = prim_node(zir, vid) else {
        return false;
    };
    if ins.len() != 2 {
        return false;
    }
    match op {
        PrimOp::Sub => ins[0] == target && const_int(zir, ins[1]) == Some(1),
        PrimOp::Add => {
            (ins[0] == target && const_int(zir, ins[1]) == Some(-1))
                || (ins[1] == target && const_int(zir, ins[0]) == Some(-1))
        }
        _ => false,
    }
}

pub(super) fn is_var_plus_one(zir: &ZirModule, vid: ValueId, target: ValueId) -> bool {
    let Some((_, PrimOp::Add, ins)) = prim_node(zir, vid) else {
        return false;
    };
    ins.len() == 2
        && ((ins[0] == target && const_int(zir, ins[1]) == Some(1))
            || (ins[1] == target && const_int(zir, ins[0]) == Some(1)))
}

pub(super) fn is_array_of_int(zir: &ZirModule, vid: ValueId) -> bool {
    let Some(fact) = zir.edge_fact(vid) else {
        return false;
    };
    matches!(&fact.ty, ZirType::Array(inner) if matches!(inner.as_ref(), ZirType::Int))
}

pub(super) fn has_no_conflicting_wavefront_plan(zir: &ZirModule, outer_nid: NodeId) -> bool {
    let Some(span) = zir.node_span(outer_nid) else {
        return true;
    };
    for p in &zir.theta_plans {
        if p.span == span
            && let Some(w) = &p.wavefront
            && (w.normal != [1, 1]
                || w.dependence_vectors
                    .iter()
                    .any(|d| !matches!(d.as_slice(), [1, 0] | [0, 1] | [1, 1])))
        {
            return false;
        }
    }
    true
}

fn build_region_func_map(zir: &ZirModule) -> FastHashMap<RegionId, FuncId> {
    let mut map = FastHashMap::default();
    for (fid, f) in zir.funcs.iter_enumerated() {
        let mut stack = vec![f.body];
        while let Some(rid) = stack.pop() {
            if map.insert(rid, fid).is_some() {
                continue;
            }
            if let Some(reg) = zir.regions.get(rid) {
                for &nid in &reg.nodes {
                    if let Some(node) = zir.nodes.get(nid) {
                        crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
                    }
                }
            }
        }
    }
    map
}

fn collect_nested_regions(zir: &ZirModule, root: RegionId) -> zed_hash::FastHashSet<RegionId> {
    let mut set = zed_hash::FastHashSet::default();
    let mut stack = vec![root];
    while let Some(rid) = stack.pop() {
        if !set.insert(rid) {
            continue;
        }
        if let Some(reg) = zir.regions.get(rid) {
            for &nid in &reg.nodes {
                if let Some(node) = zir.nodes.get(nid) {
                    crate::ssa_lower_frame::push_child_regions(zir, node.kind, &mut stack);
                }
            }
        }
    }
    set
}

pub(super) fn unwrap_inner_theta_and_pre(
    zir: &ZirModule,
    cur_after: ValueId,
) -> Option<(NodeId, ValueId, ValueId, Option<ValueId>)> {
    let ValueOrigin::NodeOutput { node, index } = zir.values.get(cur_after)?.origin else {
        return None;
    };
    match (zir.nodes.get(node)?.kind, index) {
        (NodeKind::Gamma { branches }, 0) => {
            let brs = zir.gamma_branches(branches)?;
            let gins = zir.node_inputs(node)?;
            if brs.len() != 2 || gins.len() != 2 {
                return None;
            }
            let (_, PrimOp::Le, le_ins) = prim_node(zir, gins[0])? else {
                return None;
            };
            if le_ins.len() != 2 || const_int(zir, le_ins[0]) != Some(1) {
                return None;
            }
            let br_z = zir.regions.get(brs[0])?;
            if br_z.params.len() != 1 || br_z.results.as_slice() != [br_z.params[0]] {
                return None;
            }
            let br_r = zir.regions.get(brs[1])?;
            if br_r.params.len() != 1 || br_r.results.len() != 1 {
                return None;
            }
            let ValueOrigin::NodeOutput {
                node: inner_nid,
                index: 1,
            } = zir.values.get(br_r.results[0])?.origin
            else {
                return None;
            };
            Some((inner_nid, gins[1], br_r.params[0], Some(le_ins[1])))
        }
        (NodeKind::Theta { .. }, 1) => {
            let i_ins = zir.node_inputs(node)?;
            if i_ins.len() != 2 {
                return None;
            }
            Some((node, i_ins[1], i_ins[1], None))
        }
        _ => None,
    }
}

pub(super) fn match_inner_j_loop(
    zir: &ZirModule,
    cur_after: ValueId,
) -> Option<(
    NodeId,
    RegionId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
    ValueId,
)> {
    let (inner_nid, cur_pre, expected_in1, guard_hi1) = unwrap_inner_theta_and_pre(zir, cur_after)?;
    let NodeKind::Theta { body: ibody } = zir.nodes.get(inner_nid)?.kind else {
        return None;
    };
    let i_ins = zir.node_inputs(inner_nid)?;
    if i_ins.len() != 2 || const_int(zir, i_ins[0]) != Some(1) || i_ins[1] != expected_in1 {
        return None;
    }
    let ireg = zir.regions.get(ibody)?;
    if ireg.params.len() != 2 || ireg.results.len() != 3 {
        return None;
    }
    let (p_j, p_cur) = (ireg.params[0], ireg.params[1]);
    if !is_var_plus_one(zir, ireg.results[1], p_j) {
        return None;
    }
    let (_, PrimOp::Le, cj_ins) = prim_node(zir, ireg.results[0])? else {
        return None;
    };
    if cj_ins.len() != 2 || cj_ins[0] != ireg.results[1] {
        return None;
    }
    let hi1_v = cj_ins[1];
    if let Some(g_hi) = guard_hi1
        && g_hi != hi1_v
    {
        return None;
    }
    let (_, PrimOp::ArraySet, set_ins) = prim_node(zir, ireg.results[2])? else {
        return None;
    };
    if set_ins.len() != 3 || set_ins[0] != p_cur || set_ins[1] != p_j {
        return None;
    }
    Some((inner_nid, ibody, cur_pre, hi1_v, p_j, p_cur, set_ins[2]))
}

fn try_extract_one(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    alpha: zed_hash::Digest,
    outer_nid: NodeId,
    obody: RegionId,
) -> Option<ExtractedWavefront2DFamily> {
    if !has_no_conflicting_wavefront_plan(zir, outer_nid) {
        return None;
    }
    let o_ins = zir.node_inputs(outer_nid)?;
    let o_outs = zir.node_outputs(outer_nid)?;
    let needs_last_col = match (o_ins.len(), o_outs.len()) {
        (3, 3) => false,
        (4, 4) => true,
        _ => return None,
    };
    if const_int(zir, o_ins[0]) != Some(1)
        || !is_array_of_int(zir, o_ins[1])
        || !is_array_of_int(zir, o_ins[2])
    {
        return None;
    }
    let oreg = zir.regions.get(obody)?;
    if oreg.params.len() != o_ins.len() || oreg.results.len() != o_ins.len() + 1 {
        return None;
    }
    let (p_i, p_prev, p_cur) = (oreg.params[0], oreg.params[1], oreg.params[2]);
    if !is_var_plus_one(zir, oreg.results[1], p_i) || oreg.results[3] != p_prev {
        return None;
    }
    let (_, PrimOp::Le, ci_ins) = prim_node(zir, oreg.results[0])? else {
        return None;
    };
    if ci_ins.len() != 2 || ci_ins[0] != oreg.results[1] {
        return None;
    }
    let hi0_v = ci_ins[1];
    let cur_after = oreg.results[2];

    let (inner_nid, _ibody, cur_pre, hi1_v, p_j, inner_cur, rhs_val) =
        match_inner_j_loop(zir, cur_after)?;
    let (_, PrimOp::ArraySet, c0_ins) = prim_node(zir, cur_pre)? else {
        return None;
    };
    if c0_ins.len() != 3 || c0_ins[0] != p_cur || const_int(zir, c0_ins[1]) != Some(0) {
        return None;
    }
    let col0_val = c0_ins[2];

    if needs_last_col {
        let (_, PrimOp::ArrayPush, push_ins) = prim_node(zir, oreg.results[4])? else {
            return None;
        };
        if push_ins.len() != 2 || push_ins[0] != oreg.params[3] {
            return None;
        }
        let (_, PrimOp::ArrayGet, get_ins) = prim_node(zir, push_ins[1])? else {
            return None;
        };
        if get_ins.len() != 2 || get_ins[0] != cur_after || get_ins[1] != hi1_v {
            return None;
        }
    }

    build_family_programs(
        zir,
        opt,
        alpha,
        (outer_nid, inner_nid, obody),
        (hi0_v, hi1_v, needs_last_col),
        (p_i, p_j, p_prev, inner_cur),
        (col0_val, rhs_val),
    )
}

fn build_family_programs(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    alpha: zed_hash::Digest,
    ids: (NodeId, NodeId, RegionId),
    dims: (ValueId, ValueId, bool),
    vars: (ValueId, ValueId, ValueId, ValueId),
    exprs: (ValueId, ValueId),
) -> Option<ExtractedWavefront2DFamily> {
    let (outer_nid, inner_nid, obody) = ids;
    let (hi0_v, hi1_v, needs_last_col) = dims;
    let (p_i, p_j, p_prev, inner_cur) = vars;
    let (col0_val, rhs_val) = exprs;
    let obody_regs = collect_nested_regions(zir, obody);
    let mut extra_vals = Vec::new();
    let empty_env = FastHashMap::default();
    let mut c0_ctx = BodyLowerCtx {
        zir,
        opt,
        obody_regs: &obody_regs,
        i_val: p_i,
        j_val: None,
        prev_row: None,
        cur_row: None,
        base_params: 1,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extra_vals,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let c0_res = c0_ctx.lower_val(col0_val, &empty_env)?;
    let (c0_unboxed, c0_insts) = (c0_ctx.unboxed_all, c0_ctx.insts);
    let mut cell_ctx = BodyLowerCtx {
        zir,
        opt,
        obody_regs: &obody_regs,
        i_val: p_i,
        j_val: Some(p_j),
        prev_row: Some(p_prev),
        cur_row: Some(inner_cur),
        base_params: 7,
        a_seq: None,
        b_seq: None,
        extra_vals: &mut extra_vals,
        insts: Vec::new(),
        memo: FastHashMap::default(),
        unboxed_all: true,
        has_non_additive_dp_op: false,
        dp_tainted: Vec::new(),
    };
    let cell_res = cell_ctx.lower_val(rhs_val, &empty_env)?;
    let unboxed_proven = c0_unboxed && cell_ctx.unboxed_all;
    if !unboxed_proven && cell_ctx.has_non_additive_dp_op {
        return None;
    }
    let (a_seq, b_seq, cell_insts) = (cell_ctx.a_seq, cell_ctx.b_seq, cell_ctx.insts);
    let col0_body = finish_body_prog(1 + extra_vals.len() as u32, c0_insts, c0_res, alpha)?;
    let cell_body = finish_body_prog(7 + extra_vals.len() as u32, cell_insts, cell_res, alpha)?;
    Some(ExtractedWavefront2DFamily {
        outer_theta: outer_nid,
        inner_theta: inner_nid,
        hi0_v,
        hi1_v,
        needs_last_col,
        a_seq,
        b_seq,
        extra_vals,
        col0_body,
        cell_body,
        unboxed_proven,
    })
}

fn finish_body_prog(
    param_count: u32,
    insts: Vec<BodyInst>,
    result_slot: u32,
    alpha: zed_hash::Digest,
) -> Option<LoopBodyProgram> {
    let prog = LoopBodyProgram {
        kind: LoopBodyKind::Wavefront2D,
        param_count,
        digest: compute_loop_body_digest(
            LoopBodyKind::Wavefront2D,
            param_count,
            &insts,
            result_slot,
            false,
            alpha,
        ),
        insts,
        result_slot,
        has_guard_fail: false,
        module_alpha_digest: alpha,
    };
    prog.validate_structural().ok()?;
    Some(prog)
}

/// Scans `zir` deterministically and extracts all certified declarative 2D `Ring2`
/// hyperplane wavefront families eligible for `W7` `256x256` tiled dispatch.
///
/// Fails closed on `@cryptosafe` functions, non-unit lags, non-`int` element types,
/// unproved multiplicative DP recurrences, or unsupported side-effecting ops.
#[must_use]
pub fn extract_wavefront_2d_families(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
) -> Vec<ExtractedWavefront2DFamily> {
    let reg_funcs = build_region_func_map(zir);
    let alpha = zed_hash::Digest::ZERO;
    let mut out = Vec::new();
    for (nid, node) in zir.nodes.iter_enumerated() {
        let NodeKind::Theta { body } = node.kind else {
            continue;
        };
        if let Some(&fid) = reg_funcs.get(&body)
            && zir.cryptosafe_funcs.contains(&fid)
        {
            continue;
        }
        if let Some(fam) = try_extract_one(zir, opt, alpha, nid, body) {
            out.push(fam);
        }
    }
    out
}
