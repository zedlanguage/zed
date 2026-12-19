//! Fail-closed ZIR extractor for declarative 2D `Ring2` `(1, 1)` hyperplane
//! wavefront families (`Wave O3-B` / `P0-5`, `#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_hash::FastHashMap;
use zed_zir::{
    ConstVal, FuncId, NodeId, NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use super::extract_body::BodyLowerCtx;
#[cfg(test)]
use super::extract_body::norm::unwrap_inner_theta_aliased;
use super::extract_body::norm::{
    collect_passthrough_aliases, match_inner_j_loop_aliased, match_zero_based_gamma_split,
    resolve_alias, wrap_row0_origin_override,
};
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
    /// Outer `NodeKind::Theta` (`i in 1..=m` or `0..=m`) replaced by the fast path.
    pub outer_theta: NodeId,
    /// Nested inner `NodeKind::Theta` (`j in 1..=n` or `0..=n`).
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
    /// Optional top-row boundary `D[0][j]` program (`params = [j, extras...]`) for zero-origin DPs.
    pub row0_body: Option<LoopBodyProgram>,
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

#[cfg(test)]
pub(super) fn unwrap_inner_theta_and_pre(
    zir: &ZirModule,
    cur_after: ValueId,
) -> Option<(NodeId, ValueId, ValueId, Option<ValueId>)> {
    unwrap_inner_theta_aliased(zir, cur_after, &mut FastHashMap::default())
}

#[cfg(test)]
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
    match_inner_j_loop_aliased(zir, cur_after, 1, &mut FastHashMap::default())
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
    let (o_ins, o_outs) = (zir.node_inputs(outer_nid)?, zir.node_outputs(outer_nid)?);
    if o_ins.len() != o_outs.len() || o_ins.len() < 3 {
        return None;
    }
    let start_idx = const_int(zir, o_ins[0])?;
    if (start_idx != 0 && start_idx != 1)
        || !is_array_of_int(zir, o_ins[1])
        || !is_array_of_int(zir, o_ins[2])
    {
        return None;
    }
    let oreg = zir.regions.get(obody)?;
    if oreg.params.len() != o_ins.len() || oreg.results.len() != o_ins.len() + 1 {
        return None;
    }
    let needs_last_col = o_ins.len() >= 4
        && matches!(
            prim_node(zir, oreg.results[4]),
            Some((_, PrimOp::ArrayPush, _))
        );
    let mut aliases = FastHashMap::default();
    if !collect_passthrough_aliases(
        o_ins,
        &oreg.params,
        &oreg.results,
        if needs_last_col { 4 } else { 3 },
        &mut aliases,
    ) {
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
    let hi0_v = resolve_alias(&aliases, ci_ins[1]);
    let cur_after = oreg.results[2];
    let (inner_nid, _ibody, cur_pre, hi1_v, p_j, inner_cur, rhs_val) =
        match_inner_j_loop_aliased(zir, cur_after, start_idx, &mut aliases)?;
    let (row0_val, col0_val, cell_val, j_outer) = if start_idx == 1 {
        let (_, PrimOp::ArraySet, c0_ins) = prim_node(zir, cur_pre)? else {
            return None;
        };
        if c0_ins.len() != 3
            || c0_ins[0] != p_cur
            || const_int(zir, resolve_alias(&aliases, c0_ins[1])) != Some(0)
        {
            return None;
        }
        (None, c0_ins[2], rhs_val, false)
    } else {
        if needs_last_col || cur_pre != p_cur {
            return None;
        }
        let (r0, c0, cell, jo) =
            match_zero_based_gamma_split(zir, &mut aliases, rhs_val, p_i, p_j)?;
        (Some(r0), c0, cell, jo)
    };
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
        if get_ins.len() != 2
            || get_ins[0] != cur_after
            || resolve_alias(&aliases, get_ins[1]) != hi1_v
        {
            return None;
        }
    }
    build_family_programs(
        zir,
        opt,
        alpha,
        &aliases,
        (outer_nid, inner_nid, obody),
        (hi0_v, hi1_v, needs_last_col),
        (p_i, p_j, p_prev, inner_cur),
        (row0_val, col0_val, cell_val, j_outer),
    )
}

#[expect(
    clippy::too_many_arguments,
    reason = "packs extracted ZIR outer/inner loop descriptors into verified LoopBodyPrograms"
)]
fn build_family_programs(
    zir: &ZirModule,
    opt: &ModuleOptPlan,
    alpha: zed_hash::Digest,
    aliases: &FastHashMap<ValueId, ValueId>,
    ids: (NodeId, NodeId, RegionId),
    dims: (ValueId, ValueId, bool),
    vars: (ValueId, ValueId, ValueId, ValueId),
    exprs: (Option<ValueId>, ValueId, ValueId, bool),
) -> Option<ExtractedWavefront2DFamily> {
    let ((outer_nid, inner_nid, obody), (hi0_v, hi1_v, needs_last_col)) = (ids, dims);
    let ((p_i, p_j, p_prev, inner_cur), (row0_val, col0_val, rhs_val, j_outer)) = (vars, exprs);
    let obody_regs = collect_nested_regions(zir, obody);
    let mut extra_vals = Vec::new();
    let empty_env = FastHashMap::default();
    let mut c0_ctx = BodyLowerCtx {
        zir,
        opt,
        obody_regs: &obody_regs,
        aliases,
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
        aliases,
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
    let (a_seq, b_seq, cell_insts, cell_unboxed, has_non_add) = (
        cell_ctx.a_seq,
        cell_ctx.b_seq,
        cell_ctx.insts,
        cell_ctx.unboxed_all,
        cell_ctx.has_non_additive_dp_op,
    );
    let (r0_unboxed, row0_body) = if let Some(rv) = row0_val {
        let mut r0_ctx = BodyLowerCtx {
            zir,
            opt,
            obody_regs: &obody_regs,
            aliases,
            i_val: p_j,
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
        let r0_res = r0_ctx.lower_val(rv, &empty_env)?;
        let (r0_u, r0_insts) = (r0_ctx.unboxed_all, r0_ctx.insts);
        let prog = finish_body_prog(1 + extra_vals.len() as u32, r0_insts, r0_res, alpha)?;
        (r0_u, Some(prog))
    } else {
        (true, None)
    };
    let unboxed_proven = c0_unboxed && cell_unboxed && r0_unboxed;
    if !unboxed_proven && has_non_add {
        return None;
    }
    let col0_body = finish_body_prog(1 + extra_vals.len() as u32, c0_insts, c0_res, alpha)?;
    let row0_body = match (row0_body, j_outer) {
        (Some(rb), true) => Some(wrap_row0_origin_override(rb, &col0_body)),
        (other, _) => other,
    };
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
        row0_body,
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
