//! Interior-tile boundary unswitching (`tile_middle_unswitch_boundaries`, Audit #41)
//! and generalized `u8`/`i64`/captured-scalar Cranelift SSA tile callback builder
//! for `W7` `256x256` 2D tiled wavefront kernels (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use zed_rt::{UnswitchedRegions2D, tile_middle_unswitch_boundaries_2d};

use crate::loop_gen_body::{
    BodyBinOp, BodyInst, BodyUnOp, LoopBodyProgram, compute_loop_body_digest,
};

/// Classification of a 2D wavefront tile `(r0..r1, c0..c1)` for boundary unswitching.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum WavefrontTileRegion {
    /// Tile touches row `0`/`1` (`r0 == 0`) or col `0`/`1` (`c0 == 0`): keep boundary checks.
    Border,
    /// Strictly interior tile (`r0 > 0 && c0 > 0`, so every cell satisfies `r >= 2 && c >= 2`).
    Interior,
}

/// Classifies a 2D wavefront tile origin `(r0, c0)` as [`WavefrontTileRegion::Interior`]
/// iff `r0 > 0 && c0 > 0`, enabling boundary-check elimination inside the tile loop.
#[inline]
#[must_use]
pub const fn classify_tile_region(r0: usize, c0: usize) -> WavefrontTileRegion {
    if r0 > 0 && c0 > 0 {
        WavefrontTileRegion::Interior
    } else {
        WavefrontTileRegion::Border
    }
}

/// Computes 2D row/column boundary-unswitched interior regions via
/// `zed_rt::tile_middle_unswitch_boundaries_2d` for production 2D stencil and DP lowering.
#[inline]
#[must_use]
pub fn plan_wavefront_tile_regions_2d(
    rows: usize,
    cols: usize,
    top_halo: usize,
    bottom_halo: usize,
    left_halo: usize,
    right_halo: usize,
) -> UnswitchedRegions2D {
    tile_middle_unswitch_boundaries_2d(rows, cols, top_halo, bottom_halo, left_halo, right_halo)
}

/// Classifies a 2D tile `[r0, r1) x [c0, c1)` against `tile_middle_unswitch_boundaries_2d`
/// regions, returning [`WavefrontTileRegion::Interior`] iff the entire tile lies strictly
/// inside both row and column unswitched middle intervals.
#[inline]
#[must_use]
pub fn classify_tile_region_in_grid(
    r0: usize,
    r1: usize,
    c0: usize,
    c1: usize,
    regions: &UnswitchedRegions2D,
) -> WavefrontTileRegion {
    if r0 < r1
        && c0 < c1
        && r0 >= regions.rows.middle.start
        && r1 <= regions.rows.middle.end
        && c0 >= regions.cols.middle.start
        && c1 <= regions.cols.middle.end
    {
        WavefrontTileRegion::Interior
    } else {
        WavefrontTileRegion::Border
    }
}

/// Element representation of a read-only 1D input sequence (`a` or `b`) in `WavefrontFamilyEnv`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum SeqElemKind {
    /// Sequence not referenced by the cell recurrence (pointer is not dereferenced).
    None,
    /// Contiguous `u8` byte array (`Bytes` / `Utf8String`), loaded via `uload8`.
    U8,
    /// Contiguous `i64` integer array (`[int]` / `FlatI64`), loaded via 8-byte `load`.
    I64,
}

/// Input layout descriptor for a compiled 2D tiled wavefront tile callback.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct WavefrontTileInputSpec {
    /// Element kind of row sequence `a` (`env.a_ptr`).
    pub a_kind: SeqElemKind,
    /// Element kind of column sequence `b` (`env.b_ptr`).
    pub b_kind: SeqElemKind,
    /// Number of loop-invariant captured `i64` scalars in `env.extras_ptr[0..extra_count]`.
    pub extra_count: usize,
}

impl Default for WavefrontTileInputSpec {
    fn default() -> Self {
        Self {
            a_kind: SeqElemKind::U8,
            b_kind: SeqElemKind::U8,
            extra_count: 0,
        }
    }
}

/// Result of interior-tile boundary unswitching (`tile_middle_unswitch_boundaries`)
/// on a `Wavefront2D` [`LoopBodyProgram`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Wavefront2DUnswitchPlan {
    /// Specialized interior-tile body (`r >= 2 && c >= 2`) when any boundary check was eliminated.
    pub interior_body: Option<LoopBodyProgram>,
    /// Number of boundary `Select` nodes eliminated on interior tiles.
    pub eliminated_selects: usize,
    /// Number of `r`/`c` boundary comparisons folded to constants on interior tiles.
    pub eliminated_boundary_cmps: usize,
}

#[derive(Clone, Copy)]
enum AbsVal {
    Unknown,
    GeTwo,
    ConstInt(i64),
    ConstBool(bool),
}

fn eval_ge2_cmp(op: BodyBinOp, k: i64) -> Option<bool> {
    match op {
        BodyBinOp::Eq if k <= 1 => Some(false),
        BodyBinOp::Ne if k <= 1 => Some(true),
        BodyBinOp::Lt if k <= 2 => Some(false),
        BodyBinOp::Le if k <= 1 => Some(false),
        BodyBinOp::Gt if k <= 1 => Some(true),
        BodyBinOp::Ge if k <= 2 => Some(true),
        _ => None,
    }
}

fn flip_cmp(op: BodyBinOp) -> Option<BodyBinOp> {
    match op {
        BodyBinOp::Eq => Some(BodyBinOp::Eq),
        BodyBinOp::Ne => Some(BodyBinOp::Ne),
        BodyBinOp::Lt => Some(BodyBinOp::Gt),
        BodyBinOp::Le => Some(BodyBinOp::Ge),
        BodyBinOp::Gt => Some(BodyBinOp::Lt),
        BodyBinOp::Ge => Some(BodyBinOp::Le),
        _ => None,
    }
}

fn fold_interior_bin(op: BodyBinOp, a: AbsVal, b: AbsVal) -> Option<(bool, bool)> {
    match (a, b) {
        (AbsVal::GeTwo, AbsVal::ConstInt(k)) => eval_ge2_cmp(op, k).map(|v| (v, true)),
        (AbsVal::ConstInt(k), AbsVal::GeTwo) => flip_cmp(op)
            .and_then(|fop| eval_ge2_cmp(fop, k))
            .map(|v| (v, true)),
        (AbsVal::ConstBool(x), AbsVal::ConstBool(y)) => match op {
            BodyBinOp::And => Some((x && y, false)),
            BodyBinOp::Or => Some((x || y, false)),
            BodyBinOp::Xor => Some((x ^ y, false)),
            _ => None,
        },
        (AbsVal::ConstBool(false), _) | (_, AbsVal::ConstBool(false)) if op == BodyBinOp::And => {
            Some((false, false))
        }
        (AbsVal::ConstBool(true), _) | (_, AbsVal::ConstBool(true)) if op == BodyBinOp::Or => {
            Some((true, false))
        }
        _ => None,
    }
}

fn mark_live_insts(
    insts: &[BodyInst],
    alias: &[u32],
    elided_guards: &[bool],
    raw_result: u32,
) -> Vec<bool> {
    let n = insts.len();
    let mut live = vec![false; n];
    let mut stack = vec![alias[raw_result as usize] as usize];
    for (idx, inst) in insts.iter().enumerate() {
        if matches!(inst, BodyInst::GuardFail { .. }) && !elided_guards[idx] {
            stack.push(idx);
        }
    }
    while let Some(i) = stack.pop() {
        if i >= n || live[i] {
            continue;
        }
        live[i] = true;
        match insts[i] {
            BodyInst::Un(_, a) => stack.push(a as usize),
            BodyInst::Bin(_, a, b) => {
                stack.push(a as usize);
                stack.push(b as usize);
            }
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                stack.push(cond as usize);
                stack.push(then_val as usize);
                stack.push(else_val as usize);
            }
            BodyInst::GuardFail { cond, .. } => stack.push(cond as usize),
            BodyInst::Param(_) | BodyInst::ConstInt(_) | BodyInst::ConstBool(_) => {}
        }
    }
    live
}

fn compact_live_body(
    orig: &LoopBodyProgram,
    insts: &[BodyInst],
    alias: &[u32],
    elided_guards: &[bool],
    raw_result: u32,
) -> LoopBodyProgram {
    let n = insts.len();
    let live = mark_live_insts(insts, alias, elided_guards, raw_result);
    let mut remap = vec![0u32; n];
    let mut out = Vec::with_capacity(n);
    for (i, &inst) in insts.iter().enumerate() {
        if !live[i] {
            continue;
        }
        remap[i] = out.len() as u32;
        let rewritten = match inst {
            BodyInst::Un(op, a) => BodyInst::Un(op, remap[a as usize]),
            BodyInst::Bin(op, a, b) => BodyInst::Bin(op, remap[a as usize], remap[b as usize]),
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => BodyInst::Select {
                cond: remap[cond as usize],
                then_val: remap[then_val as usize],
                else_val: remap[else_val as usize],
            },
            BodyInst::GuardFail {
                cond,
                fail_on_true,
                atom_id,
            } => BodyInst::GuardFail {
                cond: remap[cond as usize],
                fail_on_true,
                atom_id,
            },
            other => other,
        };
        out.push(rewritten);
    }
    let result_slot = remap[alias[raw_result as usize] as usize];
    let has_guard_fail = out.iter().any(|i| matches!(i, BodyInst::GuardFail { .. }));
    let digest = compute_loop_body_digest(
        orig.kind,
        orig.param_count,
        &out,
        result_slot,
        has_guard_fail,
        orig.module_alpha_digest,
    );
    LoopBodyProgram {
        kind: orig.kind,
        param_count: orig.param_count,
        insts: out,
        result_slot,
        has_guard_fail,
        module_alpha_digest: orig.module_alpha_digest,
        digest,
    }
}

fn rewrite_inst_aliases(raw: BodyInst, alias: &[u32]) -> BodyInst {
    match raw {
        BodyInst::Un(op, a) => BodyInst::Un(op, alias[a as usize]),
        BodyInst::Bin(op, a, b) => BodyInst::Bin(op, alias[a as usize], alias[b as usize]),
        BodyInst::Select {
            cond,
            then_val,
            else_val,
        } => BodyInst::Select {
            cond: alias[cond as usize],
            then_val: alias[then_val as usize],
            else_val: alias[else_val as usize],
        },
        BodyInst::GuardFail {
            cond,
            fail_on_true,
            atom_id,
        } => BodyInst::GuardFail {
            cond: alias[cond as usize],
            fail_on_true,
            atom_id,
        },
        other => other,
    }
}

/// Applies interior-tile boundary unswitching (`tile_middle_unswitch_boundaries`) to a
/// `Wavefront2D` [`LoopBodyProgram`], eliminating `r`/`c` boundary comparisons (`<= 1`,
/// `== 0`, `== 1`, `< 2`) and dead boundary `Select` branches when `r0 > 0 && c0 > 0`.
#[must_use]
pub fn unswitch_wavefront_2d_interior_body(body: &LoopBodyProgram) -> Wavefront2DUnswitchPlan {
    let n = body.insts.len();
    let mut abs = vec![AbsVal::Unknown; n];
    let mut insts = Vec::with_capacity(n);
    let mut alias: Vec<u32> = (0..n as u32).collect();
    let mut elided_guards = vec![false; n];
    let (mut elim_sel, mut elim_cmp, mut elim_guard) = (0usize, 0usize, 0usize);

    for (idx, &raw) in body.insts.iter().enumerate() {
        let mut cur = rewrite_inst_aliases(raw, &alias);
        match cur {
            BodyInst::Param(5) | BodyInst::Param(6) => abs[idx] = AbsVal::GeTwo,
            BodyInst::ConstInt(k) => abs[idx] = AbsVal::ConstInt(k),
            BodyInst::ConstBool(b) => abs[idx] = AbsVal::ConstBool(b),
            BodyInst::Un(BodyUnOp::Not, a) => {
                if let AbsVal::ConstBool(bv) = abs[a as usize] {
                    cur = BodyInst::ConstBool(!bv);
                    abs[idx] = AbsVal::ConstBool(!bv);
                }
            }
            BodyInst::Bin(op, a, b) => {
                if let Some((bv, is_b_cmp)) =
                    fold_interior_bin(op, abs[a as usize], abs[b as usize])
                {
                    cur = BodyInst::ConstBool(bv);
                    abs[idx] = AbsVal::ConstBool(bv);
                    if is_b_cmp {
                        elim_cmp += 1;
                    }
                }
            }
            BodyInst::Select {
                cond,
                then_val,
                else_val,
            } => {
                if let AbsVal::ConstBool(bv) = abs[cond as usize] {
                    let chosen = if bv { then_val } else { else_val };
                    alias[idx] = chosen;
                    abs[idx] = abs[chosen as usize];
                    elim_sel += 1;
                }
            }
            BodyInst::GuardFail {
                cond, fail_on_true, ..
            } => {
                if let AbsVal::ConstBool(bv) = abs[cond as usize]
                    && bv != fail_on_true
                {
                    elided_guards[idx] = true;
                    elim_guard += 1;
                }
            }
            _ => {}
        }
        insts.push(cur);
    }

    let interior_body = (elim_sel > 0 || elim_cmp > 0 || elim_guard > 0)
        .then(|| compact_live_body(body, &insts, &alias, &elided_guards, body.result_slot));
    Wavefront2DUnswitchPlan {
        interior_body,
        eliminated_selects: elim_sel,
        eliminated_boundary_cmps: elim_cmp,
    }
}
