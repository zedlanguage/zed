//! Nested `Theta` mutable flat-vector LICM, inner-preheader header reuse, and
//! loop-invariant `base + iv + c` affine index analysis (`#![forbid(unsafe_code)]`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Value, types};
use cranelift_module::Module;
use zed_hash::FastHashSet;
use zed_rt::ObjTag;
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ValueOrigin, ZirModule};

use super::ssa_flat_mut_bce::{MAX_AFFINE_OFFSET, const_int_of, outer_of_region_param};
use super::{
    HoistedMutFlat, MutScan, alias_params, intersect_results, resolve_root, scan_mut_flat_region,
};
use crate::ssa_lower::FuncLowerCtx;

/// Scans a nested `Theta { body: tb }` inside an enclosing mutable flat-vector
/// `Theta` without disqualifying outer mutable arrays that stay uniquely mutated
/// in-place and are threaded cleanly back out of `tb`.
pub(super) fn scan_mut_flat_nested_theta<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    tb: RegionId,
    nins: &[ValueId],
    nouts: &[ValueId],
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    let zir = fl.mctx.zir;
    let Some(treg) = zir.regions.get(tb) else {
        disqualify_inputs(nins, is_exit_only, param_set, scan);
        return;
    };
    let mut slot_roots: Vec<Option<ValueId>> = vec![None; nins.len()];
    let mut seen_roots = FastHashSet::default();
    for (k, &iv) in nins.iter().enumerate() {
        let r = resolve_root(&scan.aliases, iv);
        if !param_set.contains(&r) {
            continue;
        }
        if !seen_roots.insert(r) {
            scan.disqualified.insert(r);
            continue;
        }
        slot_roots[k] = Some(r);
        if let Some(&tp) = treg.params.get(k) {
            scan.aliases.insert(tp, r);
        }
    }
    scan_mut_flat_region(fl, tb, param_set, false, is_exit_only, scan);
    let tnext = treg.results.get(1..).unwrap_or(&[]);
    for (k, &slot_r) in slot_roots.iter().enumerate() {
        let res_r = tnext.get(k).map(|&rv| resolve_root(&scan.aliases, rv));
        if let Some(r) = slot_r {
            if res_r == Some(r)
                && !scan.disqualified.contains(&r)
                && let Some(&ov) = nouts.get(k)
            {
                scan.aliases.insert(ov, r);
            } else {
                scan.disqualified.insert(r);
            }
        } else if let Some(rr) = res_r
            && param_set.contains(&rr)
        {
            scan.disqualified.insert(rr);
        }
    }
}

pub(super) fn disqualify_inputs(
    nins: &[ValueId],
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    for &iv in nins {
        let r = resolve_root(&scan.aliases, iv);
        if param_set.contains(&r) {
            if is_exit_only {
                scan.exit_escaped.insert(r);
            } else {
                scan.disqualified.insert(r);
            }
        }
    }
}

/// Returns the `Theta` node's input `ValueId`s for `body`, if present in `zir`.
pub(super) fn find_theta_inputs(zir: &ZirModule, body: RegionId) -> Option<&[ValueId]> {
    zir.nodes.iter_enumerated().find_map(|(nid, node)| {
        matches!(node.kind, NodeKind::Theta { body: tb } if tb == body)
            .then(|| zir.node_inputs(nid).unwrap_or(&[]))
    })
}

/// Reuses an enclosing `Theta`'s verified [`HoistedMutFlat`] in an inner `Theta`
/// preheader with zero memory loads and zero branches (`cp == outer.pre_ptr && outer.pre_ptr != 1`).
pub(super) fn try_reuse_outer_mut_flat<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    init_vid: Option<ValueId>,
    cp: Value,
    want_tag: Option<ObjTag>,
) -> Option<HoistedMutFlat> {
    let outer = fl.mctx.ext.hoisted_mut_flat_vecs.get(init_vid?)?;
    if want_tag.is_some() && outer.known_tag != want_tag {
        return None;
    }
    let not_bad = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::NotEqual, outer.pre_ptr, 1);
    let eq_ptr = fl.builder.ins().icmp(IntCC::Equal, cp, outer.pre_ptr);
    let ok = fl.builder.ins().band(not_bad, eq_ptr);
    let bad = fl.builder.ins().iconst(types::I64, 1);
    let pre_ptr = fl.builder.ins().select(ok, outer.pre_ptr, bad);
    Some(HoistedMutFlat {
        pre_ptr,
        obj_tag: outer.obj_tag,
        len: outer.len,
        known_tag: want_tag.or(outer.known_tag),
        invariant_ok: None,
    })
}

/// Resolves `vid` to `base + iv + c` where `base` is an optional loop-invariant
/// `i64` (certified by `is_inv`) and `|c| <= MAX_AFFINE_OFFSET`.
pub(super) fn affine_base_offset(
    zir: &ZirModule,
    vid: ValueId,
    iv: ValueId,
    mut is_inv: impl FnMut(ValueId) -> bool,
) -> Option<(Option<ValueId>, i64)> {
    let (mut cur, mut acc, mut base) = (vid, 0i64, None::<ValueId>);
    for _ in 0..8 {
        if cur == iv {
            return Some((base, acc));
        }
        match zir.values.get(cur)?.origin {
            ValueOrigin::RegionParam { region, index } => {
                cur = outer_of_region_param(zir, region, index as usize)?;
            }
            ValueOrigin::NodeOutput { node, .. } => {
                let ins = zir.node_inputs(node).unwrap_or(&[]);
                let node_def = zir.nodes.get(node)?;
                let (next, delta) = match (node_def.kind, ins) {
                    (NodeKind::LoadParam { index }, _) => {
                        let reg = zir.regions.get(node_def.region)?;
                        (*reg.params.get(index as usize)?, 0)
                    }
                    (NodeKind::Prim(PrimOp::Add), &[x, y]) => {
                        if let Some(c) = const_int_of(zir, y) {
                            (x, c)
                        } else if let Some(c) = const_int_of(zir, x) {
                            (y, c)
                        } else if base.is_none() && is_inv(x) {
                            base = Some(x);
                            (y, 0)
                        } else if base.is_none() && is_inv(y) {
                            base = Some(y);
                            (x, 0)
                        } else {
                            return None;
                        }
                    }
                    (NodeKind::Prim(PrimOp::Sub), &[x, y]) => {
                        (x, const_int_of(zir, y)?.checked_neg()?)
                    }
                    _ => return None,
                };
                cur = next;
                acc = acc.checked_add(delta)?;
            }
        }
        if acc.abs() > MAX_AFFINE_OFFSET {
            return None;
        }
    }
    None
}

#[expect(clippy::too_many_arguments, reason = "else-handle mut flat-vec scan")]
pub(super) fn scan_mut_flat_else_handle<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    eb: RegionId,
    arms: zed_zir::IdSpan,
    default_arm: Option<RegionId>,
    nins: &[ValueId],
    nouts: &[ValueId],
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    let zir = fl.mctx.zir;
    let mut regs = vec![eb];
    alias_params(zir, eb, 0, nins, param_set, scan);
    scan_mut_flat_region(fl, eb, param_set, false, is_exit_only, scan);
    for arm in zir.else_arms(arms).unwrap_or(&[]) {
        alias_params(zir, arm.handler, 1, nins, param_set, scan);
        regs.push(arm.handler);
        scan_mut_flat_region(fl, arm.handler, param_set, false, is_exit_only, scan);
    }
    if let Some(dr) = default_arm {
        alias_params(zir, dr, 1, nins, param_set, scan);
        regs.push(dr);
        scan_mut_flat_region(fl, dr, param_set, false, is_exit_only, scan);
    }
    intersect_results(zir, &regs, nouts, param_set, scan);
}

#[expect(clippy::too_many_arguments, reason = "tuple-make mut flat-vec scan")]
pub(super) fn scan_mut_flat_tuple_make(
    zir: &ZirModule,
    reg_nodes: &[zed_zir::NodeId],
    nid: zed_zir::NodeId,
    nins: &[ValueId],
    nouts: &[ValueId],
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    let exit_only = is_exit_only
        || nouts.iter().all(|ov| {
            reg_nodes
                .iter()
                .all(|&onid| onid == nid || !zir.node_inputs(onid).unwrap_or(&[]).contains(ov))
        });
    if !exit_only {
        disqualify_inputs(nins, false, param_set, scan);
    }
}

pub(super) fn scan_load_param(
    reg: &zed_zir::Region,
    index: u32,
    nouts: &[ValueId],
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), nouts.first()) {
        let r = resolve_root(&scan.aliases, pv);
        if param_set.contains(&r) {
            scan.aliases.insert(ov, r);
        }
    }
}

pub(super) fn scan_array_set(
    nins: &[ValueId],
    nouts: &[ValueId],
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    if let Some(&arr) = nins.first() {
        let r = resolve_root(&scan.aliases, arr);
        if param_set.contains(&r) {
            if is_exit_only && scan.exit_escaped.contains(&r) {
                scan.disqualified.insert(r);
            }
            scan.set_roots.insert(r);
            if let Some(&ov) = nouts.first() {
                scan.aliases.insert(ov, r);
            }
        }
    }
    for &extra in nins.get(1..).unwrap_or(&[]) {
        scan.disqualified.insert(resolve_root(&scan.aliases, extra));
    }
}
