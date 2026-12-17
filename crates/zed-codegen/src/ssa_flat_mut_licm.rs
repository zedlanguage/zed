//! Preheader-hoisted fixed-length mutable `FlatI64`/`FlatF64` header & RC=1
//! guard optimization for `Theta` loops (`Wave O21`, `#![forbid(unsafe_code)]`).
//!
//! Verifies `HEAP_PTR && ptr != 0 && rc == 1 && obj_tag ∈ {FlatI64, FlatF64}`
//! once in the preheader; inside the loop, `cp == pre_ptr` proves uniqueness,
//! flat tag, and fixed length in one compare, falling back cleanly on COW.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, Value};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::ObjTag;
use zed_zir::{
    ConstVal, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::{FlatElemSsa, emit_flat_get_tag_ok, guard_step};
use crate::ssa_lower::FuncLowerCtx;

/// Upper bound on `Theta` carried params eligible for mutable flat-vector LICM.
const MAX_MUT_FLAT_THETA_PARAMS: usize = 48;

/// Preheader-verified mutable flat-vector header (`pre_ptr == 1` sentinel on failure).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HoistedMutFlat {
    pub(crate) pre_ptr: Value,
    pub(crate) obj_tag: Value,
    pub(crate) len: Value,
    pub(crate) known_tag: Option<ObjTag>,
    pub(crate) invariant_ok: Option<Value>,
}

#[path = "ssa_flat_mut_bce.rs"]
mod ssa_flat_mut_bce;
#[path = "ssa_flat_mut_tail.rs"]
mod ssa_flat_mut_tail;
#[path = "ssa_flat_mut_tail_bce.rs"]
mod ssa_flat_mut_tail_bce;
#[path = "ssa_flat_mut_tail_cond.rs"]
mod ssa_flat_mut_tail_cond;
#[path = "ssa_flat_mut_unswitch.rs"]
mod ssa_flat_mut_unswitch;
pub(crate) use ssa_flat_mut_bce::{HoistedMutFlatTable, ThetaMutLicmState};
pub(crate) use ssa_flat_mut_tail::hoist_tail;
use ssa_flat_mut_tail::{emit_preheader_mut_flat_guard, known_flat_elem_tag};
pub(crate) use ssa_flat_mut_unswitch::{
    FusedElse, lower_top_func_tail_body, try_unswitched_get, try_unswitched_set,
};

pub(super) fn resolve_root(aliases: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..32 {
        let Some(&next) = aliases.get(&v) else { break };
        if next == v {
            break;
        }
        v = next;
    }
    v
}

#[derive(Default)]
struct MutScan {
    aliases: FastHashMap<ValueId, ValueId>,
    set_roots: FastHashSet<ValueId>,
    disqualified: FastHashSet<ValueId>,
    exit_escaped: FastHashSet<ValueId>,
}

pub(super) fn record_dup_disqual(
    ops: &[RcOp],
    aliases: &FastHashMap<ValueId, ValueId>,
    out: &mut FastHashSet<ValueId>,
) {
    for op in ops {
        if let RcOp::Dup(v) = *op {
            out.insert(v);
            out.insert(resolve_root(aliases, v));
        }
    }
}

pub(super) fn is_const_false_val(zir: &ZirModule, v: ValueId) -> bool {
    matches!(
        zir.values.get(v).map(|vd| vd.origin),
        Some(ValueOrigin::NodeOutput { node, .. })
            if matches!(zir.nodes.get(node).map(|n| n.kind), Some(NodeKind::Const(cid))
                if matches!(zir.const_val(cid), Some(ConstVal::Bool(false))))
    )
}

pub(crate) fn region_has_array_set(zir: &ZirModule, rid: RegionId) -> bool {
    let mut stack = vec![rid];
    while let Some(r) = stack.pop() {
        for &nid in zir.regions.get(r).map_or(&[][..], |rg| &rg.nodes) {
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Prim(PrimOp::ArraySet)) => return true,
                Some(NodeKind::Gamma { branches }) => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]))
                }
                Some(NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                }) => {
                    stack.push(body);
                    stack.extend(zir.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                Some(NodeKind::Theta { body }) => stack.push(body),
                _ => {}
            }
        }
    }
    false
}

fn alias_params(
    zir: &ZirModule,
    rid: RegionId,
    skip: usize,
    nins: &[ValueId],
    ps: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&p, &iv) in reg.params.iter().skip(skip).zip(nins) {
            let r = resolve_root(&scan.aliases, iv);
            if ps.contains(&r) {
                scan.aliases.insert(p, r);
            }
        }
    }
}

fn intersect_results(
    zir: &ZirModule,
    regs: &[RegionId],
    nouts: &[ValueId],
    ps: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    if regs.is_empty() {
        return;
    }
    for (oi, &ov) in nouts.iter().enumerate() {
        let mut common: Option<ValueId> = None;
        let ok = regs.iter().all(|&rid| {
            zir.regions
                .get(rid)
                .and_then(|r| r.results.get(oi))
                .is_some_and(|&rv| {
                    let rr = resolve_root(&scan.aliases, rv);
                    ps.contains(&rr) && common.replace(rr).is_none_or(|p| p == rr)
                })
        });
        if ok && let Some(r) = common {
            scan.aliases.insert(ov, r);
        }
    }
}

#[expect(clippy::too_many_arguments, reason = "gamma mut flat-vec scan")]
fn scan_mut_flat_gamma<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    branches: zed_zir::IdSpan,
    nins: &[ValueId],
    nouts: &[ValueId],
    tail_cont: bool,
    is_exit_only: bool,
    param_set: &FastHashSet<ValueId>,
    scan: &mut MutScan,
) {
    let zir = fl.mctx.zir;
    let fwd = nins.get(1..).unwrap_or(&[]);
    if let Some(&sel) = nins.first() {
        scan.disqualified.insert(resolve_root(&scan.aliases, sel));
    }
    let brs = zir.gamma_branches(branches).unwrap_or(&[]);
    for &br in brs {
        let br_exit = is_exit_only
            || (tail_cont
                && zir
                    .regions
                    .get(br)
                    .and_then(|r| r.results.first())
                    .is_some_and(|&cv| is_const_false_val(zir, cv)));
        alias_params(zir, br, 0, fwd, param_set, scan);
        if br_exit && !region_has_array_set(zir, br) {
            continue;
        }
        scan_mut_flat_region(fl, br, param_set, tail_cont && !br_exit, br_exit, scan);
    }
    intersect_results(zir, brs, nouts, param_set, scan);
}

fn scan_mut_flat_region<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    param_set: &FastHashSet<ValueId>,
    is_tail: bool,
    is_exit_only: bool,
    scan: &mut MutScan,
) {
    let zir = fl.mctx.zir;
    let Some(reg) = zir.regions.get(rid) else {
        return;
    };
    if let Some(rc_reg) = fl.mctx.rc.region(rid) {
        record_dup_disqual(&rc_reg.entry_ops, &scan.aliases, &mut scan.disqualified);
        record_dup_disqual(&rc_reg.exit_ops, &scan.aliases, &mut scan.disqualified);
    }
    let ordered: &[zed_zir::NodeId] = fl
        .mctx
        .rc
        .region(rid)
        .map_or(reg.nodes.as_slice(), |rp| rp.node_order.as_slice());
    for &nid in ordered {
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        if let Some(nops) = fl.mctx.rc.node(nid) {
            record_dup_disqual(&nops.pre, &scan.aliases, &mut scan.disqualified);
            record_dup_disqual(&nops.post, &scan.aliases, &mut scan.disqualified);
        }
        let nins = zir.node_inputs(nid).unwrap_or(&[]);
        let nouts = zir.node_outputs(nid).unwrap_or(&[]);
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), nouts.first()) {
                    let r = resolve_root(&scan.aliases, pv);
                    if param_set.contains(&r) {
                        scan.aliases.insert(ov, r);
                    }
                }
            }
            NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen) => {
                if is_exit_only && let Some(&arr) = nins.first() {
                    let r = resolve_root(&scan.aliases, arr);
                    if scan.exit_escaped.contains(&r) {
                        scan.disqualified.insert(r);
                    }
                }
            }
            NodeKind::Prim(PrimOp::ArraySet) => {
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
            NodeKind::Gamma { branches } => {
                let tail_cont =
                    is_tail && !nouts.is_empty() && reg.results.first() == nouts.first();
                scan_mut_flat_gamma(
                    fl,
                    branches,
                    nins,
                    nouts,
                    tail_cont,
                    is_exit_only,
                    param_set,
                    scan,
                );
            }
            NodeKind::ElseHandle {
                body: eb,
                arms,
                default_arm,
            } => {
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
            NodeKind::Prim(PrimOp::TupleMake) => {
                let exit_only = is_exit_only
                    || nouts.iter().all(|ov| {
                        reg.nodes.iter().all(|&onid| {
                            onid == nid || !zir.node_inputs(onid).unwrap_or(&[]).contains(ov)
                        })
                    });
                if !exit_only {
                    for &iv in nins {
                        let r = resolve_root(&scan.aliases, iv);
                        if param_set.contains(&r) {
                            scan.disqualified.insert(r);
                        }
                    }
                }
            }
            _ => {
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
                if let NodeKind::Theta { body: tb } = node.kind {
                    scan_mut_flat_region(fl, tb, param_set, false, is_exit_only, scan);
                }
            }
        }
    }
}

/// Hoists preheader uniqueness + flat-tag + length checks for fixed-length
/// `ArraySet`-only `Theta`-carried arrays.
pub(crate) fn hoist_theta_mut_flat_headers<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    init_vals: &[SsaVal],
) -> ThetaMutLicmState {
    let mut state = ThetaMutLicmState::default();
    if !fl.mctx.opt.enabled
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body)
        || body_params.len() > MAX_MUT_FLAT_THETA_PARAMS
    {
        return state;
    }
    let param_set: FastHashSet<ValueId> = body_params
        .iter()
        .copied()
        .filter(|&pv| {
            fl.mctx.zir.edge_fact(pv).is_some_and(|f| match &f.ty {
                ZirType::Array(_) => true,
                ZirType::Union(arms) => arms.iter().any(|a| matches!(a, ZirType::Array(_))),
                _ => false,
            })
        })
        .collect();
    if param_set.is_empty() {
        return state;
    }
    let mut scan = MutScan::default();
    scan_mut_flat_region(fl, body, &param_set, true, false, &mut scan);
    let mut hoisted_roots: FastHashMap<ValueId, HoistedMutFlat> = FastHashMap::default();
    for (&pv, &init_v) in body_params.iter().zip(init_vals) {
        if !scan.set_roots.contains(&pv) || scan.disqualified.contains(&pv) {
            continue;
        }
        let (ct, cp) = box_to_word(&mut fl.builder, init_v);
        let hdr = emit_preheader_mut_flat_guard(
            &mut fl.builder,
            ct,
            cp,
            known_flat_elem_tag(fl.mctx.zir, pv),
        );
        hoisted_roots.insert(pv, hdr);
        state
            .undo
            .push((pv, fl.mctx.ext.hoisted_mut_flat_vecs.insert(pv, hdr)));
    }
    if hoisted_roots.is_empty() {
        return state;
    }
    for &vid in scan.aliases.keys() {
        if let Some(&hdr) = hoisted_roots.get(&resolve_root(&scan.aliases, vid)) {
            state
                .undo
                .push((vid, fl.mctx.ext.hoisted_mut_flat_vecs.insert(vid, hdr)));
        }
    }
    ssa_flat_mut_bce::narrow_theta_mut_flat_bce(fl, body, body_params, init_vals, &mut state);
    state
}

#[expect(clippy::too_many_arguments, reason = "hoisted mutable flat-vec guard")]
fn guard_mut_flat_common<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ptr: Value,
    mh: HoistedMutFlat,
    idx_ok: Option<Value>,
    tag_ok: Option<Value>,
    idx_reg: Value,
    elide: bool,
    slow_blk: Block,
) {
    if let Some(inv_ok) = mh.invariant_ok
        && idx_ok.is_none()
        && tag_ok.is_none()
        && elide
    {
        guard_step(&mut fl.builder, inv_ok, slow_blk);
        return;
    }
    let same = fl.builder.ins().icmp(IntCC::Equal, ptr, mh.pre_ptr);
    guard_step(&mut fl.builder, same, slow_blk);
    if let Some(ok) = idx_ok {
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    if let Some(tok) = tag_ok {
        guard_step(&mut fl.builder, tok, slow_blk);
    }
    if !elide {
        let in_b = fl
            .builder
            .ins()
            .icmp(IntCC::UnsignedLessThan, idx_reg, mh.len);
        guard_step(&mut fl.builder, in_b, slow_blk);
    }
}

#[expect(clippy::too_many_arguments, reason = "hoisted mutable flat-vec guard")]
pub(crate) fn guard_mut_flat_get<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    mh: HoistedMutFlat,
    idx_ok: Option<Value>,
    idx_reg: Value,
    out_repr: ValRepr,
    elide: bool,
    slow_blk: Block,
) {
    let tag_certified = matches!(
        (mh.known_tag, out_repr),
        (Some(ObjTag::FlatI64), ValRepr::UnboxedI64) | (Some(ObjTag::FlatF64), ValRepr::UnboxedF64)
    );
    let tag_ok =
        (!tag_certified).then(|| emit_flat_get_tag_ok(&mut fl.builder, mh.obj_tag, out_repr));
    guard_mut_flat_common(fl, cp, mh, idx_ok, tag_ok, idx_reg, elide, slow_blk);
}

#[expect(clippy::too_many_arguments, reason = "hoisted mutable flat-vec guard")]
pub(crate) fn guard_mut_flat_set<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ap: Value,
    mh: HoistedMutFlat,
    idx_ok: Option<Value>,
    idx_reg: Value,
    elem: FlatElemSsa,
    elide: bool,
    slow_blk: Block,
) {
    let want = if matches!(elem, FlatElemSsa::I64(_)) {
        ObjTag::FlatI64
    } else {
        ObjTag::FlatF64
    };
    let tag_ok = (mh.known_tag != Some(want)).then(|| {
        fl.builder
            .ins()
            .icmp_imm_s(IntCC::Equal, mh.obj_tag, want as i64)
    });
    guard_mut_flat_common(fl, ap, mh, idx_ok, tag_ok, idx_reg, elide, slow_blk);
}

#[cfg(test)]
#[path = "wave_o34_cov_tests.rs"]
mod wave_o34_cov_tests;
#[cfg(test)]
#[path = "wave_o34_cov_tests_b.rs"]
mod wave_o34_cov_tests_b;
