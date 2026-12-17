//! Preheader-hoisted fixed-length mutable `FlatI64`/`FlatF64` header & RC=1
//! guard optimization for self-tail-recursive loops (`Wave O23`, `#![forbid(unsafe_code)]`).
//!
//! Mirrors [`super::hoist_theta_mut_flat_headers`] for functions lowered via
//! `enter_tail_loop_header` (self-tail recursion converted into a header loop):
//! verifies `HEAP_PTR && ptr != 0 && rc == 1 && obj_tag == want` once before
//! jumping to `header_blk`, so every in-loop `ArrayGet`/`ArraySet` on a
//! loop-carried mutable flat vector (`heap` in binary heap sift-up/sift-down,
//! `dist` in CSR relaxation) checks `cp == pre_ptr` in one compare instead of
//! reloading `rc`, `obj_tag`, and `len` on every iteration.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeId, NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use super::{
    HoistedMutFlat, HoistedMutFlatTable, MAX_MUT_FLAT_THETA_PARAMS, record_dup_disqual,
    resolve_root,
};
use crate::abi_map::box_to_word;
use crate::proof_opts::ModuleOptPlan;
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, guard_step};
use crate::ssa_lower::{FuncValMap, LowerModuleCtx};
use crate::tail_call::FuncTailPlan;

pub(super) fn known_flat_elem_tag(zir: &ZirModule, pv: ValueId) -> Option<ObjTag> {
    let check = |ty: &ZirType| match ty {
        ZirType::Array(inner) => match inner.as_ref() {
            ZirType::Int => Some(ObjTag::FlatI64),
            ZirType::F64 => Some(ObjTag::FlatF64),
            _ => None,
        },
        _ => None,
    };
    let ty = &zir.edge_fact(pv)?.ty;
    check(ty).or_else(|| match ty {
        ZirType::Union(arms) => arms.iter().find_map(check),
        _ => None,
    })
}

pub(super) fn emit_preheader_mut_flat_guard(
    b: &mut cranelift_frontend::FunctionBuilder<'_>,
    ct: Value,
    cp: Value,
    known_tag: Option<ObjTag>,
) -> HoistedMutFlat {
    let done_blk = b.create_block();
    for _ in 0..3 {
        b.append_block_param(done_blk, types::I64);
    }
    let fail_blk = b.create_block();
    b.set_cold_block(fail_blk);
    let mf = MachMemFlags::trusted();

    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, fail_blk);
    let non_null = b.ins().icmp_imm_s(IntCC::NotEqual, cp, 0);
    guard_step(b, non_null, fail_blk);
    let rc = b.ins().load(types::I64, mf, cp, FLAT_RC_OFF);
    let is_uniq = b.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    guard_step(b, is_uniq, fail_blk);
    let obj_tag = b.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let is_flat = if let Some(kt) = known_tag {
        b.ins().icmp_imm_s(IntCC::Equal, obj_tag, kt as i64)
    } else {
        let delta = b.ins().iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
        b.ins().icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1)
    };
    guard_step(b, is_flat, fail_blk);
    let len = b.ins().uload32(mf, cp, FLAT_LEN_OFF);
    b.ins()
        .jump(done_blk, &[cp.into(), obj_tag.into(), len.into()]);

    b.switch_to_block(fail_blk);
    b.seal_block(fail_blk);
    let bad_ptr = b.ins().iconst(types::I64, 1);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins()
        .jump(done_blk, &[bad_ptr.into(), zero.into(), zero.into()]);

    b.switch_to_block(done_blk);
    b.seal_block(done_blk);
    let ps = b.block_params(done_blk);
    HoistedMutFlat {
        pre_ptr: ps[0],
        obj_tag: ps[1],
        len: ps[2],
        known_tag,
        invariant_ok: None,
    }
}

#[derive(Default)]
struct TailMutScan {
    aliases: FastHashMap<ValueId, ValueId>,
    set_roots: FastHashSet<ValueId>,
    disqualified: FastHashSet<ValueId>,
    exit_escaped: FastHashSet<ValueId>,
}

fn region_has_self_tail(zir: &ZirModule, rid: RegionId, self_tails: &FastHashSet<NodeId>) -> bool {
    let mut stack = vec![rid];
    while let Some(r) = stack.pop() {
        for &nid in zir.regions.get(r).map_or(&[][..], |rg| &rg.nodes) {
            if self_tails.contains(&nid) {
                return true;
            }
            match zir.nodes.get(nid).map(|n| n.kind) {
                Some(NodeKind::Gamma { branches }) => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]));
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

fn alias_tail_params(
    zir: &ZirModule,
    rid: RegionId,
    skip: usize,
    nins: &[ValueId],
    ps: &FastHashSet<ValueId>,
    scan: &mut TailMutScan,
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

fn intersect_tail_results(
    zir: &ZirModule,
    regs: &[RegionId],
    nouts: &[ValueId],
    ps: &FastHashSet<ValueId>,
    scan: &mut TailMutScan,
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

fn check_self_tail_slots(
    nins: &[ValueId],
    param_vids: &[ValueId],
    param_set: &FastHashSet<ValueId>,
    scan: &mut TailMutScan,
) {
    let mut seen_roots = FastHashSet::default();
    for (slot, &arg) in nins.iter().enumerate() {
        let r = resolve_root(&scan.aliases, arg);
        if param_set.contains(&r) {
            let same_slot = param_vids.get(slot).is_some_and(|&pv| pv == r);
            if !same_slot || !seen_roots.insert(r) {
                scan.disqualified.insert(r);
            }
        }
    }
}

fn scan_tail_array_prim(
    kind: NodeKind,
    nins: &[ValueId],
    nouts: &[ValueId],
    param_set: &FastHashSet<ValueId>,
    is_exit_only: bool,
    scan: &mut TailMutScan,
) {
    match kind {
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
                    if !is_exit_only {
                        scan.set_roots.insert(r);
                    }
                    if let Some(&ov) = nouts.first() {
                        scan.aliases.insert(ov, r);
                    }
                }
            }
            for &extra in nins.get(1..).unwrap_or(&[]) {
                scan.disqualified.insert(resolve_root(&scan.aliases, extra));
            }
        }
        _ => {}
    }
}

#[expect(clippy::too_many_arguments, reason = "self-tail mutable flat-vec scan")]
fn scan_tail_region(
    zir: &ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    rid: RegionId,
    param_vids: &[ValueId],
    param_set: &FastHashSet<ValueId>,
    self_tails: &FastHashSet<NodeId>,
    is_exit_only: bool,
    scan: &mut TailMutScan,
) {
    let Some(reg) = zir.regions.get(rid) else {
        return;
    };
    if let Some(rc_reg) = rc.region(rid) {
        record_dup_disqual(&rc_reg.entry_ops, &scan.aliases, &mut scan.disqualified);
        record_dup_disqual(&rc_reg.exit_ops, &scan.aliases, &mut scan.disqualified);
    }
    let ordered: &[NodeId] = rc
        .region(rid)
        .map_or(reg.nodes.as_slice(), |rp| rp.node_order.as_slice());
    for &nid in ordered {
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        if let Some(nops) = rc.node(nid) {
            record_dup_disqual(&nops.pre, &scan.aliases, &mut scan.disqualified);
            record_dup_disqual(&nops.post, &scan.aliases, &mut scan.disqualified);
        }
        let nins = zir.node_inputs(nid).unwrap_or(&[]);
        let nouts = zir.node_outputs(nid).unwrap_or(&[]);
        if self_tails.contains(&nid) {
            check_self_tail_slots(nins, param_vids, param_set, scan);
            continue;
        }
        match node.kind {
            NodeKind::LoadParam { index } => {
                if let (Some(&pv), Some(&ov)) = (reg.params.get(index as usize), nouts.first()) {
                    let r = resolve_root(&scan.aliases, pv);
                    if param_set.contains(&r) {
                        scan.aliases.insert(ov, r);
                    }
                }
            }
            NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen | PrimOp::ArraySet) => {
                scan_tail_array_prim(node.kind, nins, nouts, param_set, is_exit_only, scan);
            }
            other => scan_tail_ctrl_or_other(
                zir,
                rc,
                other,
                nins,
                nouts,
                param_vids,
                param_set,
                self_tails,
                is_exit_only,
                scan,
            ),
        }
    }
}

#[expect(
    clippy::too_many_arguments,
    reason = "self-tail mutable flat-vec ctrl scan"
)]
fn scan_tail_ctrl_or_other(
    zir: &ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    kind: NodeKind,
    nins: &[ValueId],
    nouts: &[ValueId],
    param_vids: &[ValueId],
    param_set: &FastHashSet<ValueId>,
    self_tails: &FastHashSet<NodeId>,
    is_exit_only: bool,
    scan: &mut TailMutScan,
) {
    match kind {
        NodeKind::Gamma { branches } => {
            let fwd = nins.get(1..).unwrap_or(&[]);
            if let Some(&sel) = nins.first() {
                scan.disqualified.insert(resolve_root(&scan.aliases, sel));
            }
            let brs = zir.gamma_branches(branches).unwrap_or(&[]);
            for &br in brs {
                let br_exit = is_exit_only || !region_has_self_tail(zir, br, self_tails);
                alias_tail_params(zir, br, 0, fwd, param_set, scan);
                scan_tail_region(
                    zir, rc, br, param_vids, param_set, self_tails, br_exit, scan,
                );
            }
            intersect_tail_results(zir, brs, nouts, param_set, scan);
        }
        NodeKind::ElseHandle {
            body: eb,
            arms,
            default_arm,
        } => {
            let mut regs = vec![eb];
            let hs = zir
                .else_arms(arms)
                .unwrap_or(&[])
                .iter()
                .map(|a| (a.handler, 1));
            for (r, sk) in std::iter::once((eb, 0))
                .chain(hs)
                .chain(default_arm.map(|d| (d, 1)))
            {
                if sk == 1 {
                    regs.push(r);
                }
                alias_tail_params(zir, r, sk, nins, param_set, scan);
                scan_tail_region(
                    zir,
                    rc,
                    r,
                    param_vids,
                    param_set,
                    self_tails,
                    is_exit_only,
                    scan,
                );
            }
            intersect_tail_results(zir, &regs, nouts, param_set, scan);
        }
        _ => {
            for &iv in nins {
                let r = resolve_root(&scan.aliases, iv);
                if param_set.contains(&r) {
                    let dst = if is_exit_only {
                        &mut scan.exit_escaped
                    } else {
                        &mut scan.disqualified
                    };
                    dst.insert(r);
                }
            }
            if let NodeKind::Theta { body: tb } = kind {
                scan_tail_region(
                    zir,
                    rc,
                    tb,
                    param_vids,
                    param_set,
                    self_tails,
                    is_exit_only,
                    scan,
                );
            }
        }
    }
}

/// Entrypoint called from `build_top_func_ir` before `enter_tail_loop_header`.
pub(crate) fn hoist_tail<M: Module>(
    builder: &mut FunctionBuilder<'_>,
    mctx: &mut LowerModuleCtx<'_, M>,
    body: RegionId,
    val_map: &FuncValMap,
    tail_plan: &FuncTailPlan,
) {
    mctx.ext.hoisted_mut_flat_vecs.clear();
    let pvs = mctx.zir.regions.get(body).map_or(&[][..], |r| &r.params);
    hoist_self_tail_mut_flat_headers(
        builder,
        mctx.zir,
        mctx.rc,
        mctx.opt,
        body,
        pvs,
        val_map,
        tail_plan,
        &mut mctx.ext.hoisted_mut_flat_vecs,
    );
}

/// Hoists preheader uniqueness + flat-tag + length guards for fixed-length
/// `ArraySet`-mutated flat-vector parameters of a self-tail-recursive function.
#[expect(clippy::too_many_arguments, reason = "self-tail mutable flat-vec LICM")]
pub(crate) fn hoist_self_tail_mut_flat_headers(
    builder: &mut FunctionBuilder<'_>,
    zir: &ZirModule,
    rc: &zed_zir::ModuleRcPlan,
    opt: &ModuleOptPlan,
    body: RegionId,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    tail_plan: &FuncTailPlan,
    table: &mut HoistedMutFlatTable,
) {
    if !opt.enabled || !tail_plan.has_self_tail() || param_vids.len() > MAX_MUT_FLAT_THETA_PARAMS {
        return;
    }
    let param_set: FastHashSet<ValueId> = param_vids
        .iter()
        .copied()
        .filter(|&pv| {
            zir.edge_fact(pv).is_some_and(|f| match &f.ty {
                ZirType::Array(_) => true,
                ZirType::Union(arms) => arms.iter().any(|a| matches!(a, ZirType::Array(_))),
                _ => false,
            })
        })
        .collect();
    if param_set.is_empty() {
        return;
    }
    let self_tails: FastHashSet<NodeId> = tail_plan.self_tail_apply_ids().into_iter().collect();
    let mut scan = TailMutScan::default();
    scan_tail_region(
        zir,
        rc,
        body,
        param_vids,
        &param_set,
        &self_tails,
        false,
        &mut scan,
    );
    let mut hoisted_roots: FastHashMap<ValueId, HoistedMutFlat> = FastHashMap::default();
    for &pv in param_vids {
        if !scan.set_roots.contains(&pv) || scan.disqualified.contains(&pv) {
            continue;
        }
        let Some(&init_v) = val_map.get(pv) else {
            continue;
        };
        let (ct, cp) = box_to_word(builder, init_v);
        let hdr = emit_preheader_mut_flat_guard(builder, ct, cp, known_flat_elem_tag(zir, pv));
        hoisted_roots.insert(pv, hdr);
        table.insert(pv, hdr);
    }
    if hoisted_roots.is_empty() {
        return;
    }
    super::ssa_flat_mut_tail_bce::narrow_self_tail_mut_flat_bce(
        builder,
        zir,
        opt,
        body,
        param_vids,
        val_map,
        &self_tails,
        &scan.aliases,
        &mut hoisted_roots,
        table,
    );
    for &vid in scan.aliases.keys() {
        if let Some(&hdr) = hoisted_roots.get(&resolve_root(&scan.aliases, vid)) {
            table.insert(vid, hdr);
        }
    }
}

#[cfg(test)]
#[path = "ssa_flat_mut_tail_tests.rs"]
mod tests;
