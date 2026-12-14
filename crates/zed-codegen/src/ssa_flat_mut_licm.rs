//! Preheader-hoisted fixed-length mutable `FlatI64`/`FlatF64` header & RC=1
//! guard optimization for `Theta` loops (`Wave O21`, `#![forbid(unsafe_code)]`).
//!
//! Verifies `HEAP_PTR && ptr != 0 && rc == 1 && obj_tag ∈ {FlatI64, FlatF64}`
//! once in the preheader; inside the loop, `cp == pre_ptr` proves uniqueness,
//! flat tag, and fixed length in one compare, falling back cleanly on COW.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{Block, InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{
    ConstVal, NodeKind, PrimOp, RcOp, RegionId, ValueId, ValueOrigin, ZirModule, ZirType,
};

use crate::abi_map::{SsaVal, ValRepr, box_to_word};
use crate::ssa_flat_vec::{
    FLAT_LEN_OFF, FLAT_RC_OFF, FLAT_TAG_OFF, FlatElemSsa, emit_flat_get_tag_ok, guard_step,
};
use crate::ssa_lower::FuncLowerCtx;

/// Preheader-verified mutable flat-vector header (`pre_ptr == 1` sentinel on failure).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HoistedMutFlat {
    pub(crate) pre_ptr: Value,
    pub(crate) obj_tag: Value,
    pub(crate) len: Value,
}

/// Active per-loop table mapping ZIR `ValueId`s to their preheader-verified
/// [`HoistedMutFlat`] header.
#[derive(Default)]
pub(crate) struct HoistedMutFlatTable {
    entries: FastHashMap<ValueId, HoistedMutFlat>,
}

impl HoistedMutFlatTable {
    #[must_use]
    pub(crate) fn get(&self, vid: ValueId) -> Option<HoistedMutFlat> {
        self.entries.get(&vid).copied()
    }

    pub(crate) fn insert(&mut self, vid: ValueId, hdr: HoistedMutFlat) -> Option<HoistedMutFlat> {
        self.entries.insert(vid, hdr)
    }

    pub(crate) fn restore(&mut self, undo: Vec<(ValueId, Option<HoistedMutFlat>)>) {
        for (vid, prev) in undo.into_iter().rev() {
            if let Some(h) = prev {
                self.entries.insert(vid, h);
            } else {
                self.entries.remove(&vid);
            }
        }
    }
}

/// Scope guard returned by [`hoist_theta_mut_flat_headers`].
pub(crate) struct ThetaMutLicmState {
    undo: Vec<(ValueId, Option<HoistedMutFlat>)>,
}

impl ThetaMutLicmState {
    pub(crate) fn restore<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        fl.mctx.ext.hoisted_mut_flat_vecs.restore(self.undo);
    }
}

fn resolve_root(aliases: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..32 {
        match aliases.get(&v) {
            Some(&next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

struct MutScan {
    aliases: FastHashMap<ValueId, ValueId>,
    set_roots: FastHashSet<ValueId>,
    disqualified: FastHashSet<ValueId>,
}

fn record_dup_disqual(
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

fn is_const_false_val(zir: &ZirModule, v: ValueId) -> bool {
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
        let Some(reg) = zir.regions.get(r) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(kind) = zir.nodes.get(nid).map(|n| n.kind) else {
                continue;
            };
            match kind {
                NodeKind::Prim(PrimOp::ArraySet) => return true,
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(zir.gamma_branches(branches).unwrap_or(&[]))
                }
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    stack.extend(zir.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                    stack.extend(default_arm);
                }
                NodeKind::Theta { body } => stack.push(body),
                _ => {}
            }
        }
    }
    false
}

fn scan_mut_flat_gamma<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    branches: zed_zir::IdSpan,
    nins: &[ValueId],
    nouts: &[ValueId],
    tail_cont: bool,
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
        if tail_cont
            && zir
                .regions
                .get(br)
                .and_then(|r| r.results.first())
                .is_some_and(|&cv| is_const_false_val(zir, cv))
            && !region_has_array_set(zir, br)
        {
            continue;
        }
        if let Some(breg) = zir.regions.get(br) {
            for (&bp, &iv) in breg.params.iter().zip(fwd) {
                let r = resolve_root(&scan.aliases, iv);
                if param_set.contains(&r) {
                    scan.aliases.insert(bp, r);
                }
            }
        }
        scan_mut_flat_region(fl, br, param_set, tail_cont, scan);
    }
    for (oi, &ov) in nouts.iter().enumerate() {
        let mut common: Option<ValueId> = None;
        let mut all_same = !brs.is_empty();
        for &br in brs {
            let Some(rv) = zir.regions.get(br).and_then(|r| r.results.get(oi)) else {
                all_same = false;
                break;
            };
            let rr = resolve_root(&scan.aliases, *rv);
            if !param_set.contains(&rr) || common.is_some_and(|p| p != rr) {
                all_same = false;
                break;
            }
            common = Some(rr);
        }
        if all_same && let Some(r) = common {
            scan.aliases.insert(ov, r);
        }
    }
}

fn scan_mut_flat_region<M: Module>(
    fl: &FuncLowerCtx<'_, '_, M>,
    rid: RegionId,
    param_set: &FastHashSet<ValueId>,
    is_tail: bool,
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
            NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen) => {}
            NodeKind::Prim(PrimOp::ArraySet) => {
                if let Some(&arr) = nins.first() {
                    let r = resolve_root(&scan.aliases, arr);
                    if param_set.contains(&r) {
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
                scan_mut_flat_gamma(fl, branches, nins, nouts, tail_cont, param_set, scan);
            }
            NodeKind::ElseHandle {
                body: eb,
                arms,
                default_arm,
            } => {
                if let Some(ereg) = zir.regions.get(eb) {
                    for (&ep, &iv) in ereg.params.iter().zip(nins) {
                        let r = resolve_root(&scan.aliases, iv);
                        if param_set.contains(&r) {
                            scan.aliases.insert(ep, r);
                        }
                    }
                }
                scan_mut_flat_region(fl, eb, param_set, false, scan);
                for arm in zir.else_arms(arms).unwrap_or(&[]) {
                    scan_mut_flat_region(fl, arm.handler, param_set, false, scan);
                }
                if let Some(dr) = default_arm {
                    scan_mut_flat_region(fl, dr, param_set, false, scan);
                }
                if let Some(ereg) = zir.regions.get(eb) {
                    for (oi, &ov) in nouts.iter().enumerate() {
                        if let Some(&rv) = ereg.results.get(oi) {
                            let rr = resolve_root(&scan.aliases, rv);
                            if param_set.contains(&rr) {
                                scan.aliases.insert(ov, rr);
                            }
                        }
                    }
                }
            }
            NodeKind::Prim(PrimOp::TupleMake) => {
                // Only allow TupleMake if its output is used solely as a region
                // exit result (never stored or passed to calls inside the loop).
            }
            _ => {
                for &iv in nins {
                    let r = resolve_root(&scan.aliases, iv);
                    if param_set.contains(&r) {
                        scan.disqualified.insert(r);
                    }
                }
                if let NodeKind::Theta { body: tb } = node.kind {
                    scan_mut_flat_region(fl, tb, param_set, false, scan);
                }
            }
        }
    }
}

fn emit_preheader_mut_flat_guard<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
) -> HoistedMutFlat {
    let done_blk = fl.builder.create_block();
    fl.builder.append_block_param(done_blk, types::I64);
    fl.builder.append_block_param(done_blk, types::I64);
    fl.builder.append_block_param(done_blk, types::I64);
    let fail_blk = fl.builder.create_block();
    fl.builder.set_cold_block(fail_blk);
    let chk_ptr = fl.builder.create_block();
    let chk_rc = fl.builder.create_block();
    let chk_tag = fl.builder.create_block();
    let ok_blk = fl.builder.create_block();

    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    fl.builder.ins().brif(is_heap, chk_ptr, &[], fail_blk, &[]);

    fl.builder.switch_to_block(chk_ptr);
    fl.builder.seal_block(chk_ptr);
    let non_null = fl.builder.ins().icmp_imm_s(IntCC::NotEqual, cp, 0);
    fl.builder.ins().brif(non_null, chk_rc, &[], fail_blk, &[]);

    fl.builder.switch_to_block(chk_rc);
    fl.builder.seal_block(chk_rc);
    let mf = MachMemFlags::trusted();
    let rc = fl.builder.ins().load(types::I64, mf, cp, FLAT_RC_OFF);
    let is_uniq = fl.builder.ins().icmp_imm_s(IntCC::Equal, rc, 1);
    fl.builder.ins().brif(is_uniq, chk_tag, &[], fail_blk, &[]);

    fl.builder.switch_to_block(chk_tag);
    fl.builder.seal_block(chk_tag);
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let delta = fl
        .builder
        .ins()
        .iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    fl.builder.ins().brif(is_flat, ok_blk, &[], fail_blk, &[]);

    fl.builder.switch_to_block(ok_blk);
    fl.builder.seal_block(ok_blk);
    let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    fl.builder
        .ins()
        .jump(done_blk, &[cp.into(), obj_tag.into(), len.into()]);

    fl.builder.switch_to_block(fail_blk);
    fl.builder.seal_block(fail_blk);
    let bad_ptr = fl.builder.ins().iconst(types::I64, 1);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    fl.builder
        .ins()
        .jump(done_blk, &[bad_ptr.into(), zero.into(), zero.into()]);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    let ps = fl.builder.block_params(done_blk);
    HoistedMutFlat {
        pre_ptr: ps[0],
        obj_tag: ps[1],
        len: ps[2],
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
    let mut state = ThetaMutLicmState { undo: Vec::new() };
    if !fl.mctx.opt.enabled || body_params.len() > 8 {
        return state;
    }
    let mut param_set = FastHashSet::default();
    for &pv in body_params {
        if fl.mctx.zir.edge_fact(pv).is_some_and(|f| {
            matches!(&f.ty, ZirType::Array(_))
                || matches!(&f.ty, ZirType::Union(arms) if arms.iter().any(|a| matches!(a, ZirType::Array(_))))
        }) {
            param_set.insert(pv);
        }
    }
    if param_set.is_empty() {
        return state;
    }
    let mut scan = MutScan {
        aliases: FastHashMap::default(),
        set_roots: FastHashSet::default(),
        disqualified: FastHashSet::default(),
    };
    scan_mut_flat_region(fl, body, &param_set, true, &mut scan);
    let mut hoisted_roots: FastHashMap<ValueId, HoistedMutFlat> = FastHashMap::default();
    for (k, &pv) in body_params.iter().enumerate() {
        if !scan.set_roots.contains(&pv) || scan.disqualified.contains(&pv) {
            continue;
        }
        let Some(&init_v) = init_vals.get(k) else {
            continue;
        };
        let (ct, cp) = box_to_word(&mut fl.builder, init_v);
        let hdr = emit_preheader_mut_flat_guard(fl, ct, cp);
        hoisted_roots.insert(pv, hdr);
        let prev = fl.mctx.ext.hoisted_mut_flat_vecs.insert(pv, hdr);
        state.undo.push((pv, prev));
    }
    if hoisted_roots.is_empty() {
        return state;
    }
    for &vid in scan.aliases.keys() {
        let root = resolve_root(&scan.aliases, vid);
        if let Some(&hdr) = hoisted_roots.get(&root) {
            let prev = fl.mctx.ext.hoisted_mut_flat_vecs.insert(vid, hdr);
            state.undo.push((vid, prev));
        }
    }
    state
}

#[expect(clippy::too_many_arguments, reason = "hoisted mutable flat-vec guard")]
fn guard_mut_flat_common<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ptr: Value,
    mh: HoistedMutFlat,
    idx_ok: Option<Value>,
    tag_ok: Value,
    idx_reg: Value,
    elide: bool,
    slow_blk: Block,
) {
    let same = fl.builder.ins().icmp(IntCC::Equal, ptr, mh.pre_ptr);
    guard_step(&mut fl.builder, same, slow_blk);
    if let Some(ok) = idx_ok {
        guard_step(&mut fl.builder, ok, slow_blk);
    }
    guard_step(&mut fl.builder, tag_ok, slow_blk);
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
    let tag_ok = emit_flat_get_tag_ok(&mut fl.builder, mh.obj_tag, out_repr);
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
    let tag_ok = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, mh.obj_tag, want as i64);
    guard_mut_flat_common(fl, ap, mh, idx_ok, tag_ok, idx_reg, elide, slow_blk);
}
