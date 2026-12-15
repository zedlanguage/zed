//! Loop-invariant `FlatI64`/`FlatF64` header hoisting (`LICM`) out of `Theta`
//! loops (`Wave O2-B`).
//!
//! When an immutable borrowed `FlatI64`/`FlatF64` array is read inside a `Theta`
//! body (either via an invariant `body_params[k]` with `next_carried[k] == body_params[k]`
//! or via a directly captured outer `ValueId`), its `(obj_tag, len)` header is
//! loaded once in the `Theta` preheader so inner-loop `ArrayGet` / `ArrayLen`
//! avoid per-iteration tag and length memory loads.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, MachMemFlags, Value, types};
use cranelift_module::Module;
use zed_hash::{FastHashMap, FastHashSet};
use zed_rt::{ObjTag, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use crate::abi_map::{SsaVal, box_to_word};
use crate::ssa_flat_vec::{FLAT_LEN_OFF, FLAT_TAG_OFF};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_str_fast::ssa_str_licm::{ThetaStrLicmState, hoist_theta_strs};

/// Preheader-hoisted `FlatI64`/`FlatF64` header registers for one array pointer.
///
/// `obj_tag` is `ObjTag::FlatI64` (`20`), `ObjTag::FlatF64` (`21`), or `0` when
/// the value was not a heap-allocated flat vector (so downstream tag checks
/// safely fall back to the slow path without re-checking `ct == HEAP_PTR`).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HoistedFlatHeader {
    pub(crate) obj_tag: Value,
    pub(crate) len: Value,
}

/// Active per-loop table mapping Cranelift array payload `Value`s (`cp`) to
/// their preheader-hoisted [`HoistedFlatHeader`].
#[derive(Default)]
pub(crate) struct HoistedFlatTable {
    entries: FastHashMap<Value, HoistedFlatHeader>,
}

impl HoistedFlatTable {
    #[must_use]
    pub(crate) fn get(&self, cp: Value) -> Option<HoistedFlatHeader> {
        self.entries.get(&cp).copied()
    }

    pub(crate) fn insert(
        &mut self,
        cp: Value,
        hdr: HoistedFlatHeader,
    ) -> Option<HoistedFlatHeader> {
        self.entries.insert(cp, hdr)
    }

    pub(crate) fn restore(&mut self, undo: Vec<(Value, Option<HoistedFlatHeader>)>) {
        for (cp, prev) in undo.into_iter().rev() {
            match prev {
                Some(h) => {
                    self.entries.insert(cp, h);
                }
                None => {
                    self.entries.remove(&cp);
                }
            }
        }
    }
}

/// Scope guard data returned by [`hoist_theta_flat_headers`] for one `Theta`.
pub(crate) struct ThetaLicmState {
    undo: Vec<(Value, Option<HoistedFlatHeader>)>,
    param_bindings: Vec<(usize, HoistedFlatHeader)>,
    strs: ThetaStrLicmState,
}

impl ThetaLicmState {
    /// Registers hoisted headers for loop-invariant `header_blk` `carried` params.
    pub(crate) fn bind_carried<M: Module>(
        &mut self,
        fl: &mut FuncLowerCtx<'_, '_, M>,
        carried: &[SsaVal],
    ) {
        let bindings = std::mem::take(&mut self.param_bindings);
        for (k, hdr) in bindings {
            if let Some(&SsaVal::Word(_, cp)) = carried.get(k) {
                let prev = fl.mctx.ext.hoisted_flat_vecs.insert(cp, hdr);
                self.undo.push((cp, prev));
            }
        }
        self.strs.bind_carried(fl, carried);
    }

    /// Restores the hoisted table when leaving the `Theta` body.
    pub(crate) fn restore<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        fl.mctx.ext.hoisted_flat_vecs.restore(self.undo);
        self.strs.restore(fl);
    }
}

struct HoistCandidate {
    preheader_vid: ValueId,
    carried_indices: Vec<usize>,
    needs_len: bool,
}

pub(crate) fn resolve_alias(aliases: &FastHashMap<ValueId, ValueId>, mut v: ValueId) -> ValueId {
    for _ in 0..16 {
        match aliases.get(&v) {
            Some(&next) if next != v => v = next,
            _ => break,
        }
    }
    v
}

pub(crate) struct BodyArrayScan {
    pub(crate) local_defs: FastHashSet<ValueId>,
    pub(crate) aliases: FastHashMap<ValueId, ValueId>,
    read_arrs: Vec<ValueId>,
    len_arrs: FastHashSet<ValueId>,
    mut_arrs: FastHashSet<ValueId>,
    pub(crate) read_strs: Vec<ValueId>,
}

pub(crate) fn scan_theta_body_array_uses(zir: &ZirModule, body: RegionId) -> BodyArrayScan {
    let mut scan = BodyArrayScan {
        local_defs: FastHashSet::default(),
        aliases: FastHashMap::default(),
        read_arrs: Vec::new(),
        len_arrs: FastHashSet::default(),
        mut_arrs: FastHashSet::default(),
        read_strs: Vec::new(),
    };
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        scan.local_defs.extend(reg.params.iter().copied());
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let nins = zir.node_inputs(nid).unwrap_or(&[]);
            let nouts = zir.node_outputs(nid).unwrap_or(&[]);
            scan.local_defs.extend(nouts.iter().copied());
            match node.kind {
                NodeKind::LoadParam { index } => {
                    if let (Some(&pvid), Some(&out)) =
                        (reg.params.get(index as usize), nouts.first())
                    {
                        scan.aliases.insert(out, resolve_alias(&scan.aliases, pvid));
                    }
                }
                NodeKind::Prim(PrimOp::ArrayGet | PrimOp::ArrayLen) => {
                    if let Some(&arr) = nins.first() {
                        scan.read_arrs.push(arr);
                        if matches!(node.kind, NodeKind::Prim(PrimOp::ArrayLen)) {
                            scan.len_arrs.insert(arr);
                            scan.len_arrs.insert(resolve_alias(&scan.aliases, arr));
                        }
                    }
                }
                NodeKind::Prim(PrimOp::StrByteAt) => scan.read_strs.extend(nins.first().copied()),
                NodeKind::Prim(PrimOp::ArraySet | PrimOp::ArrayPush | PrimOp::ArrayPop) => {
                    if let Some(&arr) = nins.first() {
                        scan.mut_arrs.insert(arr);
                        scan.mut_arrs.insert(resolve_alias(&scan.aliases, arr));
                    }
                }
                NodeKind::Gamma { branches } => {
                    let fwd = nins.get(1..).unwrap_or(&[]);
                    for &br in zir.gamma_branches(branches).unwrap_or(&[]) {
                        alias_params(zir, br, fwd, &mut scan.aliases);
                        stack.push(br);
                    }
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    alias_params(zir, eb, nins, &mut scan.aliases);
                    stack.push(eb);
                    for arm in zir.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(dr) = default_arm {
                        stack.push(dr);
                    }
                }
                NodeKind::Theta { body: tb } => {
                    if let Some(treg) = zir.regions.get(tb) {
                        let tnext = treg.results.get(1..).unwrap_or(&[]);
                        for ((&tp, &iv), &tn) in treg.params.iter().zip(nins).zip(tnext) {
                            if tn == tp {
                                scan.aliases.insert(tp, resolve_alias(&scan.aliases, iv));
                            }
                        }
                    }
                    stack.push(tb);
                }
                _ => {}
            }
        }
    }
    scan
}

fn alias_params(
    zir: &ZirModule,
    rid: RegionId,
    fwd: &[ValueId],
    aliases: &mut FastHashMap<ValueId, ValueId>,
) {
    if let Some(reg) = zir.regions.get(rid) {
        for (&p, &iv) in reg.params.iter().zip(fwd) {
            aliases.insert(p, resolve_alias(aliases, iv));
        }
    }
}

pub(crate) fn is_gamma_invariant_carried(zir: &ZirModule, pvid: ValueId, start: ValueId) -> bool {
    let mut stack = vec![start];
    let mut visited: FastHashSet<ValueId> = FastHashSet::default();
    while let Some(v) = stack.pop() {
        if v == pvid {
            continue;
        }
        if !visited.insert(v) {
            continue;
        }
        let Some(def) = zir.values.get(v) else {
            return false;
        };
        let zed_zir::ValueOrigin::NodeOutput {
            node,
            index: output_index,
        } = def.origin
        else {
            return false;
        };
        let Some(n) = zir.nodes.get(node) else {
            return false;
        };
        let NodeKind::Gamma { branches } = n.kind else {
            return false;
        };
        let Some(brs) = zir.gamma_branches(branches) else {
            return false;
        };
        if brs.is_empty() {
            return false;
        }
        let slot = output_index as usize;
        for &br in brs {
            let Some(breg) = zir.regions.get(br) else {
                return false;
            };
            let Some(&br_res) = breg.results.get(slot) else {
                return false;
            };
            stack.push(br_res);
        }
    }
    true
}

fn collect_theta_hoist_candidates(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
) -> Vec<HoistCandidate> {
    let Some(body_reg) = zir.regions.get(body) else {
        return Vec::new();
    };
    let next_carried = body_reg.results.get(1..).unwrap_or(&[]);
    let mut inv_params: FastHashMap<ValueId, (ValueId, usize)> = FastHashMap::default();
    for (k, ((&pvid, &init_v), &next_v)) in
        body_params.iter().zip(inputs).zip(next_carried).enumerate()
    {
        if is_gamma_invariant_carried(zir, pvid, next_v) {
            inv_params.insert(pvid, (init_v, k));
        }
    }
    let BodyArrayScan {
        local_defs,
        aliases,
        read_arrs,
        len_arrs,
        mut_arrs,
        ..
    } = scan_theta_body_array_uses(zir, body);

    let mut by_pre: FastHashMap<ValueId, usize> = FastHashMap::default();
    let mut out: Vec<HoistCandidate> = Vec::new();
    for raw in read_arrs {
        let root = resolve_alias(&aliases, raw);
        if mut_arrs.contains(&raw) || mut_arrs.contains(&root) {
            continue;
        }
        let (pre_vid, carried_idx) = if let Some(&(init_v, k)) = inv_params.get(&root) {
            if mut_arrs.contains(&init_v) {
                continue;
            }
            (init_v, Some(k))
        } else if !local_defs.contains(&root) {
            (root, None)
        } else {
            continue;
        };
        if !zir
            .edge_fact(pre_vid)
            .is_some_and(|f| matches!(&f.ty, ZirType::Array(_)) || matches!(&f.ty, ZirType::Union(arms) if arms.iter().any(|a| matches!(a, ZirType::Array(_)))))
        {
            continue;
        }
        let needs_len =
            len_arrs.contains(&raw) || len_arrs.contains(&root) || len_arrs.contains(&pre_vid);
        if let Some(&slot) = by_pre.get(&pre_vid) {
            out[slot].needs_len |= needs_len;
            if let Some(k) = carried_idx
                && !out[slot].carried_indices.contains(&k)
            {
                out[slot].carried_indices.push(k);
            }
        } else {
            by_pre.insert(pre_vid, out.len());
            out.push(HoistCandidate {
                preheader_vid: pre_vid,
                carried_indices: carried_idx.into_iter().collect(),
                needs_len,
            });
        }
    }
    out
}

fn emit_preheader_flat_header<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    ct: Value,
    cp: Value,
) -> HoistedFlatHeader {
    let done_blk = fl.builder.create_block();
    fl.builder.append_block_param(done_blk, types::I64);
    fl.builder.append_block_param(done_blk, types::I64);
    let not_flat_blk = fl.builder.create_block();
    fl.builder.set_cold_block(not_flat_blk);
    let load_len_blk = fl.builder.create_block();

    let check_tag_blk = fl.builder.create_block();
    let is_heap = fl
        .builder
        .ins()
        .icmp_imm_s(IntCC::Equal, ct, tag::HEAP_PTR as i64);
    fl.builder
        .ins()
        .brif(is_heap, check_tag_blk, &[], not_flat_blk, &[]);
    fl.builder.switch_to_block(check_tag_blk);
    fl.builder.seal_block(check_tag_blk);
    let mf = MachMemFlags::trusted();
    let obj_tag = fl.builder.ins().uload8(types::I64, mf, cp, FLAT_TAG_OFF);
    let delta = fl
        .builder
        .ins()
        .iadd_imm_s(obj_tag, -(ObjTag::FlatI64 as i64));
    let is_flat = fl
        .builder
        .ins()
        .icmp_imm_u(IntCC::UnsignedLessThanOrEqual, delta, 1);
    fl.builder
        .ins()
        .brif(is_flat, load_len_blk, &[], not_flat_blk, &[]);

    fl.builder.switch_to_block(load_len_blk);
    fl.builder.seal_block(load_len_blk);
    let len = fl.builder.ins().uload32(mf, cp, FLAT_LEN_OFF);
    fl.builder
        .ins()
        .jump(done_blk, &[obj_tag.into(), len.into()]);

    fl.builder.switch_to_block(not_flat_blk);
    fl.builder.seal_block(not_flat_blk);
    let zero = fl.builder.ins().iconst(types::I64, 0);
    fl.builder.ins().jump(done_blk, &[zero.into(), zero.into()]);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
    let params = fl.builder.block_params(done_blk);
    HoistedFlatHeader {
        obj_tag: params[0],
        len: params[1],
    }
}

/// Emits preheader `FlatI64`/`FlatF64` header loads for all loop-invariant arrays
/// read inside `Theta` `body` and registers them in `fl.mctx.ext.hoisted_flat_vecs`.
/// Also hoists loop-invariant `Utf8String` byte views into `hoisted_strs` (`Wave O25`).
pub(crate) fn hoist_theta_flat_headers<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
    init_vals: &[SsaVal],
) -> ThetaLicmState {
    let mut state = ThetaLicmState {
        undo: Vec::new(),
        param_bindings: Vec::new(),
        strs: ThetaStrLicmState::default(),
    };
    if !fl.mctx.opt.enabled {
        return state;
    }
    let cands = collect_theta_hoist_candidates(fl.mctx.zir, body, body_params, inputs);
    for cand in cands {
        if !cand.needs_len
            && cand.carried_indices.is_empty()
            && fl
                .mctx
                .ext
                .active_frame_slots
                .flat_licm
                .has_any(cand.preheader_vid)
        {
            continue;
        }
        let pre_val = cand
            .carried_indices
            .first()
            .and_then(|&k| init_vals.get(k).copied())
            .unwrap_or_else(|| fl.val(cand.preheader_vid));
        let (ct, cp) = box_to_word(&mut fl.builder, pre_val);
        let hdr = if let Some(existing) = fl.mctx.ext.hoisted_flat_vecs.get(cp) {
            existing
        } else {
            let h = emit_preheader_flat_header(fl, ct, cp);
            let prev = fl.mctx.ext.hoisted_flat_vecs.insert(cp, h);
            state.undo.push((cp, prev));
            h
        };
        for k in cand.carried_indices {
            state.param_bindings.push((k, hdr));
        }
    }
    state.strs = hoist_theta_strs(fl, body, body_params, inputs, init_vals);
    state
}

/// Returns the preheader-hoisted `obj_tag` or loads it from `cp + FLAT_TAG_OFF`.
pub(crate) fn flat_tag_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    hoisted: Option<HoistedFlatHeader>,
) -> Value {
    hoisted.map_or_else(
        || {
            fl.builder
                .ins()
                .uload8(types::I64, MachMemFlags::trusted(), cp, FLAT_TAG_OFF)
        },
        |h| h.obj_tag,
    )
}

/// Returns the preheader-hoisted `len` or loads it from `cp + FLAT_LEN_OFF`.
pub(crate) fn flat_len_val<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    cp: Value,
    hoisted: Option<HoistedFlatHeader>,
) -> Value {
    hoisted.map_or_else(
        || {
            fl.builder
                .ins()
                .uload32(MachMemFlags::trusted(), cp, FLAT_LEN_OFF)
        },
        |h| h.len,
    )
}

#[cfg(test)]
#[path = "ssa_flat_header_licm_tests.rs"]
mod tests;
