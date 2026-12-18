//! Loop-invariant `Utf8String` and `Bytes` byte-view hoisting (`LICM`) out of `Theta`
//! loops (`Wave O25` + `Wave O26` zero-allocation stack-slot `RopeConcat` flattening +
//! `Wave P4B` hoisted length reads, zero-spill fused `StrByteAt`, and `@cryptosafe` guard).
//!
//! When an immutable string or byte slice is read via `StrByteAt`/`StrByteLen` or
//! `BytesGet`/`BytesLen` inside a `Theta` body, its `(data_ptr, byte_len)` view is
//! computed once in the preheader (disabled inside `@cryptosafe` scopes):
//!
//! * `SmallString`/`SmallBytes` (`0..=14` inline bytes): spilled once in the preheader
//!   to a 16-byte stack slot so inline bytes become contiguous at `slot + 2`.
//! * `HEAP_PTR -> ObjTag::RopeLeaf`: direct `sp + FLAT_DATA_OFF` with the `u32` length.
//! * `HEAP_PTR -> ObjTag::RopeConcat` (when `flatten_rope` is enabled and
//!   `total_bytes <= ROPE_FLAT_STACK_CAP`): iteratively DFS-flattened into a stack buffer.
//! * Anything else: `(0, 0)`, so every `idx < byte_len` or `data_ptr != 0` check fails
//!   and the runtime slow path handles it unchanged.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    Block, InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_module::Module;
use zed_hash::FastHashMap;
use zed_rt::{ObjTag, SMALL_INLINE_CAP, tag};
use zed_zir::{NodeKind, PrimOp, RegionId, ValueId, ZirModule, ZirType};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr};
use crate::ssa_flat_header_licm::{
    is_gamma_invariant_carried, resolve_alias, scan_theta_body_array_uses,
};
use crate::ssa_flat_push::extract_fused_index;
use crate::ssa_flat_vec::{FLAT_DATA_OFF, FLAT_LEN_OFF, FLAT_TAG_OFF, guard_step, jump_ssa};
use crate::ssa_lower::FuncLowerCtx;
use crate::ssa_prim_domain::is_cryptosafe_func;
use crate::ssa_str_fast::{
    emit_leaf_str_byte_val, emit_rope_concat_flatten, emit_small_str_byte_val,
};
use crate::tail_lower::append_merge_params;

/// General-purpose SIMD (`I8X16`) and SWAR (`I64`) byte-scan and copy lowering.
#[path = "ssa_str_scan.rs"]
pub(crate) mod ssa_str_scan;

pub(crate) use ssa_str_scan::emit_simd_copy_bytes as emit_copy_bytes;

/// Byte offset of inline `SmallString`/`SmallBytes` data inside the spilled `(tag, payload)` slot.
pub(crate) const SMALL_STR_DATA_OFF: i32 = 2;

/// Preheader-hoisted contiguous byte view of one `Utf8String` or `Bytes`.
///
/// `data_ptr == 0 && byte_len == 0` marks a non-flat value (slow path only).
#[derive(Clone, Copy, Debug)]
pub(crate) struct HoistedStrView {
    pub(crate) data_ptr: Value,
    pub(crate) byte_len: Value,
}

/// Active per-loop table keyed by the string/bytes `Word` registers `(tag, payload)`.
#[derive(Default)]
pub(crate) struct HoistedStrTable {
    entries: FastHashMap<(Value, Value), HoistedStrView>,
}

type StrUndo = Vec<((Value, Value), Option<HoistedStrView>)>;

impl HoistedStrTable {
    #[must_use]
    pub(crate) fn get(&self, key: (Value, Value)) -> Option<HoistedStrView> {
        self.entries.get(&key).copied()
    }

    pub(crate) fn insert(
        &mut self,
        key: (Value, Value),
        view: HoistedStrView,
    ) -> Option<HoistedStrView> {
        self.entries.insert(key, view)
    }

    pub(crate) fn restore(&mut self, undo: StrUndo) {
        for (key, prev) in undo.into_iter().rev() {
            match prev {
                Some(v) => {
                    self.entries.insert(key, v);
                }
                None => {
                    self.entries.remove(&key);
                }
            }
        }
    }
}

/// Scope guard returned by [`hoist_theta_strs`] for one `Theta`.
#[derive(Default)]
pub(crate) struct ThetaStrLicmState {
    undo: StrUndo,
    bindings: Vec<(usize, HoistedStrView)>,
}

impl ThetaStrLicmState {
    /// Registers hoisted views for loop-invariant `header_blk` `carried` params.
    pub(crate) fn bind_carried<M: Module>(
        &mut self,
        fl: &mut FuncLowerCtx<'_, '_, M>,
        carried: &[SsaVal],
    ) {
        for (k, view) in std::mem::take(&mut self.bindings) {
            if let Some(&SsaVal::Word(st, sp)) = carried.get(k) {
                let prev = fl.mctx.ext.hoisted_strs.insert((st, sp), view);
                self.undo.push(((st, sp), prev));
            }
        }
    }

    /// Restores the hoisted table when leaving the `Theta` body.
    pub(crate) fn restore<M: Module>(self, fl: &mut FuncLowerCtx<'_, '_, M>) {
        fl.mctx.ext.hoisted_strs.restore(self.undo);
    }
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) struct StrHoistCandidate {
    pub(crate) pre_vid: ValueId,
    pub(crate) carried: Vec<usize>,
}

fn collect_view_candidates(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
    reads: &[ValueId],
    want_bytes: bool,
) -> Vec<StrHoistCandidate> {
    let Some(reg) = zir.regions.get(body) else {
        return Vec::new();
    };
    let next = reg.results.get(1..).unwrap_or(&[]);
    let mut inv: FastHashMap<ValueId, (ValueId, usize)> = FastHashMap::default();
    for (k, ((&p, &iv), &nv)) in body_params.iter().zip(inputs).zip(next).enumerate() {
        if is_gamma_invariant_carried(zir, p, nv) {
            inv.insert(p, (iv, k));
        }
    }
    let scan = scan_theta_body_array_uses(zir, body);
    let mut out: Vec<StrHoistCandidate> = Vec::new();
    for &raw in reads {
        let root = resolve_alias(&scan.aliases, raw);
        let (pre, k) = match inv.get(&root) {
            Some(&(iv, k)) => (iv, Some(k)),
            None if !scan.local_defs.contains(&root) => (root, None),
            None => continue,
        };
        let ty_ok = zir.edge_fact(pre).is_some_and(|f| {
            if want_bytes {
                matches!(f.ty, ZirType::Bytes | ZirType::Unknown)
            } else {
                matches!(f.ty, ZirType::Str | ZirType::Unknown)
            }
        });
        if !ty_ok {
            continue;
        }
        if let Some(c) = out.iter_mut().find(|c| c.pre_vid == pre) {
            if let Some(k) = k
                && !c.carried.contains(&k)
            {
                c.carried.push(k);
            }
        } else {
            out.push(StrHoistCandidate {
                pre_vid: pre,
                carried: k.into_iter().collect(),
            });
        }
    }
    out
}

fn collect_prim_view_reads(zir: &ZirModule, body: RegionId, want_bytes: bool) -> Vec<ValueId> {
    let mut out = Vec::new();
    let mut stack = vec![body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = zir.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = zir.nodes.get(nid) else {
                continue;
            };
            let nins = zir.node_inputs(nid).unwrap_or(&[]);
            match node.kind {
                NodeKind::Prim(PrimOp::BytesGet | PrimOp::BytesLen) if want_bytes => {
                    out.extend(nins.first().copied());
                }
                NodeKind::Prim(PrimOp::StrByteAt | PrimOp::StrByteLen) if !want_bytes => {
                    out.extend(nins.first().copied());
                }
                NodeKind::Gamma { branches } => {
                    stack.extend(zir.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::ElseHandle {
                    body: eb,
                    arms,
                    default_arm,
                } => {
                    stack.push(eb);
                    if let Some(da) = default_arm {
                        stack.push(da);
                    }
                    stack.extend(zir.else_arms(arms).unwrap_or(&[]).iter().map(|a| a.handler));
                }
                NodeKind::Theta { body: tb } => stack.push(tb),
                _ => {}
            }
        }
    }
    out
}

/// Collects loop-invariant `Str` values read by `StrByteAt` or `StrByteLen` inside `body`.
pub(crate) fn collect_str_candidates(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
) -> Vec<StrHoistCandidate> {
    let reads = collect_prim_view_reads(zir, body, false);
    collect_view_candidates(zir, body, body_params, inputs, &reads, false)
}

/// Collects loop-invariant `Bytes` values read by `BytesGet` or `BytesLen` inside `body`.
pub(crate) fn collect_bytes_candidates(
    zir: &ZirModule,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
) -> Vec<StrHoistCandidate> {
    let reads = collect_prim_view_reads(zir, body, true);
    collect_view_candidates(zir, body, body_params, inputs, &reads, true)
}

/// Emits the `(data_ptr, byte_len)` view of the string `Word` `(st, sp)`.
///
/// When `flatten_rope` is `true` (loop-preheader LICM), `ObjTag::RopeConcat`
/// strings up to `ROPE_FLAT_STACK_CAP` bytes are flattened into a stack buffer.
pub(crate) fn emit_str_view(
    b: &mut FunctionBuilder<'_>,
    st: Value,
    sp: Value,
    flatten_rope: bool,
) -> HoistedStrView {
    let done = b.create_block();
    b.append_block_param(done, types::I64);
    b.append_block_param(done, types::I64);
    let none = b.create_block();
    b.set_cold_block(none);
    let (small, heap) = (b.create_block(), b.create_block());
    let slot = b.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let low = b.ins().band_imm_u(st, 0xFF);
    let is_small = b.ins().icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
    b.ins().brif(is_small, small, &[], heap, &[]);

    b.switch_to_block(small);
    b.seal_block(small);
    let sh8 = b.ins().ushr_imm_u(st, 8);
    let slen = b.ins().band_imm_u(sh8, 0xFF);
    let cap_ok = b.ins().icmp_imm_u(
        IntCC::UnsignedLessThanOrEqual,
        slen,
        SMALL_INLINE_CAP as i64,
    );
    guard_step(b, cap_ok, none);
    b.ins().stack_store(types::I64, st, slot, 0);
    b.ins().stack_store(types::I64, sp, slot, 8);
    let sptr = b.ins().stack_addr(types::I64, slot, SMALL_STR_DATA_OFF);
    b.ins().jump(done, &[sptr.into(), slen.into()]);

    b.switch_to_block(heap);
    b.seal_block(heap);
    let is_heap = b.ins().icmp_imm_s(IntCC::Equal, st, tag::HEAP_PTR as i64);
    guard_step(b, is_heap, none);
    let mf = MachMemFlags::trusted();
    let otag = b.ins().uload8(types::I64, mf, sp, FLAT_TAG_OFF);
    let is_leaf = b
        .ins()
        .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeLeaf as i64);
    if flatten_rope {
        let (leaf_blk, concat_blk) = (b.create_block(), b.create_block());
        b.set_cold_block(concat_blk);
        b.ins().brif(is_leaf, leaf_blk, &[], concat_blk, &[]);
        b.switch_to_block(leaf_blk);
        b.seal_block(leaf_blk);
        let rlen = b.ins().uload32(mf, sp, FLAT_LEN_OFF);
        let dptr = b.ins().iadd_imm_s(sp, i64::from(FLAT_DATA_OFF));
        b.ins().jump(done, &[dptr.into(), rlen.into()]);

        b.switch_to_block(concat_blk);
        b.seal_block(concat_blk);
        let is_concat = b
            .ins()
            .icmp_imm_s(IntCC::Equal, otag, ObjTag::RopeConcat as i64);
        guard_step(b, is_concat, none);
        emit_rope_concat_flatten(b, st, sp, slot, done, none);
    } else {
        guard_step(b, is_leaf, none);
        let rlen = b.ins().uload32(mf, sp, FLAT_LEN_OFF);
        let dptr = b.ins().iadd_imm_s(sp, i64::from(FLAT_DATA_OFF));
        b.ins().jump(done, &[dptr.into(), rlen.into()]);
    }

    b.switch_to_block(none);
    b.seal_block(none);
    let zero = b.ins().iconst(types::I64, 0);
    b.ins().jump(done, &[zero.into(), zero.into()]);

    b.switch_to_block(done);
    b.seal_block(done);
    let ps = b.block_params(done);
    HoistedStrView {
        data_ptr: ps[0],
        byte_len: ps[1],
    }
}

/// Emits a bounds-checked `uload8 [data_ptr + idx]`, jumping to `slow` when
/// `idx >= byte_len` (unsigned, so negative indices and `(0, 0)` views fail).
pub(crate) fn emit_str_view_load(
    b: &mut FunctionBuilder<'_>,
    view: HoistedStrView,
    idx: Value,
    slow: Block,
) -> Value {
    let in_b = b.ins().icmp(IntCC::UnsignedLessThan, idx, view.byte_len);
    guard_step(b, in_b, slow);
    let addr = b.ins().iadd(view.data_ptr, idx);
    b.ins().uload8(types::I64, MachMemFlags::trusted(), addr, 0)
}

fn hoist_view_list<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    state: &mut ThetaStrLicmState,
    init_vals: &[SsaVal],
    cands: Vec<StrHoistCandidate>,
    is_bytes: bool,
) {
    for cand in cands {
        let pre_val = cand
            .carried
            .first()
            .and_then(|&k| init_vals.get(k).copied())
            .unwrap_or_else(|| fl.val(cand.pre_vid));
        let (t, p) = box_to_word(&mut fl.builder, pre_val);
        let view = if let Some(v) = fl.mctx.ext.hoisted_strs.get((t, p)) {
            v
        } else {
            let v = if is_bytes {
                crate::ssa_bytes_fast::emit_bytes_view(&mut fl.builder, t, p)
            } else {
                emit_str_view(&mut fl.builder, t, p, true)
            };
            let prev = fl.mctx.ext.hoisted_strs.insert((t, p), v);
            state.undo.push(((t, p), prev));
            v
        };
        state
            .bindings
            .extend(cand.carried.iter().map(|&k| (k, view)));
    }
}

/// Emits preheader views for all loop-invariant `Utf8String` and `Bytes` values in `body`
/// (fail-closed inside `@cryptosafe` functions or switches).
pub(crate) fn hoist_theta_strs<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    body: RegionId,
    body_params: &[ValueId],
    inputs: &[ValueId],
    init_vals: &[SsaVal],
) -> ThetaStrLicmState {
    let mut state = ThetaStrLicmState::default();
    if !fl.mctx.opt.enabled
        || fl.mctx.ct_rc_scopes.is_cryptosafe_switch(body)
        || is_cryptosafe_func(fl)
    {
        return state;
    }
    let str_cands = collect_str_candidates(fl.mctx.zir, body, body_params, inputs);
    hoist_view_list(fl, &mut state, init_vals, str_cands, false);
    let bytes_cands = collect_bytes_candidates(fl.mctx.zir, body, body_params, inputs);
    hoist_view_list(fl, &mut state, init_vals, bytes_cands, true);
    state
}

/// Calls the runtime `str_ops.byte_at` slow path, returning its result `Word`.
pub(crate) fn call_str_byte_at_rt<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    st: Value,
    sp: Value,
    it: Value,
    ip: Value,
) -> (Value, Value) {
    let atoms_ptr = fl.atoms_ptr_val();
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.str_ops.byte_at, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, atoms_ptr, st, sp, it, ip]);
    let r = fl.builder.inst_results(call);
    (r[0], r[1])
}

/// Emits fused `ElseHandle(StrByteAt)`: uses hoisted view when available, or
/// zero-spill `SmallString` register shift / `RopeLeaf` `uload8` otherwise.
pub(crate) fn emit_fused_str_byte_at<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    inputs: &[ValueId],
    out_repr: ValRepr,
    out_reprs: &[ValRepr],
) -> (Block, Value, Value) {
    let sval = inputs.first().map_or(SsaVal::Unit, |&v| fl.val(v));
    let ival = inputs.get(1).map_or(SsaVal::Unit, |&v| fl.val(v));
    let (idx_ok, idx_reg, _) = extract_fused_index(&mut fl.builder, ival, false);
    let (st, sp) = box_to_word(&mut fl.builder, sval);
    let (it, ip) = box_to_word(&mut fl.builder, ival);
    let merge_blk = fl.builder.create_block();
    append_merge_params(&mut fl.builder, merge_blk, out_reprs);
    let slow_blk = fl.builder.create_block();
    fl.builder.set_cold_block(slow_blk);

    if is_cryptosafe_func(fl) {
        fl.builder.ins().jump(slow_blk, &[]);
    } else {
        if let Some(ok) = idx_ok {
            guard_step(&mut fl.builder, ok, slow_blk);
        }
        if let Some(view) = fl.mctx.ext.hoisted_strs.get((st, sp)) {
            let byte = emit_str_view_load(&mut fl.builder, view, idx_reg, slow_blk);
            let fast = convert_repr(&mut fl.builder, SsaVal::I64(byte), out_repr);
            jump_ssa(&mut fl.builder, merge_blk, fast);
        } else {
            let (small_blk, leaf_blk) = (fl.builder.create_block(), fl.builder.create_block());
            let low = fl.builder.ins().band_imm_u(st, 0xFF);
            let is_small = fl
                .builder
                .ins()
                .icmp_imm_s(IntCC::Equal, low, tag::SMALL_STR as i64);
            fl.builder
                .ins()
                .brif(is_small, small_blk, &[], leaf_blk, &[]);

            fl.builder.switch_to_block(small_blk);
            fl.builder.seal_block(small_blk);
            let sbyte = emit_small_str_byte_val(&mut fl.builder, st, sp, idx_reg, slow_blk);
            let sm_fast = convert_repr(&mut fl.builder, SsaVal::I64(sbyte), out_repr);
            jump_ssa(&mut fl.builder, merge_blk, sm_fast);

            fl.builder.switch_to_block(leaf_blk);
            fl.builder.seal_block(leaf_blk);
            let rbyte = emit_leaf_str_byte_val(&mut fl.builder, st, sp, idx_reg, slow_blk);
            let lf_fast = convert_repr(&mut fl.builder, SsaVal::I64(rbyte), out_repr);
            jump_ssa(&mut fl.builder, merge_blk, lf_fast);
        }
    }

    fl.builder.switch_to_block(slow_blk);
    fl.builder.seal_block(slow_blk);
    let (rt, rp) = call_str_byte_at_rt(fl, st, sp, it, ip);
    (merge_blk, rt, rp)
}

#[cfg(test)]
#[path = "ssa_str_licm_tests.rs"]
mod tests;
