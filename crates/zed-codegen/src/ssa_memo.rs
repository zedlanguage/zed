//! Native Cranelift SSA lowering for `@memoized` pure functions (`R5-02b/fact-cache`,
//! `design/05-05 §4.1`–`§4.2`).
//!
//! Emits a stack-allocated lookup/insert prologue & epilogue around top-level
//! `@memoized` functions (`ZirModule::memoized_funcs`):
//! - Entry wrappers (`zed_entry_*`) bracket execution with
//!   `zed_rt_memo_scope_enter` / `zed_rt_memo_scope_exit` whenever the module
//!   contains at least one `@memoized` function (zero instructions otherwise).
//! - Prologue hashes `(fn_id, boxed_args)` once into a 32-byte stack `FactAddr`
//!   slot via `zed_rt_memo_ctx_lookup`; on cache hit, drops any `Owned` formal
//!   parameters (exact Perceus RC balance), unboxes the cached result, and
//!   returns in `O(1)` without entering the function body or stack guard.
//! - Epilogue stores the computed result via `zed_rt_memo_ctx_insert` using the
//!   precomputed 32-byte stack key (zero re-hashing, zero UAF on consumed/reused
//!   `Owned` parameters), skipping resource-exhaustion atoms (`#stackOverflow`,
//!   `#fuelExhausted`, cancellation).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, Value, types,
};
use cranelift_frontend::FunctionBuilder;
use cranelift_jit::JITBuilder;
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module};
use zed_rt::abi::{self, MEMO_STATUS_HIT, MEMO_STATUS_MISS, PAR_BOOL_CANCELLED_ATOM};
use zed_rt::tag;
use zed_zir::{OwnershipMode, ValueId};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::ssa_entry::FuncMeta;
use crate::ssa_lower::{FuncLowerCtx, FuncValMap, LowerModuleCtx};

/// Declared Cranelift `FuncId` handles for `@memoized` runtime C-ABI calls.
#[derive(Clone, Copy, Debug)]
pub struct MemoRtSymbols {
    /// `zed_rt_memo_scope_enter(ctx)`
    pub scope_enter: ClifFuncId,
    /// `zed_rt_memo_scope_exit(ctx) -> u64`
    pub scope_exit: ClifFuncId,
    /// `zed_rt_memo_ctx_lookup(ctx, fn_id, args_ptr, args_len, out_key, out_val) -> u8`
    pub ctx_lookup: ClifFuncId,
    /// `zed_rt_memo_ctx_insert(ctx, key_ptr, val_tag, val_pay) -> u8`
    pub ctx_insert: ClifFuncId,
}

/// Active per-function `@memoized` prologue state carried to the function epilogue.
#[derive(Clone, Copy, Debug)]
pub(crate) struct FuncMemoState {
    /// `I64` pointer to the 32-byte stack `FactAddr` slot written by `ctx_lookup`.
    pub(crate) key_ptr: Value,
    /// `I8` status returned by `ctx_lookup` (`MEMO_STATUS_MISS` triggers epilogue insert).
    pub(crate) lookup_status: Value,
}

/// Registers every `zed_rt_memo_*` and `zed_rt_concurrent_memo_*` symbol into `builder` for JIT.
pub fn register_memo_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_memo_scope_enter",
        abi::zed_rt_memo_scope_enter as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_scope_exit",
        abi::zed_rt_memo_scope_exit as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_ctx_lookup",
        abi::zed_rt_memo_ctx_lookup as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_ctx_insert",
        abi::zed_rt_memo_ctx_insert as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_arena_new",
        abi::zed_rt_memo_arena_new as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_arena_free",
        abi::zed_rt_memo_arena_free as *const u8,
    );
    builder.symbol("zed_rt_memo_lookup", abi::zed_rt_memo_lookup as *const u8);
    builder.symbol("zed_rt_memo_insert", abi::zed_rt_memo_insert as *const u8);
    builder.symbol(
        "zed_rt_memo_cutoff_update",
        abi::zed_rt_memo_cutoff_update as *const u8,
    );
    builder.symbol(
        "zed_rt_memo_arena_stats",
        abi::zed_rt_memo_arena_stats as *const u8,
    );
    builder.symbol(
        "zed_rt_concurrent_memo_new",
        abi::zed_rt_concurrent_memo_new as *const u8,
    );
    builder.symbol(
        "zed_rt_concurrent_memo_free",
        abi::zed_rt_concurrent_memo_free as *const u8,
    );
    builder.symbol(
        "zed_rt_concurrent_memo_lookup",
        abi::zed_rt_concurrent_memo_lookup as *const u8,
    );
    builder.symbol(
        "zed_rt_concurrent_memo_insert",
        abi::zed_rt_concurrent_memo_insert as *const u8,
    );
}

/// Declares the 4 codegen-invoked `@memoized` runtime symbols inside `module`.
pub fn declare_memo_rt_symbols<M: Module>(module: &mut M) -> Result<MemoRtSymbols, CodegenError> {
    let i64_ty = types::I64;
    let i8_ty = types::I8;
    let s_enter = make_sig(module, &[i64_ty], &[]);
    let s_exit = make_sig(module, &[i64_ty], &[i64_ty]);
    let s_lookup = make_sig(
        module,
        &[i64_ty, i64_ty, i64_ty, i64_ty, i64_ty, i64_ty],
        &[i8_ty],
    );
    let s_insert = make_sig(module, &[i64_ty, i64_ty, i64_ty, i64_ty], &[i8_ty]);
    Ok(MemoRtSymbols {
        scope_enter: module.declare_function(
            "zed_rt_memo_scope_enter",
            Linkage::Import,
            &s_enter,
        )?,
        scope_exit: module.declare_function("zed_rt_memo_scope_exit", Linkage::Import, &s_exit)?,
        ctx_lookup: module.declare_function(
            "zed_rt_memo_ctx_lookup",
            Linkage::Import,
            &s_lookup,
        )?,
        ctx_insert: module.declare_function(
            "zed_rt_memo_ctx_insert",
            Linkage::Import,
            &s_insert,
        )?,
    })
}

/// Opens a `@memoizationArena` scope in `zed_entry_*` when the module uses `@memoized`.
pub(crate) fn emit_memo_scope_enter<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
) {
    if mctx.zir.memoized_funcs.is_empty() {
        return;
    }
    let enter_ref = mctx
        .clif
        .declare_func_in_func(mctx.rt.memo.scope_enter, builder.func);
    builder.ins().call(enter_ref, &[ctx_val]);
}

/// Closes the `@memoizationArena` scope in `zed_entry_*` when the module uses `@memoized`.
pub(crate) fn emit_memo_scope_exit<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
) {
    if mctx.zir.memoized_funcs.is_empty() {
        return;
    }
    let exit_ref = mctx
        .clif
        .declare_func_in_func(mctx.rt.memo.scope_exit, builder.func);
    builder.ins().call(exit_ref, &[ctx_val]);
}

/// Emits the `@memoized` cache-lookup prologue for `meta` when tagged in
/// `ZirModule::memoized_funcs`, returning `Some(FuncMemoState)` for the epilogue.
pub(crate) fn emit_memo_prologue<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    meta: FuncMeta,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    result_reprs: &[ValRepr],
) -> Option<FuncMemoState> {
    if !mctx.zir.is_memoized_func(meta.zir_id) || result_reprs.len() != 1 {
        return None;
    }
    let (args_ptr, args_len) = pack_memo_args(builder, param_vids, val_map);
    let key_slot =
        builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 32, 3));
    let out_slot =
        builder.create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 16, 3));
    let key_ptr = builder.ins().stack_addr(types::I64, key_slot, 0);
    let out_ptr = builder.ins().stack_addr(types::I64, out_slot, 0);
    let fn_id_v = builder
        .ins()
        .iconst(types::I64, i64::from(meta.zir_id.0) + 1);

    let lookup_ref = mctx
        .clif
        .declare_func_in_func(mctx.rt.memo.ctx_lookup, builder.func);
    let call = builder.ins().call(
        lookup_ref,
        &[ctx_val, fn_id_v, args_ptr, args_len, key_ptr, out_ptr],
    );
    let status = builder.inst_results(call)[0];
    let is_hit = builder
        .ins()
        .icmp_imm_s(IntCC::Equal, status, i64::from(MEMO_STATUS_HIT));

    let hit_blk = builder.create_block();
    let miss_blk = builder.create_block();
    builder.ins().brif(is_hit, hit_blk, &[], miss_blk, &[]);

    builder.switch_to_block(hit_blk);
    builder.seal_block(hit_blk);
    emit_memo_hit_return(
        mctx,
        builder,
        ctx_val,
        meta,
        param_vids,
        val_map,
        out_ptr,
        result_reprs[0],
    );

    builder.switch_to_block(miss_blk);
    builder.seal_block(miss_blk);
    Some(FuncMemoState {
        key_ptr,
        lookup_status: status,
    })
}

fn pack_memo_args(
    builder: &mut FunctionBuilder<'_>,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
) -> (Value, Value) {
    let len = builder.ins().iconst(types::I64, param_vids.len() as i64);
    if param_vids.is_empty() {
        return (builder.ins().iconst(types::I64, 0), len);
    }
    let byte_size = (param_vids.len() * 16) as u32;
    let slot = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        byte_size,
        3,
    ));
    for (idx, &pvid) in param_vids.iter().enumerate() {
        let v = val_map.get(pvid).copied().unwrap_or(SsaVal::Unit);
        let (wt, wp) = box_to_word(builder, v);
        let off = (idx * 16) as i32;
        builder.ins().stack_store(types::I64, wt, slot, off);
        builder.ins().stack_store(types::I64, wp, slot, off + 8);
    }
    let ptr = builder.ins().stack_addr(types::I64, slot, 0);
    (ptr, len)
}

#[expect(
    clippy::too_many_arguments,
    reason = "hit-return drops Owned params and unboxes the cached Word from out_ptr"
)]
fn emit_memo_hit_return<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    builder: &mut FunctionBuilder<'_>,
    ctx_val: Value,
    meta: FuncMeta,
    param_vids: &[ValueId],
    val_map: &FuncValMap,
    out_ptr: Value,
    ret_repr: ValRepr,
) {
    let mf = MachMemFlags::trusted();
    let wt = builder.ins().load(types::I64, mf, out_ptr, 0);
    let wp = builder.ins().load(types::I64, mf, out_ptr, 8);
    if let Some(rp) = mctx.rc.region(meta.body) {
        for (&pvid, &mode) in param_vids.iter().zip(rp.param_modes.iter()) {
            if mode == OwnershipMode::Owned
                && let Some(&v) = val_map.get(pvid)
            {
                let dec_sym = mctx.share.rc_dec_sym(mctx.zir, &mctx.rt, pvid);
                let (pt, pp) = box_to_word(builder, v);
                let dec = mctx.clif.declare_func_in_func(dec_sym, builder.func);
                builder.ins().call(dec, &[ctx_val, pt, pp]);
            }
        }
    }
    let unboxed = unbox_from_word(builder, ret_repr, wt, wp);
    let mut ret_raw = Vec::new();
    unboxed.push_values(&mut ret_raw);
    builder.ins().return_(&ret_raw);
}

/// Emits the `@memoized` cache-insert epilogue storing `results[0]` under the
/// precomputed stack key when the prologue recorded [`MEMO_STATUS_MISS`].
pub(crate) fn emit_memo_epilogue<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    results: &[SsaVal],
    result_reprs: &[ValRepr],
) {
    let Some(memo) = fl.mctx.ext.active_memo else {
        return;
    };
    let res_val = results.first().copied().unwrap_or(SsaVal::Unit);
    let (wt, wp) = box_to_word(&mut fl.builder, res_val);
    let mut should_store = fl.builder.ins().icmp_imm_s(
        IntCC::Equal,
        memo.lookup_status,
        i64::from(MEMO_STATUS_MISS),
    );
    if result_reprs.first() == Some(&ValRepr::BoxedWord) {
        let is_atom = fl
            .builder
            .ins()
            .icmp_imm_s(IntCC::Equal, wt, tag::ATOM as i64);
        let is_ovf =
            fl.builder
                .ins()
                .icmp_imm_s(IntCC::Equal, wp, i64::from(fl.mctx.atoms.stack_overflow));
        let is_fuel =
            fl.builder
                .ins()
                .icmp_imm_s(IntCC::Equal, wp, i64::from(fl.mctx.atoms.fuel_exhausted));
        let is_cancel =
            fl.builder
                .ins()
                .icmp_imm_s(IntCC::Equal, wp, i64::from(PAR_BOOL_CANCELLED_ATOM));
        let err_a = fl.builder.ins().bor(is_ovf, is_fuel);
        let err_any = fl.builder.ins().bor(err_a, is_cancel);
        let is_res_err = fl.builder.ins().band(is_atom, err_any);
        let not_res_err = fl.builder.ins().icmp_imm_s(IntCC::Equal, is_res_err, 0);
        should_store = fl.builder.ins().band(should_store, not_res_err);
    }

    let store_blk = fl.builder.create_block();
    let done_blk = fl.builder.create_block();
    fl.builder
        .ins()
        .brif(should_store, store_blk, &[], done_blk, &[]);

    fl.builder.switch_to_block(store_blk);
    fl.builder.seal_block(store_blk);
    let ins_ref = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.memo.ctx_insert, fl.builder.func);
    fl.builder
        .ins()
        .call(ins_ref, &[fl.ctx_val, memo.key_ptr, wt, wp]);
    fl.builder.ins().jump(done_blk, &[]);

    fl.builder.switch_to_block(done_blk);
    fl.builder.seal_block(done_blk);
}
