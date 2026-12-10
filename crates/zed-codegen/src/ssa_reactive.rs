//! Cranelift SSA lowering and C-ABI symbol registration for reactive staging
//! (`EmitStaticLut`, `MemoCheckpoint`, and `RetainedPort` — `R9-01c`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{InstBuilder, StackSlotData, StackSlotKind, Type, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITBuilder;
use cranelift_module::{
    DataDescription, FuncId as ClifFuncId, Linkage, Module, default_libcall_names,
};
use cranelift_object::{ObjectBuilder, ObjectModule};
use zed_rt::abi;

use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::{CodegenError, OptLevel, backend_err, host_isa};

/// Declared Cranelift `FuncId` handles for reactive LUT, memo, and retained-port runtime ABI.
#[derive(Clone, Copy, Debug)]
pub struct ReactiveRtSymbols {
    /// `zed_rt_reactive_lut_index(table_bytes, table_len, idx, oob_atom) -> Word`
    pub lut_index: ClifFuncId,
    /// `zed_rt_reactive_memo_new(budget_bytes, max_untrusted) -> *mut RtReactiveMemo`
    pub memo_new: ClifFuncId,
    /// `zed_rt_reactive_memo_free(ctx, memo) -> u64`
    pub memo_free: ClifFuncId,
    /// `zed_rt_reactive_memo_lookup(ctx, memo, node_id, key_word, out_hit) -> Word`
    pub memo_lookup: ClifFuncId,
    /// `zed_rt_reactive_memo_store(ctx, memo, node_id, key_word, val_word, flags) -> u8`
    pub memo_store: ClifFuncId,
    /// `zed_rt_retained_port_new(port_id, budget, mem_weight, max_untrusted) -> *mut RtRetainedPortPool`
    pub port_new: ClifFuncId,
    /// `zed_rt_retained_port_retain(pool, key_lo, key_hi, cost, safety) -> u64`
    pub port_retain: ClifFuncId,
    /// `zed_rt_retained_port_wave(pool, tok, dyn_lo, dyn_hi, dyn_val, hot, out_kind) -> i64`
    pub port_wave: ClifFuncId,
    /// `zed_rt_retained_port_submit_imm(pool, s_lo, s_hi, d_lo, d_hi, d_val, hot) -> i64`
    pub port_submit_imm: ClifFuncId,
    /// `zed_rt_retained_port_release(pool, tok) -> u8`
    pub port_release: ClifFuncId,
    /// `zed_rt_retained_port_live_handles(pool) -> usize`
    pub port_live_handles: ClifFuncId,
    /// `zed_rt_retained_port_free(pool) -> usize`
    pub port_free: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const REACTIVE_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    ("zed_rt_reactive_lut_index", &[I64, I64, I64, I32], WORD),
    ("zed_rt_reactive_memo_new", &[I64, I64], &[I64]),
    ("zed_rt_reactive_memo_free", &[I64, I64], &[I64]),
    (
        "zed_rt_reactive_memo_lookup",
        &[I64, I64, I32, I64, I64, I64],
        WORD,
    ),
    (
        "zed_rt_reactive_memo_store",
        &[I64, I64, I32, I64, I64, I64, I64, I32],
        &[I8],
    ),
    ("zed_rt_retained_port_new", &[I32, I64, I64, I64], &[I64]),
    (
        "zed_rt_retained_port_retain",
        &[I64, I64, I64, I64, I8],
        &[I64],
    ),
    (
        "zed_rt_retained_port_wave",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    (
        "zed_rt_retained_port_submit_imm",
        &[I64, I64, I64, I64, I64, I64, I64],
        &[I64],
    ),
    ("zed_rt_retained_port_release", &[I64, I64], &[I8]),
    ("zed_rt_retained_port_live_handles", &[I64], &[I64]),
    ("zed_rt_retained_port_free", &[I64], &[I64]),
];

/// Registers all reactive staging & retained-port C-ABI symbols into Cranelift JIT.
pub(crate) fn register_reactive_rt_symbols(builder: &mut JITBuilder) {
    let entries: &[(&str, *const u8)] = &[
        (
            "zed_rt_reactive_lut_index",
            abi::zed_rt_reactive_lut_index as *const u8,
        ),
        (
            "zed_rt_reactive_memo_new",
            abi::zed_rt_reactive_memo_new as *const u8,
        ),
        (
            "zed_rt_reactive_memo_free",
            abi::zed_rt_reactive_memo_free as *const u8,
        ),
        (
            "zed_rt_reactive_memo_lookup",
            abi::zed_rt_reactive_memo_lookup as *const u8,
        ),
        (
            "zed_rt_reactive_memo_store",
            abi::zed_rt_reactive_memo_store as *const u8,
        ),
        (
            "zed_rt_retained_port_new",
            abi::zed_rt_retained_port_new as *const u8,
        ),
        (
            "zed_rt_retained_port_retain",
            abi::zed_rt_retained_port_retain as *const u8,
        ),
        (
            "zed_rt_retained_port_wave",
            abi::zed_rt_retained_port_wave as *const u8,
        ),
        (
            "zed_rt_retained_port_submit_imm",
            abi::zed_rt_retained_port_submit_imm as *const u8,
        ),
        (
            "zed_rt_retained_port_release",
            abi::zed_rt_retained_port_release as *const u8,
        ),
        (
            "zed_rt_retained_port_live_handles",
            abi::zed_rt_retained_port_live_handles as *const u8,
        ),
        (
            "zed_rt_retained_port_free",
            abi::zed_rt_retained_port_free as *const u8,
        ),
    ];
    for &(name, ptr) in entries {
        builder.symbol(name, ptr);
    }
}

/// Declares all reactive staging & retained-port runtime symbols as imports in `module`.
pub(crate) fn declare_reactive_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<ReactiveRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(REACTIVE_DECL_SPECS.len());
    for &(name, params, rets) in REACTIVE_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(ReactiveRtSymbols {
        lut_index: ids[0],
        memo_new: ids[1],
        memo_free: ids[2],
        memo_lookup: ids[3],
        memo_store: ids[4],
        port_new: ids[5],
        port_retain: ids[6],
        port_wave: ids[7],
        port_submit_imm: ids[8],
        port_release: ids[9],
        port_live_handles: ids[10],
        port_free: ids[11],
    })
}

/// Encodes a static finite-domain LUT slice into packed little-endian bytes.
#[must_use]
pub fn encode_static_lut_bytes(table: &[i64]) -> Vec<u8> {
    let mut bytes = Vec::with_capacity(table.len().saturating_mul(8));
    for &entry in table {
        bytes.extend_from_slice(&entry.to_le_bytes());
    }
    bytes
}

/// Lowers a Rule-2 `EmitStaticLut` lookup into Cranelift SSA by interning `table` in
/// `.rodata` / `ConstBlobPool` and calling `zed_rt_reactive_lut_index`.
pub fn emit_static_lut_lookup<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    table: &[i64],
    idx: SsaVal,
    out_repr: ValRepr,
) -> Result<SsaVal, CodegenError> {
    let bytes = encode_static_lut_bytes(table);
    let (ptr_val, _byte_len) = fl.intern_blob_val(&bytes)?;
    let len_val = fl.builder.ins().iconst(types::I64, table.len() as i64);
    let idx_i64 = match idx {
        SsaVal::I64(v) => v,
        other => box_to_word(&mut fl.builder, other).1,
    };
    let oob_atom = fl
        .builder
        .ins()
        .iconst(types::I32, i64::from(fl.mctx.atoms.out_of_bounds));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.reactive.lut_index, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[ptr_val, len_val, idx_i64, oob_atom]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    Ok(unbox_from_word(&mut fl.builder, out_repr, rt, rp))
}

/// Lowers a Rule-4 `MemoCheckpoint` lookup into Cranelift SSA, returning `(val, hit_i8)`.
pub fn emit_memo_checkpoint_lookup<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    memo_ptr: Value,
    node_id: u32,
    key: SsaVal,
    out_repr: ValRepr,
) -> (SsaVal, Value) {
    let (kt, kp) = box_to_word(&mut fl.builder, key);
    let hit_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3));
    let hit_ptr = fl.builder.ins().stack_addr(types::I64, hit_slot, 0);
    let nid_v = fl.builder.ins().iconst(types::I32, i64::from(node_id));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.reactive.memo_lookup, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, memo_ptr, nid_v, kt, kp, hit_ptr]);
    let (rt, rp) = {
        let r = fl.builder.inst_results(call);
        (r[0], r[1])
    };
    let hit_i8 = fl
        .builder
        .ins()
        .stack_load(types::I64, types::I8, hit_slot, 0);
    (unbox_from_word(&mut fl.builder, out_repr, rt, rp), hit_i8)
}

/// Lowers a Rule-4 `MemoCheckpoint` store into Cranelift SSA, returning status `I8`
/// (`1` = early-cutoff hit, `0` = stored/changed, `2` = refused/secret).
pub fn emit_memo_checkpoint_store<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    memo_ptr: Value,
    node_id: u32,
    key: SsaVal,
    val: SsaVal,
    flags: u32,
) -> Value {
    let (kt, kp) = box_to_word(&mut fl.builder, key);
    let (vt, vp) = box_to_word(&mut fl.builder, val);
    let nid_v = fl.builder.ins().iconst(types::I32, i64::from(node_id));
    let flg_v = fl.builder.ins().iconst(types::I32, i64::from(flags));
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.reactive.memo_store, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[fl.ctx_val, memo_ptr, nid_v, kt, kp, vt, vp, flg_v],
    );
    fl.builder.inst_results(call)[0]
}

/// Lowers a Rule-6 `RetainedPort` warm-wave `patch + invoke` dispatch into Cranelift SSA,
/// returning `(result_i64, dispatch_kind_i8)`.
pub fn emit_retained_port_wave<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    pool_ptr: Value,
    handle_tok: Value,
    dyn_lo: Value,
    dyn_hi: Value,
    dyn_val: Value,
    hot_arg: Value,
) -> (Value, Value) {
    let kind_slot =
        fl.builder
            .create_sized_stack_slot(StackSlotData::new(StackSlotKind::ExplicitSlot, 8, 3));
    let kind_ptr = fl.builder.ins().stack_addr(types::I64, kind_slot, 0);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.reactive.port_wave, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[
            pool_ptr, handle_tok, dyn_lo, dyn_hi, dyn_val, hot_arg, kind_ptr,
        ],
    );
    let out_i64 = fl.builder.inst_results(call)[0];
    let kind_i8 = fl
        .builder
        .ins()
        .stack_load(types::I64, types::I8, kind_slot, 0);
    (out_i64, kind_i8)
}

/// Summary artifact produced by compiling a standalone reactive static-LUT object module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReactiveLutObject {
    /// Emitted Cranelift CLIF IR text for inspection and `--remarks=opt` / `zedc inspect`.
    pub clif: String,
    /// Relocatable ELF `.o` bytes embedding `.rodata` LUT entries and `zed_rt_reactive_lut_index`.
    pub object_bytes: Vec<u8>,
    /// Number of entries baked into `.rodata`.
    pub entries: usize,
    /// Exact `.rodata` byte footprint (`entries * 8`).
    pub rodata_bytes: usize,
}

/// Lowers a Rule-2 `EmitStaticLut` table into a standalone Cranelift `ObjectModule`,
/// returning inspectable CLIF IR and valid relocatable ELF `.o` bytes (`#![forbid(unsafe_code)]`).
pub fn emit_reactive_lut_object(
    func_name: &str,
    table: &[i64],
    out_of_bounds_atom: u32,
    opt: OptLevel,
) -> Result<ReactiveLutObject, CodegenError> {
    let isa = host_isa(opt)?;
    let builder = ObjectBuilder::new(isa, "zed_reactive_lut", default_libcall_names())?;
    let mut module = ObjectModule::new(builder);
    let rsyms = declare_reactive_rt_symbols(&mut module)?;

    let lut_bytes = encode_static_lut_bytes(table);
    let data_id = module.declare_anonymous_data(false, false)?;
    let mut desc = DataDescription::new();
    desc.set_align(8);
    desc.define(lut_bytes.clone().into_boxed_slice());
    module.define_data(data_id, &desc)?;

    let sig = make_sig(&module, &[types::I64], WORD);
    let fid = module.declare_function(func_name, Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;

    let mut fb_ctx = FunctionBuilderContext::new();
    let mut fb = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = fb.create_block();
    fb.append_block_params_for_function_params(entry);
    fb.switch_to_block(entry);
    fb.seal_block(entry);

    let idx_v = fb.block_params(entry)[0];
    let gv = module.declare_data_in_func(data_id, fb.func);
    let ptr_v = fb.ins().symbol_value(types::I64, gv);
    let len_v = fb.ins().iconst(types::I64, table.len() as i64);
    let oob_v = fb.ins().iconst(types::I32, i64::from(out_of_bounds_atom));
    let callee = module.declare_func_in_func(rsyms.lut_index, fb.func);
    let call = fb.ins().call(callee, &[ptr_v, len_v, idx_v, oob_v]);
    let (rt, rp) = {
        let r = fb.inst_results(call);
        (r[0], r[1])
    };
    fb.ins().return_(&[rt, rp]);
    fb.finalize(module.target_config());

    let clif = ctx.func.display().to_string();
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    let object_bytes = module.finish().emit().map_err(backend_err)?;
    Ok(ReactiveLutObject {
        clif,
        object_bytes,
        entries: table.len(),
        rodata_bytes: lut_bytes.len(),
    })
}
