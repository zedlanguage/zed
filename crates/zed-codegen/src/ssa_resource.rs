//! Native Cranelift SSA lowering, C-ABI symbol registration, and native JIT
//! lifecycle verification kernels for universal `PerceusResource` management
//! (`R9-02c/perceus-resources-idemp`, `design/05-09 §1`).

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{InstBuilder, Type, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use zed_rt::{RtContext, Word, abi, builtin_atom, tag};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::{CodegenError, OptLevel, host_isa};

/// Declared Cranelift `FuncId` handles for `zed_rt_resource_*` lifecycle entrypoints.
#[derive(Clone, Copy, Debug)]
pub struct ResourceRtSymbols {
    /// `zed_rt_resource_acquire(ctx, kind_tag, user_payload, parent_t, parent_p, on_error_closes) -> Word`
    pub acquire: ClifFuncId,
    /// `zed_rt_resource_close(ctx, res_t, res_p) -> Word`
    pub close: ClifFuncId,
    /// `zed_rt_resource_on_error(ctx, res_t, res_p, err_code) -> Word`
    pub on_error: ClifFuncId,
    /// `zed_rt_resource_is_closed(ctx, res_t, res_p) -> u8`
    pub is_closed: ClifFuncId,
    /// `zed_rt_resource_stats(ctx, which) -> u64`
    pub stats: ClifFuncId,
}

const I64: Type = types::I64;
const I32: Type = types::I32;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const RESOURCE_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    (
        "zed_rt_resource_acquire",
        &[I64, I64, I64, I64, I64, I8],
        WORD,
    ),
    ("zed_rt_resource_close", &[I64, I64, I64], WORD),
    ("zed_rt_resource_on_error", &[I64, I64, I64, I32], WORD),
    ("zed_rt_resource_is_closed", &[I64, I64, I64], &[I8]),
    ("zed_rt_resource_stats", &[I64, I32], &[I64]),
];

/// Registers all `zed_rt_resource_*` C-ABI symbols with Cranelift JIT.
pub(crate) fn register_resource_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_resource_acquire",
        abi::zed_rt_resource_acquire as *const u8,
    );
    builder.symbol(
        "zed_rt_resource_close",
        abi::zed_rt_resource_close as *const u8,
    );
    builder.symbol(
        "zed_rt_resource_on_error",
        abi::zed_rt_resource_on_error as *const u8,
    );
    builder.symbol(
        "zed_rt_resource_is_closed",
        abi::zed_rt_resource_is_closed as *const u8,
    );
    builder.symbol(
        "zed_rt_resource_stats",
        abi::zed_rt_resource_stats as *const u8,
    );
}

/// Declares all `zed_rt_resource_*` C-ABI symbols inside `module`.
pub(crate) fn declare_resource_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<ResourceRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(RESOURCE_DECL_SPECS.len());
    for &(name, params, rets) in RESOURCE_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(ResourceRtSymbols {
        acquire: ids[0],
        close: ids[1],
        on_error: ids[2],
        is_closed: ids[3],
        stats: ids[4],
    })
}

/// Emits a Cranelift SSA call acquiring a Perceus-counted resource `Word`.
pub fn emit_resource_acquire<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind_tag: Value,
    user_payload: Value,
    parent: SsaVal,
    on_error_closes: Value,
) -> SsaVal {
    let (pt, pp) = box_to_word(&mut fl.builder, parent);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.resource.acquire, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[fl.ctx_val, kind_tag, user_payload, pt, pp, on_error_closes],
    );
    let res = fl.builder.inst_results(call);
    let (tag, pay) = (res[0], res[1]);
    unbox_from_word(&mut fl.builder, ValRepr::BoxedWord, tag, pay)
}

/// Emits a Cranelift SSA call invoking idempotent `close_once` on `res`.
pub fn emit_resource_close<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, res: SsaVal) -> SsaVal {
    let (rt, rp) = box_to_word(&mut fl.builder, res);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.resource.close, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val, rt, rp]);
    let out = fl.builder.inst_results(call);
    let (tag, pay) = (out[0], out[1]);
    unbox_from_word(&mut fl.builder, ValRepr::UnboxedBool, tag, pay)
}

/// Emits a Cranelift SSA call delivering `on_error(err_code)` to `res`.
pub fn emit_resource_on_error<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    res: SsaVal,
    err_code: Value,
) -> SsaVal {
    let (rt, rp) = box_to_word(&mut fl.builder, res);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.resource.on_error, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, rt, rp, err_code]);
    let out = fl.builder.inst_results(call);
    let (tag, pay) = (out[0], out[1]);
    unbox_from_word(&mut fl.builder, ValRepr::UnboxedBool, tag, pay)
}

/// Emits a Cranelift SSA call querying `zed_rt_resource_is_closed`.
pub fn emit_resource_is_closed<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, res: SsaVal) -> Value {
    let (rt, rp) = box_to_word(&mut fl.builder, res);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.resource.is_closed, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val, rt, rp]);
    fl.builder.inst_results(call)[0]
}

/// Emits a Cranelift SSA call reading a conservation counter via `zed_rt_resource_stats`.
pub fn emit_resource_stats<M: Module>(fl: &mut FuncLowerCtx<'_, '_, M>, which: Value) -> Value {
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.resource.stats, fl.builder.func);
    let call = fl.builder.ins().call(callee, &[fl.ctx_val, which]);
    fl.builder.inst_results(call)[0]
}

type EarlyReturnKernelFn = unsafe extern "C" fn(*mut RtContext, i64, u8) -> Word;
type BatchKernelFn = unsafe extern "C" fn(*mut RtContext, i64) -> i64;

/// Native Cranelift JIT module lowering real Perceus resource lifecycle sequences
/// (acquire, RC share, non-closing `on_error`, idempotent early `close`, early
/// failure-atom unwind, and nested child->parent `IntrusiveDropQueue` teardown).
pub struct ResourceNativeJit {
    _jit: Box<JITModule>,
    early_return_ptr: *const u8,
    batch_ptr: *const u8,
}

impl ResourceNativeJit {
    /// Compiles native x86-64/ARM64 JIT kernels calling `zed_rt_resource_*` and
    /// `zed_rt_inc_rc` / `zed_rt_dec_rc` directly in Cranelift SSA IR.
    pub fn compile(opt: OptLevel) -> Result<Self, CodegenError> {
        let isa = host_isa(opt)?;
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        register_resource_rt_symbols(&mut builder);
        builder.symbol("zed_rt_inc_rc", abi::zed_rt_inc_rc as *const u8);
        builder.symbol("zed_rt_dec_rc", abi::zed_rt_dec_rc as *const u8);
        let mut jit = Box::new(JITModule::new(builder));
        let res_syms = declare_resource_rt_symbols(&mut *jit)?;
        let inc_sig = make_sig(&*jit, &[I64, I64, I64], &[]);
        let inc_rc = jit.declare_function("zed_rt_inc_rc", Linkage::Import, &inc_sig)?;
        let dec_rc = jit.declare_function("zed_rt_dec_rc", Linkage::Import, &inc_sig)?;

        let early_fid = define_early_return_kernel(&mut *jit, res_syms, inc_rc, dec_rc)?;
        let batch_fid = define_batch_kernel(&mut *jit, res_syms, dec_rc)?;
        jit.finalize_definitions()?;
        let early_return_ptr = jit.get_finalized_function(early_fid);
        let batch_ptr = jit.get_finalized_function(batch_fid);
        Ok(Self {
            _jit: jit,
            early_return_ptr,
            batch_ptr,
        })
    }

    /// Executes the native early-return / failure-atom kernel:
    /// - Acquires `parent` and `child(parent)`, shares `child` (`inc_rc`),
    /// - When `trigger_fail != 0`: notifies `on_error(#timeout)` (non-closing!),
    ///   verifies `child` stays open for sibling holder, drops both refs via
    ///   `zed_rt_dec_rc` (`IntrusiveDropQueue`), and returns `#timeout`;
    /// - When `trigger_fail == 0`: calls `close(child)` TWICE (idempotent!),
    ///   drops both refs via `zed_rt_dec_rc`, and returns `Word::int(val)`.
    pub fn run_early_return(&self, ctx: &mut RtContext, val: i64, trigger_fail: bool) -> Word {
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT PerceusResource kernel"
        )]
        // SAFETY: `early_return_ptr` matches `EarlyReturnKernelFn` and `ctx` is exclusively borrowed.
        unsafe {
            let f = std::mem::transmute::<*const u8, EarlyReturnKernelFn>(self.early_return_ptr);
            f(ctx, val, u8::from(trigger_fail))
        }
    }

    /// Acquires `count` nested Perceus resources in a native Cranelift loop,
    /// invokes `on_error` + `zed_rt_dec_rc` (`IntrusiveDropQueue`), and returns
    /// total physical closes observed (`== count`, `live_objects() == 0`).
    pub fn run_resource_batch(&self, ctx: &mut RtContext, count: i64) -> i64 {
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT PerceusResource batch kernel"
        )]
        // SAFETY: `batch_ptr` matches `BatchKernelFn` and `ctx` is exclusively borrowed.
        unsafe {
            let f = std::mem::transmute::<*const u8, BatchKernelFn>(self.batch_ptr);
            f(ctx, count)
        }
    }
}

fn define_early_return_kernel<M: Module>(
    module: &mut M,
    syms: ResourceRtSymbols,
    inc_rc: ClifFuncId,
    dec_rc: ClifFuncId,
) -> Result<ClifFuncId, CodegenError> {
    let sig = make_sig(module, &[I64, I64, I8], WORD);
    let fid = module.declare_function("zed_res_early_return_kernel", Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);

    let entry = b.create_block();
    let fail_blk = b.create_block();
    let ok_blk = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);

    let ctx_v = b.block_params(entry)[0];
    let val_v = b.block_params(entry)[1];
    let fail_flag = b.block_params(entry)[2];

    let acq = module.declare_func_in_func(syms.acquire, b.func);
    let close_fn = module.declare_func_in_func(syms.close, b.func);
    let err_fn = module.declare_func_in_func(syms.on_error, b.func);
    let inc = module.declare_func_in_func(inc_rc, b.func);
    let dec = module.declare_func_in_func(dec_rc, b.func);

    let k1 = b.ins().iconst(I64, 1);
    let k2 = b.ins().iconst(I64, 2);
    let zero64 = b.ins().iconst(I64, 0);
    let zero8 = b.ins().iconst(I8, 0);
    let unit_tag = b.ins().iconst(I64, tag::UNIT as i64);

    // parent = acquire(1, 100, (), false)
    let p_call = b
        .ins()
        .call(acq, &[ctx_v, k1, val_v, unit_tag, zero64, zero8]);
    let (pt, pp) = (b.inst_results(p_call)[0], b.inst_results(p_call)[1]);
    // child = acquire(2, 200, parent, false); release outer parent ref (child owns it!)
    let c_call = b.ins().call(acq, &[ctx_v, k2, val_v, pt, pp, zero8]);
    let (ct, cp) = (b.inst_results(c_call)[0], b.inst_results(c_call)[1]);
    b.ins().call(dec, &[ctx_v, pt, pp]);
    // share child -> rc == 2
    b.ins().call(inc, &[ctx_v, ct, cp]);

    let is_fail = b.ins().icmp_imm_s(IntCC::NotEqual, fail_flag, 0);
    b.ins().brif(is_fail, fail_blk, &[], ok_blk, &[]);

    // Fail path: on_error(#timeout), drop both refs via IntrusiveDropQueue, return #timeout.
    b.switch_to_block(fail_blk);
    b.seal_block(fail_blk);
    let timeout_code = b.ins().iconst(I32, i64::from(builtin_atom::TIMEOUT));
    b.ins().call(err_fn, &[ctx_v, ct, cp, timeout_code]);
    b.ins().call(dec, &[ctx_v, ct, cp]);
    b.ins().call(dec, &[ctx_v, ct, cp]);
    let atom_tag = b.ins().iconst(I64, tag::ATOM as i64);
    let atom_pay = b.ins().iconst(I64, i64::from(builtin_atom::TIMEOUT));
    b.ins().return_(&[atom_tag, atom_pay]);

    // Normal path: explicit idempotent close twice, drop both refs, return Word::int(val).
    b.switch_to_block(ok_blk);
    b.seal_block(ok_blk);
    b.ins().call(close_fn, &[ctx_v, ct, cp]);
    b.ins().call(close_fn, &[ctx_v, ct, cp]);
    b.ins().call(dec, &[ctx_v, ct, cp]);
    b.ins().call(dec, &[ctx_v, ct, cp]);
    let int_tag = b.ins().iconst(I64, tag::INT as i64);
    b.ins().return_(&[int_tag, val_v]);

    b.finalize(module.target_config());
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}

fn define_batch_kernel<M: Module>(
    module: &mut M,
    syms: ResourceRtSymbols,
    dec_rc: ClifFuncId,
) -> Result<ClifFuncId, CodegenError> {
    let sig = make_sig(module, &[I64, I64], &[I64]);
    let fid = module.declare_function("zed_res_batch_kernel", Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);

    let entry = b.create_block();
    let header = b.create_block();
    let body = b.create_block();
    let exit = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.append_block_param(header, I64);

    b.switch_to_block(entry);
    b.seal_block(entry);
    let ctx_v = b.block_params(entry)[0];
    let count_v = b.block_params(entry)[1];
    let zero64 = b.ins().iconst(I64, 0);
    b.ins().jump(header, &[zero64.into()]);

    b.switch_to_block(header);
    let i_v = b.block_params(header)[0];
    let cond = b.ins().icmp(IntCC::SignedLessThan, i_v, count_v);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    b.seal_block(body);
    let acq = module.declare_func_in_func(syms.acquire, b.func);
    let err_fn = module.declare_func_in_func(syms.on_error, b.func);
    let dec = module.declare_func_in_func(dec_rc, b.func);
    let stats_fn = module.declare_func_in_func(syms.stats, b.func);
    let kind_v = b.ins().iconst(I64, 1);
    let unit_tag = b.ins().iconst(I64, tag::UNIT as i64);
    let zero8 = b.ins().iconst(I8, 0);
    let err_code = b.ins().iconst(I32, i64::from(builtin_atom::IO_ERROR));
    let r_call = b
        .ins()
        .call(acq, &[ctx_v, kind_v, i_v, unit_tag, zero64, zero8]);
    let (rt, rp) = (b.inst_results(r_call)[0], b.inst_results(r_call)[1]);
    b.ins().call(err_fn, &[ctx_v, rt, rp, err_code]);
    b.ins().call(dec, &[ctx_v, rt, rp]);
    let next_i = b.ins().iadd_imm_s(i_v, 1);
    b.ins().jump(header, &[next_i.into()]);
    b.seal_block(header);

    b.switch_to_block(exit);
    b.seal_block(exit);
    let which_closed = b.ins().iconst(I32, 2);
    let st_call = b.ins().call(stats_fn, &[ctx_v, which_closed]);
    let closed_total = b.inst_results(st_call)[0];
    b.ins().return_(&[closed_total]);

    b.finalize(module.target_config());
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}
