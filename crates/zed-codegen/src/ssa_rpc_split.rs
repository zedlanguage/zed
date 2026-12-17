//! Native Cranelift SSA lowering, C-ABI symbol registration, and native JIT/AOT
//! client-stub compilation for auto-split RPC (`R7-03b/rpc-split`, Corpus `#30`).

use cranelift_codegen::ir::{InstBuilder, Type, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{FuncId as ClifFuncId, Linkage, Module, default_libcall_names};
use zed_rt::{OwnedWord, RtContext, RtError, Word, abi};

use crate::abi_map::{SsaVal, ValRepr, box_to_word, make_sig, unbox_from_word};
use crate::ssa_lower::FuncLowerCtx;
use crate::{CodegenError, OptLevel, host_isa};

/// Declared Cranelift `FuncId` handles for `zed_rt_rpc_*` wire & transport entrypoints.
#[derive(Clone, Copy, Debug)]
pub struct RpcSplitRtSymbols {
    /// `zed_rt_rpc_frame_encode(ctx, kind, nonce, dt, dp, rt, rp, pt, pp) -> Word`
    pub frame_encode: ClifFuncId,
    /// `zed_rt_rpc_frame_decode(ctx, kind, dt, dp, rt, rp, last_nonce, ft, fp, as_utf8) -> Word`
    pub frame_decode: ClifFuncId,
    /// `zed_rt_rpc_call(ctx, rt, rp, dt, dp, pt, pp, as_utf8) -> Word`
    pub rpc_call: ClifFuncId,
}

const I64: Type = types::I64;
const I8: Type = types::I8;
const WORD: &[Type] = &[I64, I64];

const RPC_DECL_SPECS: &[(&str, &[Type], &[Type])] = &[
    (
        "zed_rt_rpc_frame_encode",
        &[I64, I8, I64, I64, I64, I64, I64, I64, I64],
        WORD,
    ),
    (
        "zed_rt_rpc_frame_decode",
        &[I64, I8, I64, I64, I64, I64, I64, I64, I64, I8],
        WORD,
    ),
    (
        "zed_rt_rpc_call",
        &[I64, I64, I64, I64, I64, I64, I64, I8],
        WORD,
    ),
];

/// Registers all `zed_rt_rpc_*` C-ABI symbols with Cranelift JIT.
pub(crate) fn register_rpc_split_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_rpc_frame_encode",
        abi::zed_rt_rpc_frame_encode as *const u8,
    );
    builder.symbol(
        "zed_rt_rpc_frame_decode",
        abi::zed_rt_rpc_frame_decode as *const u8,
    );
    builder.symbol("zed_rt_rpc_call", abi::zed_rt_rpc_call as *const u8);
}

/// Declares all `zed_rt_rpc_*` C-ABI symbols inside `module`.
pub(crate) fn declare_rpc_split_rt_symbols<M: Module>(
    module: &mut M,
) -> Result<RpcSplitRtSymbols, CodegenError> {
    let mut ids = Vec::with_capacity(RPC_DECL_SPECS.len());
    for &(name, params, rets) in RPC_DECL_SPECS {
        let sig = make_sig(module, params, rets);
        ids.push(module.declare_function(name, Linkage::Import, &sig)?);
    }
    Ok(RpcSplitRtSymbols {
        frame_encode: ids[0],
        frame_decode: ids[1],
        rpc_call: ids[2],
    })
}

/// Emits a Cranelift SSA call to `zed_rt_rpc_frame_encode`, returning an owned
/// `BytesBuf` `SsaVal`.
pub fn emit_rpc_frame_encode<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    kind: Value,
    nonce: Value,
    digest: SsaVal,
    route: SsaVal,
    payload: SsaVal,
) -> SsaVal {
    let (dt, dp) = box_to_word(&mut fl.builder, digest);
    let (rt, rp) = box_to_word(&mut fl.builder, route);
    let (pt, pp) = box_to_word(&mut fl.builder, payload);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.rpc_split.frame_encode, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, kind, nonce, dt, dp, rt, rp, pt, pp]);
    let res = fl.builder.inst_results(call);
    let (tag, pay) = (res[0], res[1]);
    unbox_from_word(&mut fl.builder, ValRepr::BoxedWord, tag, pay)
}

/// Emits a Cranelift SSA call to `zed_rt_rpc_frame_decode`, returning an owned
/// payload `SsaVal` (UTF-8 rope when `as_utf8 != 0`, else `BytesBuf`).
pub fn emit_rpc_frame_decode<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    expected_kind: Value,
    expected_digest: SsaVal,
    expected_route: SsaVal,
    last_nonce: Value,
    frame: SsaVal,
    as_utf8: Value,
) -> SsaVal {
    let (dt, dp) = box_to_word(&mut fl.builder, expected_digest);
    let (rt, rp) = box_to_word(&mut fl.builder, expected_route);
    let (ft, fp) = box_to_word(&mut fl.builder, frame);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.rpc_split.frame_decode, fl.builder.func);
    let call = fl.builder.ins().call(
        callee,
        &[
            fl.ctx_val,
            expected_kind,
            dt,
            dp,
            rt,
            rp,
            last_nonce,
            ft,
            fp,
            as_utf8,
        ],
    );
    let res = fl.builder.inst_results(call);
    let (tag, pay) = (res[0], res[1]);
    unbox_from_word(&mut fl.builder, ValRepr::BoxedWord, tag, pay)
}

/// Emits a Cranelift SSA call to `zed_rt_rpc_call`, dispatching a full `ZRPC` v2
/// wire round-trip over `ctx`'s attached loopback TCP or deterministic pipe client.
pub fn emit_rpc_call<M: Module>(
    fl: &mut FuncLowerCtx<'_, '_, M>,
    route: SsaVal,
    digest: SsaVal,
    payload: SsaVal,
    as_utf8: Value,
) -> SsaVal {
    let (rt, rp) = box_to_word(&mut fl.builder, route);
    let (dt, dp) = box_to_word(&mut fl.builder, digest);
    let (pt, pp) = box_to_word(&mut fl.builder, payload);
    let callee = fl
        .mctx
        .clif
        .declare_func_in_func(fl.mctx.rt.rpc_split.rpc_call, fl.builder.func);
    let call = fl
        .builder
        .ins()
        .call(callee, &[fl.ctx_val, rt, rp, dt, dp, pt, pp, as_utf8]);
    let res = fl.builder.inst_results(call);
    let (tag, pay) = (res[0], res[1]);
    unbox_from_word(&mut fl.builder, ValRepr::BoxedWord, tag, pay)
}

type NativeRpcCallFn =
    unsafe extern "C" fn(*mut RtContext, u64, u64, u64, u64, u64, u64, u8) -> Word;
type NativeRpcEncodeFn =
    unsafe extern "C" fn(*mut RtContext, u8, u64, u64, u64, u64, u64, u64, u64) -> Word;
type NativeRpcDecodeFn =
    unsafe extern "C" fn(*mut RtContext, u8, u64, u64, u64, u64, u64, u64, u64, u8) -> Word;

/// Compiled native Cranelift x86-64/ARM64 JIT client stub invoking `zed_rt_rpc_*`
/// C-ABI entrypoints directly from generated machine code.
pub struct RpcNativeClientJit {
    _jit: Box<JITModule>,
    call_ptr: *const u8,
    encode_ptr: *const u8,
    decode_ptr: *const u8,
}

pub(crate) fn map_rpc_rt_err(err: RtError) -> CodegenError {
    CodegenError::Runtime(err.to_string())
}

fn verify_rpc_words_owned(ctx: &RtContext, words: [&OwnedWord; 3]) -> Result<(), CodegenError> {
    for ow in words {
        if !ctx.heap.owns_word(ow) {
            return Err(CodegenError::Runtime(
                "RPC OwnedWord argument does not belong to this RtHeap".to_owned(),
            ));
        }
    }
    Ok(())
}

impl RpcNativeClientJit {
    /// Compiles native Cranelift JIT stubs for RPC frame encode, decode, and
    /// full client->wire->server->wire->client round-trip calls.
    pub fn compile(opt: OptLevel) -> Result<Self, CodegenError> {
        let isa = host_isa(opt)?;
        let mut builder = JITBuilder::with_isa(isa, default_libcall_names());
        register_rpc_split_rt_symbols(&mut builder);
        let mut jit = Box::new(JITModule::new(builder));
        let syms = declare_rpc_split_rt_symbols(&mut *jit)?;

        let call_fid = define_forwarder(
            &mut *jit,
            "zed_rpc_client_call_stub",
            &[I64, I64, I64, I64, I64, I64, I64, I8],
            syms.rpc_call,
        )?;
        let enc_fid = define_forwarder(
            &mut *jit,
            "zed_rpc_frame_encode_stub",
            &[I64, I8, I64, I64, I64, I64, I64, I64, I64],
            syms.frame_encode,
        )?;
        let dec_fid = define_forwarder(
            &mut *jit,
            "zed_rpc_frame_decode_stub",
            &[I64, I8, I64, I64, I64, I64, I64, I64, I64, I8],
            syms.frame_decode,
        )?;

        jit.finalize_definitions()?;
        let call_ptr = jit.get_finalized_function(call_fid);
        let encode_ptr = jit.get_finalized_function(enc_fid);
        let decode_ptr = jit.get_finalized_function(dec_fid);
        Ok(Self {
            _jit: jit,
            call_ptr,
            encode_ptr,
            decode_ptr,
        })
    }

    /// Invokes the compiled native client stub over `ctx`'s attached RPC transport,
    /// returning an owned heap-bound [`OwnedWord`] (UTF-8 rope or failure atom).
    pub fn call_rpc_owned(
        &self,
        ctx: &mut RtContext,
        route: &OwnedWord,
        digest: &OwnedWord,
        payload: &OwnedWord,
        as_utf8: bool,
    ) -> Result<OwnedWord, CodegenError> {
        verify_rpc_words_owned(ctx, [route, digest, payload])?;
        let (rt, rp) = (route.tag(), route.payload_bits());
        let (dt, dp) = (digest.tag(), digest.payload_bits());
        let (pt, pp) = (payload.tag(), payload.payload_bits());
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT RPC client stub with validated RtContext and live OwnedWords"
        )]
        // SAFETY: `call_ptr` was finalized by `self._jit` with exact `NativeRpcCallFn`
        // signature, and `route`, `digest`, `payload` are live owned words in `ctx.heap`.
        let word = unsafe {
            let f = std::mem::transmute::<*const u8, NativeRpcCallFn>(self.call_ptr);
            f(ctx, rt, rp, dt, dp, pt, pp, u8::from(as_utf8))
        };
        #[expect(
            unsafe_code,
            reason = "adopting freshly owned Word returned by zed_rt_rpc_call into OwnedWord"
        )]
        // SAFETY: `zed_rt_rpc_call` returns a newly owned Word belonging to `ctx.heap`.
        unsafe { OwnedWord::from_raw_word(&ctx.heap, word) }.map_err(map_rpc_rt_err)
    }

    /// Invokes the compiled native frame-encode stub, returning an owned `BytesBuf`.
    pub fn encode_frame_owned(
        &self,
        ctx: &mut RtContext,
        kind: u8,
        nonce: u64,
        digest: &OwnedWord,
        route: &OwnedWord,
        payload: &OwnedWord,
    ) -> Result<OwnedWord, CodegenError> {
        verify_rpc_words_owned(ctx, [digest, route, payload])?;
        let (dt, dp) = (digest.tag(), digest.payload_bits());
        let (rt, rp) = (route.tag(), route.payload_bits());
        let (pt, pp) = (payload.tag(), payload.payload_bits());
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT RPC frame-encode stub"
        )]
        // SAFETY: `encode_ptr` matches `NativeRpcEncodeFn`; inputs are live owned words.
        let word = unsafe {
            let f = std::mem::transmute::<*const u8, NativeRpcEncodeFn>(self.encode_ptr);
            f(ctx, kind, nonce, dt, dp, rt, rp, pt, pp)
        };
        #[expect(
            unsafe_code,
            reason = "adopting owned BytesBuf Word returned by zed_rt_rpc_frame_encode"
        )]
        // SAFETY: `zed_rt_rpc_frame_encode` returns a newly owned Word in `ctx.heap`.
        unsafe { OwnedWord::from_raw_word(&ctx.heap, word) }.map_err(map_rpc_rt_err)
    }

    /// Invokes the compiled native frame-decode stub, returning the verified payload.
    pub fn decode_frame_owned(
        &self,
        ctx: &mut RtContext,
        spec: RpcDecodeSpec,
        expected_digest: &OwnedWord,
        expected_route: &OwnedWord,
        frame: &OwnedWord,
    ) -> Result<OwnedWord, CodegenError> {
        verify_rpc_words_owned(ctx, [expected_digest, expected_route, frame])?;
        let (dt, dp) = (expected_digest.tag(), expected_digest.payload_bits());
        let (rt, rp) = (expected_route.tag(), expected_route.payload_bits());
        let (ft, fp) = (frame.tag(), frame.payload_bits());
        #[expect(
            unsafe_code,
            reason = "invoking finalized Cranelift JIT RPC frame-decode stub"
        )]
        // SAFETY: `decode_ptr` matches `NativeRpcDecodeFn`; inputs are live owned words.
        let word = unsafe {
            let f = std::mem::transmute::<*const u8, NativeRpcDecodeFn>(self.decode_ptr);
            f(
                ctx,
                spec.expected_kind,
                dt,
                dp,
                rt,
                rp,
                spec.last_nonce,
                ft,
                fp,
                u8::from(spec.as_utf8),
            )
        };
        #[expect(
            unsafe_code,
            reason = "adopting owned payload Word returned by zed_rt_rpc_frame_decode"
        )]
        // SAFETY: `zed_rt_rpc_frame_decode` returns a newly owned Word in `ctx.heap`.
        unsafe { OwnedWord::from_raw_word(&ctx.heap, word) }.map_err(map_rpc_rt_err)
    }
}

/// Scalar validation parameters for [`RpcNativeClientJit::decode_frame_owned`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RpcDecodeSpec {
    /// Expected `ZRPC` v2 frame direction tag (`1` = Request, `2` = Response, `3` = Error).
    pub expected_kind: u8,
    /// Strict lower bound on accepted session nonces (`nonce > last_nonce`).
    pub last_nonce: u64,
    /// When `true`, decodes payload as a UTF-8 rope; otherwise returns `BytesBuf`.
    pub as_utf8: bool,
}

fn define_forwarder<M: Module>(
    module: &mut M,
    export_name: &str,
    params: &[Type],
    target: ClifFuncId,
) -> Result<ClifFuncId, CodegenError> {
    let sig = make_sig(module, params, WORD);
    let fid = module.declare_function(export_name, Linkage::Export, &sig)?;
    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let args: Vec<Value> = builder.block_params(entry).to_vec();
    let callee = module.declare_func_in_func(target, builder.func);
    let call = builder.ins().call(callee, &args);
    let results: Vec<Value> = builder.inst_results(call).to_vec();
    builder.ins().return_(&results);
    builder.finalize(module.target_config());
    module.define_function(fid, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(fid)
}
