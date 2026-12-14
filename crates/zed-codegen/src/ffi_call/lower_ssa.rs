//! Native Cranelift JIT & AOT SSA lowering for `@foreign("lib", "sym", ...)`
//! direct and process-isolated (`isolate: true`) import stubs
//! (`R7-03a/foreign-call`, `R7-03a/proc-isolate`, `design/05-06 §§1, 3, 7, 8`).

#![forbid(unsafe_code)]

use std::path::Path;

use cranelift_codegen::ir::{InstBuilder, MachMemFlags, StackSlotData, StackSlotKind, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::JITBuilder;
use cranelift_module::{DataDescription, Linkage, Module};
use zed_rt::abi;
use zed_zir::{ZirFfiPrim, ZirForeignImport};

use crate::CodegenError;
use crate::abi_map::{SsaVal, ValRepr, box_to_word, convert_repr, make_sig};
use crate::c_abi::{CAbiTarget, CFnPtrSig, CPrim, CTypeArena, CTypeId, LayoutCache};
use crate::ffi_call::{
    CallDispatchKind, ForeignCallLoweringPlan, ForeignExecutionModel, ForeignImportDecl,
    ForeignParamMarshaling, ForeignReturnMarshaling, lower_foreign_call,
};
use crate::ssa_entry::{FuncMeta, func_specialized_sig};
use crate::ssa_lower::LowerModuleCtx;

/// Registers the `zed_rt_ffi_call_{direct,isolated}` C-ABI entrypoints in `builder`.
pub(crate) fn register_ffi_rt_symbols(builder: &mut JITBuilder) {
    builder.symbol(
        "zed_rt_ffi_call_direct",
        abi::zed_rt_ffi_call_direct as *const u8,
    );
    builder.symbol(
        "zed_rt_ffi_call_isolated",
        abi::zed_rt_ffi_call_isolated as *const u8,
    );
}

/// Encodes `imp` into the deterministic binary `ZFFI` wire descriptor decoded by
/// [`zed_rt::decode_ffi_desc`].
pub fn encode_ffi_desc(imp: &ZirForeignImport) -> Result<Vec<u8>, CodegenError> {
    let arity = u8::try_from(imp.params.len()).map_err(|_| {
        CodegenError::Backend(format!(
            "@foreign `{}` parameter count {} exceeds u8 limit",
            imp.symbol,
            imp.params.len()
        ))
    })?;
    let mut flags = 0u8;
    if imp.isolated {
        flags |= 1;
    }
    if imp.ret_must_consume {
        flags |= 2;
    }
    if imp.commutes_all {
        flags |= 4;
    }
    if imp.ret_refinement.is_some() {
        flags |= 8;
    }
    let mut out = Vec::with_capacity(88 + imp.library.len() + imp.symbol.len());
    out.extend_from_slice(b"ZFFI");
    out.push(flags);
    out.push(imp.ret.tag());
    out.push(arity);
    out.push(0);
    out.extend_from_slice(&imp.lost_atom.to_le_bytes());
    out.extend_from_slice(&imp.signal_atom.to_le_bytes());
    out.extend_from_slice(&imp.exit_atom.to_le_bytes());
    out.extend_from_slice(&imp.none_atom.to_le_bytes());
    for &p in &imp.params {
        out.push(p.tag());
    }
    for i in 0..imp.params.len() {
        let consumes = imp.param_consumes.get(i).copied().unwrap_or(false);
        out.push(u8::from(consumes));
    }
    push_u16_str(&mut out, &imp.library)?;
    push_u16_str(&mut out, &imp.symbol)?;
    push_u16_str(&mut out, imp.release_symbol.as_deref().unwrap_or(""))?;
    if let Some(rr) = imp.ret_refinement {
        let mut rflags = 0u8;
        if rr.min.is_some() {
            rflags |= 1;
        }
        if rr.max.is_some() {
            rflags |= 2;
        }
        if rr.non_empty {
            rflags |= 4;
        }
        out.push(rflags);
        out.extend_from_slice(&rr.min.unwrap_or(0).to_le_bytes());
        out.extend_from_slice(&rr.max.unwrap_or(0).to_le_bytes());
        out.extend_from_slice(&rr.fail_atom.to_le_bytes());
    }
    Ok(out)
}

fn push_u16_str(out: &mut Vec<u8>, s: &str) -> Result<(), CodegenError> {
    let len = u16::try_from(s.len()).map_err(|_| {
        CodegenError::Backend(format!(
            "@foreign descriptor string exceeds 65535 bytes: `{s}`"
        ))
    })?;
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(s.as_bytes());
    Ok(())
}

/// Validates and lowers `imp` through [`lower_foreign_call`] to produce a
/// certified psABI [`ForeignCallLoweringPlan`].
pub fn plan_foreign_import(
    imp: &ZirForeignImport,
) -> Result<ForeignCallLoweringPlan, CodegenError> {
    let mut arena = CTypeArena::new();
    let target = host_c_abi_target();
    let mut cache = LayoutCache::new(target, crate::c_abi::AbiStandard::C11);
    let opaque_h = arena.opaque("ZedOpaqueHandle");
    let void_t = arena.prim(CPrim::Void);

    let c_params: Vec<CTypeId> = imp
        .params
        .iter()
        .map(|&p| map_zir_prim_to_c(&mut arena, p, void_t, opaque_h))
        .collect();
    let c_ret = map_zir_prim_to_c(&mut arena, imp.ret, void_t, opaque_h);
    let decl = ForeignImportDecl {
        library: sanitize_logical_lib_name(&imp.library),
        symbol: imp.symbol.clone(),
        sig: CFnPtrSig {
            params: c_params,
            ret: c_ret,
            variadic: false,
        },
        execution: if imp.isolated {
            ForeignExecutionModel::IsolatedChild
        } else {
            ForeignExecutionModel::CallerThread
        },
        commutes_all: imp.commutes_all,
        param_marshaling: build_param_marshaling(imp),
        return_marshaling: build_return_marshaling(imp),
        includes_lost_atom: imp.lost_atom != u32::MAX,
        requires_fp_isolation: true,
    };
    lower_foreign_call(&arena, &mut cache, &decl)
        .map_err(|e| CodegenError::Backend(format!("@foreign call planning failed: {e}")))
}

fn build_param_marshaling(imp: &ZirForeignImport) -> Vec<ForeignParamMarshaling> {
    imp.params
        .iter()
        .enumerate()
        .map(|(idx, &p)| {
            if imp.param_consumes.get(idx).copied().unwrap_or(false) {
                ForeignParamMarshaling::ConsumesHandle {
                    unless_return_code: None,
                    is_must_consume: true,
                }
            } else {
                match p {
                    ZirFfiPrim::Ptr | ZirFfiPrim::Handle => ForeignParamMarshaling::BorrowedPtr {
                        required_align: 1,
                        nullable: false,
                    },
                    ZirFfiPrim::NullablePtr | ZirFfiPrim::NullableHandle => {
                        ForeignParamMarshaling::BorrowedPtr {
                            required_align: 1,
                            nullable: true,
                        }
                    }
                    _ => ForeignParamMarshaling::ByValue,
                }
            }
        })
        .collect()
}

fn build_return_marshaling(imp: &ZirForeignImport) -> ForeignReturnMarshaling {
    match imp.ret {
        ZirFfiPrim::Handle | ZirFfiPrim::NullableHandle => ForeignReturnMarshaling::OwnedHandle {
            release_fn: if imp.ret_must_consume {
                None
            } else {
                imp.release_symbol.clone()
            },
            must_consume_by: if imp.ret_must_consume {
                vec!["consume".to_owned()]
            } else {
                Vec::new()
            },
            on_abort: if imp.ret_must_consume {
                imp.release_symbol.clone()
            } else {
                None
            },
            keeps_param_indices: Vec::new(),
            required_align: 1,
        },
        _ => ForeignReturnMarshaling::PlainValue,
    }
}

fn sanitize_logical_lib_name(raw: &str) -> String {
    let base = Path::new(raw)
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or(raw);
    let mut out = String::with_capacity(base.len());
    for ch in base.chars() {
        if ch.is_ascii_alphanumeric() || matches!(ch, '_' | '-' | '.') {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    if out.is_empty() || !(out.as_bytes()[0].is_ascii_alphabetic() || out.as_bytes()[0] == b'_') {
        format!("lib_{out}")
    } else {
        out
    }
}

fn map_zir_prim_to_c(
    arena: &mut CTypeArena,
    prim: ZirFfiPrim,
    void_t: CTypeId,
    opaque_h: CTypeId,
) -> CTypeId {
    match prim {
        ZirFfiPrim::Void => void_t,
        ZirFfiPrim::Bool => arena.prim(CPrim::Bool),
        ZirFfiPrim::I8 => arena.prim(CPrim::I8),
        ZirFfiPrim::U8 => arena.prim(CPrim::U8),
        ZirFfiPrim::I16 => arena.prim(CPrim::I16),
        ZirFfiPrim::U16 => arena.prim(CPrim::U16),
        ZirFfiPrim::I32 => arena.prim(CPrim::I32),
        ZirFfiPrim::U32 => arena.prim(CPrim::U32),
        ZirFfiPrim::I64 => arena.prim(CPrim::I64),
        ZirFfiPrim::U64 => arena.prim(CPrim::U64),
        ZirFfiPrim::ISize => arena.prim(CPrim::SSizeT),
        ZirFfiPrim::USize => arena.prim(CPrim::SizeT),
        ZirFfiPrim::F32 => arena.prim(CPrim::F32),
        ZirFfiPrim::F64 => arena.prim(CPrim::F64),
        ZirFfiPrim::Ptr => arena.ptr(void_t, false, false),
        ZirFfiPrim::NullablePtr => arena.ptr(void_t, false, true),
        ZirFfiPrim::Handle => arena.ptr(opaque_h, false, false),
        ZirFfiPrim::NullableHandle => arena.ptr(opaque_h, false, true),
    }
}

pub(crate) fn c_abi_target_for_host(os: &str, arch: &str) -> CAbiTarget {
    match (os, arch) {
        ("windows", "x86_64") => CAbiTarget::Win64,
        (_, "aarch64") => CAbiTarget::Aarch64Aapcs64,
        (_, "wasm32") => CAbiTarget::Wasm32,
        _ => CAbiTarget::SysVAmd64,
    }
}

fn host_c_abi_target() -> CAbiTarget {
    c_abi_target_for_host(std::env::consts::OS, std::env::consts::ARCH)
}

/// Lowers `meta` as a native Cranelift `@foreign` call stub when `meta.zir_id`
/// is registered in `mctx.zir.foreign_imports`; returns `Ok(false)` otherwise.
pub(crate) fn try_define_foreign_stub<M: Module>(
    mctx: &mut LowerModuleCtx<'_, M>,
    meta: FuncMeta,
    fb_ctx: &mut FunctionBuilderContext,
) -> Result<bool, CodegenError> {
    let Some(imp) = mctx.zir.foreign_import_of(meta.zir_id).cloned() else {
        return Ok(false);
    };
    let plan = plan_foreign_import(&imp)?;
    let desc_bytes = encode_ffi_desc(&imp)?;
    let reg = crate::need(
        mctx.zir.regions.get(meta.body),
        "missing foreign stub region",
    )?;
    let param_reprs: Vec<ValRepr> = reg.params.iter().map(|&p| mctx.opt.repr(p)).collect();
    let result_reprs: Vec<ValRepr> = reg.results.iter().map(|&r| mctx.opt.repr(r)).collect();

    let rt_sym_name = match plan.dispatch {
        CallDispatchKind::IsolatedChildRpc => "zed_rt_ffi_call_isolated",
        _ => "zed_rt_ffi_call_direct",
    };
    let rt_sig = make_sig(
        mctx.clif,
        &[types::I64, types::I64, types::I64, types::I64, types::I64],
        &[types::I64, types::I64],
    );
    let rt_callee = mctx
        .clif
        .declare_function(rt_sym_name, Linkage::Import, &rt_sig)?;

    let aot_desc_did = if mctx.atoms_data.is_some() {
        let did = mctx.clif.declare_anonymous_data(false, false)?;
        let mut data_desc = DataDescription::new();
        data_desc.define(desc_bytes.clone().into_boxed_slice());
        mctx.clif.define_data(did, &data_desc)?;
        Some(did)
    } else {
        None
    };

    let sig = func_specialized_sig(mctx.zir, mctx.opt, mctx.clif, meta.body);
    let target_cfg = mctx.clif.target_config();
    let mut ctx = mctx.clif.make_context();
    ctx.func.signature = sig;
    let desc_loc = match aot_desc_did {
        Some(did) => DescLoc::Global(
            mctx.clif.declare_data_in_func(did, &mut ctx.func),
            desc_bytes.len() as i64,
        ),
        None => {
            let (p, l) = mctx.blobs.intern_bytes(&desc_bytes);
            DescLoc::Imm(p, l)
        }
    };
    let callee_ref = mctx.clif.declare_func_in_func(rt_callee, &mut ctx.func);
    emit_foreign_stub_body(
        &mut ctx,
        fb_ctx,
        target_cfg,
        &param_reprs,
        &result_reprs,
        desc_loc,
        callee_ref,
    )?;

    mctx.clif.define_function(meta.clif_id, &mut ctx)?;
    let dbg_name = mctx.func_debug_name(meta);
    mctx.record_compiled_debug(meta.clif_id, dbg_name, meta.span, &ctx);
    mctx.clif.clear_context(&mut ctx);
    Ok(true)
}

enum DescLoc {
    Global(cranelift_codegen::ir::GlobalValue, i64),
    Imm(i64, i64),
}

fn emit_foreign_stub_body(
    ctx: &mut cranelift_codegen::Context,
    fb_ctx: &mut FunctionBuilderContext,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    param_reprs: &[ValRepr],
    result_reprs: &[ValRepr],
    desc_loc: DescLoc,
    callee_ref: cranelift_codegen::ir::FuncRef,
) -> Result<(), CodegenError> {
    let mut builder = FunctionBuilder::new(&mut ctx.func, fb_ctx);
    let entry = builder.create_block();
    builder.append_block_params_for_function_params(entry);
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let raw_params = builder.block_params(entry).to_vec();
    let ctx_val = raw_params[0];

    let mut pos = 1usize;
    let mut boxed_args = Vec::with_capacity(param_reprs.len());
    for &repr in param_reprs {
        let sv = SsaVal::from_slice(repr, &raw_params, &mut pos)?;
        boxed_args.push(box_to_word(&mut builder, sv));
    }
    let (args_ptr, args_len) = spill_boxed_args(&mut builder, &boxed_args);
    let (desc_ptr, desc_len) = match desc_loc {
        DescLoc::Global(gv, len) => (
            builder.ins().symbol_value(types::I64, gv),
            builder.ins().iconst(types::I64, len),
        ),
        DescLoc::Imm(p, l) => (
            builder.ins().iconst(types::I64, p),
            builder.ins().iconst(types::I64, l),
        ),
    };
    let call = builder.ins().call(
        callee_ref,
        &[ctx_val, desc_ptr, desc_len, args_ptr, args_len],
    );
    let call_res = builder.inst_results(call).to_vec();
    let ret_word = SsaVal::Word(call_res[0], call_res[1]);
    let mut ret_raw = Vec::new();
    for (idx, &repr) in result_reprs.iter().enumerate() {
        let v = if idx == 0 { ret_word } else { SsaVal::Unit };
        convert_repr(&mut builder, v, repr).push_values(&mut ret_raw);
    }
    builder.ins().return_(&ret_raw);
    builder.finalize(target_cfg);
    Ok(())
}

fn spill_boxed_args(
    builder: &mut FunctionBuilder<'_>,
    boxed_args: &[(cranelift_codegen::ir::Value, cranelift_codegen::ir::Value)],
) -> (cranelift_codegen::ir::Value, cranelift_codegen::ir::Value) {
    if boxed_args.is_empty() {
        let z = builder.ins().iconst(types::I64, 0);
        return (z, z);
    }
    let slot_bytes = u32::try_from(boxed_args.len() * 16).unwrap_or(16);
    let ss = builder.create_sized_stack_slot(StackSlotData::new(
        StackSlotKind::ExplicitSlot,
        slot_bytes,
        3,
    ));
    let base = builder.ins().stack_addr(types::I64, ss, 0);
    let mf = MachMemFlags::trusted();
    for (idx, &(wt, wp)) in boxed_args.iter().enumerate() {
        let off = (idx * 16) as i32;
        builder.ins().store(mf, wt, base, off);
        builder.ins().store(mf, wp, base, off + 8);
    }
    (
        base,
        builder.ins().iconst(types::I64, boxed_args.len() as i64),
    )
}

#[cfg(test)]
mod host_abi_tests {
    use super::*;

    #[test]
    fn maps_all_seven_targets_including_windows_aarch64() {
        assert_eq!(
            c_abi_target_for_host("linux", "x86_64"),
            CAbiTarget::SysVAmd64
        );
        assert_eq!(
            c_abi_target_for_host("macos", "x86_64"),
            CAbiTarget::SysVAmd64
        );
        assert_eq!(
            c_abi_target_for_host("linux", "aarch64"),
            CAbiTarget::Aarch64Aapcs64
        );
        assert_eq!(
            c_abi_target_for_host("macos", "aarch64"),
            CAbiTarget::Aarch64Aapcs64
        );
        assert_eq!(
            c_abi_target_for_host("windows", "x86_64"),
            CAbiTarget::Win64
        );
        assert_eq!(
            c_abi_target_for_host("windows", "aarch64"),
            CAbiTarget::Aarch64Aapcs64
        );
        assert_eq!(c_abi_target_for_host("wasi", "wasm32"), CAbiTarget::Wasm32);
    }

    #[test]
    fn encode_ffi_desc_serializes_return_range_bounds() {
        let imp = ZirForeignImport {
            func: zed_zir::FuncId(0),
            library: "libm".to_owned(),
            symbol: "ranged".to_owned(),
            isolated: false,
            commutes_all: false,
            params: vec![ZirFfiPrim::I64],
            param_consumes: vec![false],
            ret: ZirFfiPrim::I64,
            ret_must_consume: false,
            release_symbol: None,
            lost_atom: u32::MAX,
            signal_atom: u32::MAX,
            exit_atom: u32::MAX,
            none_atom: u32::MAX,
            ret_refinement: Some(zed_zir::ZirFfiRetRefinement {
                min: Some(0),
                max: Some(100),
                non_empty: true,
                fail_atom: 7,
            }),
        };
        let bytes = encode_ffi_desc(&imp).expect("encode ranged desc");
        assert!(bytes.len() > 24);
        let mut imp_none = imp;
        imp_none.ret_refinement = Some(zed_zir::ZirFfiRetRefinement {
            min: None,
            max: None,
            non_empty: false,
            fail_atom: 7,
        });
        let bytes2 = encode_ffi_desc(&imp_none).expect("encode empty range desc");
        assert_eq!(bytes2.len(), bytes.len());
        imp_none.isolated = true;
        imp_none.commutes_all = true;
        imp_none.ret_must_consume = true;
        imp_none.param_consumes = vec![true];
        imp_none.release_symbol = Some("free_handle".to_owned());
        imp_none.ret_refinement = None;
        let bytes3 = encode_ffi_desc(&imp_none).expect("encode flags desc");
        assert!(bytes3.len() > 20);
    }
}
