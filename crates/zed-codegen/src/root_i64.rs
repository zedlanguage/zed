//! Pure `i64` [`ZirGraph`] Cranelift IR lowering (`eval_i64_jit` / `emit_object`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{AbiParam, InstBuilder, MachMemFlags, TrapCode, Value, types};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_module::{Linkage, Module};
use zed_zir::{ZirGraph, ZirOp};

use crate::CodegenError;

fn checked_i64_binop(
    builder: &mut FunctionBuilder<'_>,
    op: ZirOp,
    a: Value,
    b: Value,
) -> (Value, Value) {
    let aw = builder.ins().sextend(types::I128, a);
    let bw = builder.ins().sextend(types::I128, b);
    let wide = match op {
        ZirOp::AddI64 => builder.ins().iadd(aw, bw),
        ZirOp::SubI64 => builder.ins().isub(aw, bw),
        _ => builder.ins().imul(aw, bw),
    };
    let narrow = builder.ins().ireduce(types::I64, wide);
    let back = builder.ins().sextend(types::I128, narrow);
    let ovf = builder.ins().icmp(IntCC::NotEqual, wide, back);
    (narrow, ovf)
}

fn build_root_i64_body(
    func: &mut cranelift_codegen::ir::Function,
    target_cfg: cranelift_codegen::isa::TargetFrontendConfig,
    root: &zed_zir::ZirRegion,
    result_id: zed_zir::NodeId,
    ovf_out_param: bool,
) -> Result<(), CodegenError> {
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut builder = FunctionBuilder::new(func, &mut fb_ctx);
    let entry = builder.create_block();
    if ovf_out_param {
        builder.append_block_params_for_function_params(entry);
    }
    builder.switch_to_block(entry);
    builder.seal_block(entry);
    let ovf_ptr = ovf_out_param.then(|| builder.block_params(entry)[0]);

    let mut any_ovf = builder.ins().iconst(types::I8, 0);
    let mut values = Vec::with_capacity(root.nodes.len());
    for node in &root.nodes {
        let val = match (node.op, node.inputs.as_slice()) {
            (ZirOp::ConstI64(v), []) => builder.ins().iconst(types::I64, v),
            (ZirOp::ConstBool(b), []) => builder.ins().iconst(types::I64, i64::from(b)),
            (op @ (ZirOp::AddI64 | ZirOp::SubI64 | ZirOp::MulI64), [a, b]) => {
                let (v, ovf) =
                    checked_i64_binop(&mut builder, op, values[a.0 as usize], values[b.0 as usize]);
                any_ovf = builder.ins().bor(any_ovf, ovf);
                v
            }
            (op, _) => return Err(CodegenError::UnsupportedOp(op)),
        };
        values.push(val);
    }

    if let Some(ptr) = ovf_ptr {
        builder
            .ins()
            .store(MachMemFlags::trusted(), any_ovf, ptr, 0);
    } else {
        builder.ins().trapnz(any_ovf, TrapCode::INTEGER_OVERFLOW);
    }
    let ret_val = values[result_id.0 as usize];
    builder.ins().return_(&[ret_val]);
    builder.finalize(target_cfg);
    Ok(())
}

fn init_root_i64_sig(sig: &mut cranelift_codegen::ir::Signature, ovf_out_param: bool) {
    if ovf_out_param {
        sig.params.push(AbiParam::new(types::I64));
    }
    sig.returns.push(AbiParam::new(types::I64));
}

pub(crate) fn lower_root_i64<M: Module>(
    module: &mut M,
    graph: &ZirGraph,
    ovf_out_param: bool,
) -> Result<cranelift_module::FuncId, CodegenError> {
    let root = graph.regions.first().ok_or(CodegenError::MissingResult)?;
    graph.validate()?;
    let result_id = root.result.ok_or(CodegenError::MissingResult)?;

    let mut sig = module.make_signature();
    init_root_i64_sig(&mut sig, ovf_out_param);
    let func_id = module.declare_function("zed_root", Linkage::Export, &sig)?;

    let mut ctx = module.make_context();
    ctx.func.signature = sig;
    build_root_i64_body(
        &mut ctx.func,
        module.target_config(),
        root,
        result_id,
        ovf_out_param,
    )?;
    module.define_function(func_id, &mut ctx)?;
    module.clear_context(&mut ctx);
    Ok(func_id)
}
