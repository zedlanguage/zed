//! Unit tests covering all Wave O27 ML Cranelift IR emitters (`ml_ir`,
//! `ml_ir_attn`, `ml_ir_dense`) and bridge helpers (`ml_bridge`).

#![forbid(unsafe_code)]

use cranelift_codegen::ir::{AbiParam, InstBuilder, Signature, types};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};
use cranelift_jit::{JITBuilder, JITModule};
use cranelift_module::{Linkage, Module, default_libcall_names};

use super::super::ml_ir::{
    emit_adamw_kernel, emit_elem_f64_map_kernel, emit_pow2_i64_to_f64, emit_q4_q8_gemv_kernel,
    emit_rms_norm_kernel, emit_trunc_f64_to_i64,
};
use super::super::ml_ir_attn::{emit_exp_f64, emit_mha_attn_kernel};
use super::super::ml_ir_dense::{
    emit_flat_linear_db_kernel, emit_flat_linear_dw_kernel, emit_flat_linear_dx_kernel,
    emit_flat_linear_fwd_kernel,
};
use super::super::ml_match::ScalarF64Expr;
use super::super::ml_match_dense::DimVal;
use super::encode_dim;
use crate::{OptLevel, host_isa};

fn make_jit() -> JITModule {
    let isa = host_isa(OptLevel::Speed).expect("host_isa");
    let builder = JITBuilder::with_isa(isa, default_libcall_names());
    JITModule::new(builder)
}

#[test]
fn emit_all_ml_ir_kernels_compile_and_verify_cleanly() {
    let mut jit = make_jit();

    assert!(emit_q4_q8_gemv_kernel(&mut jit, "__t_q4q8", 15, 4, 8).is_ok());
    assert!(emit_rms_norm_kernel(&mut jit, "__t_rms").is_ok());
    assert!(emit_adamw_kernel(&mut jit, "__t_adamw").is_ok());

    // Composite ScalarF64Expr covering every variant: Input, Const, Neg, Add, Sub, Mul, Div
    let expr = ScalarF64Expr::Div(
        Box::new(ScalarF64Expr::Mul(
            Box::new(ScalarF64Expr::Add(
                Box::new(ScalarF64Expr::Input),
                Box::new(ScalarF64Expr::Const(1.5)),
            )),
            Box::new(ScalarF64Expr::Sub(
                Box::new(ScalarF64Expr::Neg(Box::new(ScalarF64Expr::Input))),
                Box::new(ScalarF64Expr::Const(0.5)),
            )),
        )),
        Box::new(ScalarF64Expr::Const(2.0)),
    );
    assert!(emit_elem_f64_map_kernel(&mut jit, "__t_elem_map", &expr).is_ok());

    assert!(emit_flat_linear_fwd_kernel(&mut jit, "__t_lin_fwd").is_ok());
    assert!(emit_flat_linear_dw_kernel(&mut jit, "__t_lin_dw").is_ok());
    assert!(emit_flat_linear_dx_kernel(&mut jit, "__t_lin_dx").is_ok());
    assert!(emit_flat_linear_db_kernel(&mut jit, "__t_lin_db").is_ok());
    assert!(emit_mha_attn_kernel(&mut jit, "__t_mha").is_ok());

    // Inline scalar helpers: emit_trunc_f64_to_i64, emit_pow2_i64_to_f64, emit_exp_f64
    let mut sig = Signature::new(CallConv::SystemV);
    sig.params.push(AbiParam::new(types::F64));
    sig.returns.push(AbiParam::new(types::F64));
    let fid = jit
        .declare_function("__t_scalar_helpers", Linkage::Local, &sig)
        .expect("declare");
    let mut ctx = jit.make_context();
    ctx.func.signature = sig;
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut ctx.func, &mut fb_ctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let x = b.block_params(entry)[0];
        let tr = emit_trunc_f64_to_i64(&mut b, x);
        let p2 = emit_pow2_i64_to_f64(&mut b, tr);
        let ex = emit_exp_f64(&mut b, p2);
        b.ins().return_(&[ex]);
        b.finalize(jit.target_config());
    }
    jit.define_function(fid, &mut ctx).expect("define scalar");
    jit.finalize_definitions().expect("finalize");

    assert_eq!(encode_dim(DimVal::Const(16)), 16);
    assert_eq!(encode_dim(DimVal::Param(2)), -3);
}
