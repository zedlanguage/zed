//! CLIF bit-manipulation (`popcnt` + `clz` + `ctz`) and FMA dot-product kernel
//! compilation probes for [`super::IsaFeatureProfile`].

#![forbid(unsafe_code)]

use cranelift_codegen::Context;
use cranelift_codegen::control::ControlPlane;
use cranelift_codegen::ir::{AbiParam, Function, InstBuilder, Signature, UserFuncName, types};
use cranelift_codegen::isa::{CallConv, TargetFrontendConfig, TargetIsa};
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::{IsaFeatureProfile, IsaProfileError};

fn isa_supports_fma(isa: &dyn TargetIsa) -> bool {
    let (mut has_fma, mut has_avx) = (false, false);
    for flag in isa.isa_flags() {
        if flag.name == "has_fma" && flag.as_bool() == Some(true) {
            has_fma = true;
        }
        if flag.name == "has_avx" && flag.as_bool() == Some(true) {
            has_avx = true;
        }
    }
    has_fma && has_avx
}

/// Builds a CLIF bit-manipulation (`popcnt` + `clz` + `ctz`) kernel function.
fn build_bitmanip_clif_fn(fe_cfg: TargetFrontendConfig) -> Function {
    let mut sig = Signature::new(CallConv::SystemV);
    sig.params.push(AbiParam::new(types::I64));
    sig.returns.push(AbiParam::new(types::I64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 0), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let x = b.block_params(entry)[0];
    let p = b.ins().popcnt(x);
    let lz = b.ins().clz(x);
    let tz = b.ins().ctz(x);
    let s1 = b.ins().iadd(p, lz);
    let s2 = b.ins().iadd(s1, tz);
    b.ins().return_(&[s2]);
    b.finalize(fe_cfg);
    func
}

/// Builds a CLIF scalar dot-product (`a * b + c * d`), using hardware `fma` when
/// supported by the target ISA and `fmul + fadd` on portable baselines.
fn build_fma_dot_clif_fn(use_fma: bool, fe_cfg: TargetFrontendConfig) -> Function {
    let mut sig = Signature::new(CallConv::SystemV);
    for _ in 0..4 {
        sig.params.push(AbiParam::new(types::F64));
    }
    sig.returns.push(AbiParam::new(types::F64));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 1), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let ps = b.block_params(entry);
    let (a, b0, c, d) = (ps[0], ps[1], ps[2], ps[3]);
    let prod = b.ins().fmul(a, b0);
    let dot = if use_fma {
        b.ins().fma(c, d, prod)
    } else {
        let p2 = b.ins().fmul(c, d);
        b.ins().fadd(p2, prod)
    };
    b.ins().return_(&[dot]);
    b.finalize(fe_cfg);
    func
}

fn compile_err(e: cranelift_codegen::CompileError<'_>) -> IsaProfileError {
    super::isa_err(e.inner)
}

fn compile_probe_with_isa(isa: &dyn TargetIsa, func: Function) -> Result<usize, IsaProfileError> {
    let mut ctx = Context::for_function(func);
    let mut ctrl = ControlPlane::default();
    let compiled = ctx.compile(isa, &mut ctrl).map_err(compile_err)?;
    Ok(compiled.buffer.data().len())
}

/// Compiles the bit-manipulation (`popcnt`+`clz`+`ctz`) CLIF kernel under
/// `profile` and returns the emitted machine-code byte length.
pub fn compile_bitmanip_kernel_bytes(profile: IsaFeatureProfile) -> Result<usize, IsaProfileError> {
    let isa = profile.build_target_isa()?;
    let fe_cfg = isa.frontend_config();
    compile_probe_with_isa(isa.as_ref(), build_bitmanip_clif_fn(fe_cfg))
}

/// Compiles the scalar FMA dot-product (`a*b + c*d`) CLIF kernel under
/// `profile` and returns the emitted machine-code byte length.
pub fn compile_fma_dot_kernel_bytes(profile: IsaFeatureProfile) -> Result<usize, IsaProfileError> {
    let isa = profile.build_target_isa()?;
    let use_fma = isa_supports_fma(isa.as_ref());
    let fe_cfg = isa.frontend_config();
    compile_probe_with_isa(isa.as_ref(), build_fma_dot_clif_fn(use_fma, fe_cfg))
}

#[cfg(test)]
mod tests {
    use super::*;
    use cranelift_codegen::{CodegenError, CompileError};

    #[test]
    fn compile_err_maps_codegen_error_to_cranelift_isa() {
        let f = Function::new();
        let err = CompileError {
            inner: CodegenError::Unsupported("probe".into()),
            func: &f,
        };
        assert!(matches!(compile_err(err), IsaProfileError::CraneliftIsa(_)));
    }
}
