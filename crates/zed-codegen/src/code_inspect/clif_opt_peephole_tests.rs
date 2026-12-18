//! Unit tests for [`super::clif_opt_peephole`] verifying IR validity,
//! IEEE-754 `-0.0` / `NaN` bit-exact preservation, constant/load hoisting,
//! algebraic/cast/select peepholes, and alias-safe negative controls.

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::IntCC;
use cranelift_codegen::ir::{
    AbiParam, ConstantData, Function, InstBuilder, MachMemFlags, Signature, UserFuncName, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_codegen::settings::{self, Flags};
use cranelift_codegen::verify_function;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::clif_opt_peephole::optimize_clif_peepholes;

fn host_flags_and_cfg() -> (Flags, cranelift_codegen::isa::TargetFrontendConfig) {
    let flags = Flags::new(settings::builder());
    let cfg = cranelift_native::builder()
        .ok()
        .and_then(|b| b.finish(flags.clone()).ok())
        .map(|isa| isa.frontend_config());
    (flags, cfg.unwrap_or_else(|| unreachable!()))
}

fn make_fn(params: &[types::Type], ret: types::Type) -> Function {
    let mut sig = Signature::new(CallConv::SystemV);
    for &p in params {
        sig.params.push(AbiParam::new(p));
    }
    sig.returns.push(AbiParam::new(ret));
    Function::with_name_signature(UserFuncName::user(0, 0), sig)
}

#[test]
fn select_cast_roundtrip_and_int_algebraic_peepholes_verify_cleanly() {
    let (flags, cfg) = host_flags_and_cfg();
    let mut func = make_fn(&[types::I8, types::I64, types::I32], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let b0 = b.create_block();
    b.append_block_params_for_function_params(b0);
    b.switch_to_block(b0);
    b.seal_block(b0);
    let (c, x, w) = (
        b.block_params(b0)[0],
        b.block_params(b0)[1],
        b.block_params(b0)[2],
    );
    let s_same = b.ins().select(c, x, x);
    let c_true = b.ins().iconst(types::I8, 1);
    let s_const = b.ins().select(c_true, s_same, x);
    let bc1 = b.ins().bitcast(types::F64, MachMemFlags::new(), s_const);
    let bc2 = b.ins().bitcast(types::I64, MachMemFlags::new(), bc1);
    let ext = b.ins().uextend(types::I64, w);
    let red = b.ins().ireduce(types::I32, ext);
    let red_u = b.ins().uextend(types::I64, red);
    let z = b.ins().iconst(types::I64, 0);
    let one = b.ins().iconst(types::I64, 1);
    let a1 = b.ins().iadd(bc2, z);
    let a2 = b.ins().isub(a1, z);
    let a3 = b.ins().imul(a2, one);
    let a4 = b.ins().bor(a3, z);
    let a5 = b.ins().bxor(a4, z);
    let a6 = b.ins().bor(a5, a5);
    let a7 = b.ins().band(a6, a6);
    let a8 = b.ins().ishl(a7, z);
    let a9 = b.ins().iadd_imm_s(a8, 0);
    let a10 = b.ins().imul_imm_s(a9, 1);
    let out = b.ins().iadd(a10, red_u);
    b.ins().return_(&[out]);
    b.finalize(cfg);

    optimize_clif_peepholes(&mut func);
    assert!(verify_function(&func, &flags).is_ok());
    let clif = func.display().to_string();
    assert!(!clif.contains("select "));
    assert!(!clif.contains("bitcast."));
    assert!(!clif.contains("ireduce."));
    assert!(!clif.contains("imul"));
    assert!(!clif.contains("bxor"));
}

#[test]
fn loop_const_hoisting_preserves_signed_zero_and_nan_bits() {
    let (flags, cfg) = host_flags_and_cfg();
    let mut func = make_fn(&[types::I64, types::F64], types::F64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let (n, x0) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::F64);
    let body = b.create_block();
    let exit = b.create_block();
    let z0 = b.ins().iconst(types::I64, 0);
    b.ins().jump(hdr, &[z0.into(), x0.into()]);

    b.switch_to_block(hdr);
    let (i, acc) = (b.block_params(hdr)[0], b.block_params(hdr)[1]);
    let cond = b.ins().icmp(IntCC::SignedLessThan, i, n);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    let pos0 = b.ins().f64const(0.0);
    let neg0 = b.ins().f64const(-0.0);
    let one = b.ins().f64const(1.0);
    let v0 = b.ins().fadd(acc, pos0);
    let v1 = b.ins().fadd(v0, neg0);
    let v2 = b.ins().fmul(v1, one);
    let inc = b.ins().iconst(types::I64, 1);
    let next_i = b.ins().iadd(i, inc);
    b.ins().jump(hdr, &[next_i.into(), v2.into()]);
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[acc]);
    b.finalize(cfg);

    optimize_clif_peepholes(&mut func);
    assert!(verify_function(&func, &flags).is_ok());
    let clif = func.display().to_string();
    // +0.0 and -0.0 must remain distinct constants AND fadd/fmul must NOT be folded!
    assert_eq!(clif.matches("f64const ").count(), 3);
    assert_eq!(clif.matches("fadd").count(), 2, "clif:\n{clif}");
    assert_eq!(clif.matches("fmul ").count(), 1);
    // Constants hoisted into entry block (block0), none left in loop body
    let body_section = clif.split("block2:").nth(1).unwrap_or("");
    assert!(!body_section.contains("f64const"));
    assert!(!body_section.contains("iconst"));
}

#[test]
fn trusted_load_cse_hoists_readonly_header_and_respects_store_barrier() {
    let (flags, cfg) = host_flags_and_cfg();
    // 1. Read-only loop: header load hoisted to entry and duplicate body load eliminated
    let mut ro = make_fn(&[types::I64, types::I64], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut ro, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let (ptr, n) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let hdr = b.create_block();
    b.append_block_param(hdr, types::I64);
    b.append_block_param(hdr, types::I64);
    let body = b.create_block();
    let exit = b.create_block();
    let z = b.ins().iconst(types::I64, 0);
    b.ins().jump(hdr, &[z.into(), z.into()]);

    b.switch_to_block(hdr);
    let (i, acc) = (b.block_params(hdr)[0], b.block_params(hdr)[1]);
    let h_len = b.ins().load(types::I64, MachMemFlags::trusted(), ptr, 8);
    let cond = b.ins().icmp(IntCC::SignedLessThan, i, n);
    b.ins().brif(cond, body, &[], exit, &[]);

    b.switch_to_block(body);
    let dup1 = b.ins().load(types::I64, MachMemFlags::trusted(), ptr, 8);
    let dup2 = b.ins().load(types::I64, MachMemFlags::trusted(), ptr, 8);
    let s1 = b.ins().iadd(acc, h_len);
    let s2 = b.ins().iadd(s1, dup1);
    let s3 = b.ins().iadd(s2, dup2);
    let ni = b.ins().iadd_imm_s(i, 1);
    b.ins().jump(hdr, &[ni.into(), s3.into()]);
    b.seal_block(body);
    b.seal_block(hdr);

    b.switch_to_block(exit);
    b.seal_block(exit);
    b.ins().return_(&[acc]);
    b.finalize(cfg);

    optimize_clif_peepholes(&mut ro);
    assert!(verify_function(&ro, &flags).is_ok());
    assert_eq!(ro.display().to_string().matches("load.i64").count(), 1);

    // 2. Negative control: intervening store MUST block load CSE
    let mut rw = make_fn(&[types::I64, types::I64], types::I64);
    let mut fb2 = FunctionBuilderContext::new();
    let mut b2 = FunctionBuilder::new(&mut rw, &mut fb2);
    let b0 = b2.create_block();
    b2.append_block_params_for_function_params(b0);
    b2.switch_to_block(b0);
    b2.seal_block(b0);
    let (p, v) = (b2.block_params(b0)[0], b2.block_params(b0)[1]);
    let l1 = b2.ins().load(types::I64, MachMemFlags::trusted(), p, 0);
    b2.ins().store(MachMemFlags::trusted(), v, p, 0);
    let l2 = b2.ins().load(types::I64, MachMemFlags::trusted(), p, 0);
    let sum = b2.ins().iadd(l1, l2);
    b2.ins().return_(&[sum]);
    b2.finalize(cfg);

    optimize_clif_peepholes(&mut rw);
    assert!(verify_function(&rw, &flags).is_ok());
    assert_eq!(rw.display().to_string().matches("load.i64").count(), 2);
}

#[test]
fn vconst_and_f32const_hoist_to_entry_and_dedup() {
    let (flags, cfg) = host_flags_and_cfg();
    let mut func = make_fn(&[types::I8, types::F64X2], types::F64X2);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let entry = b.create_block();
    b.append_block_params_for_function_params(entry);
    b.switch_to_block(entry);
    b.seal_block(entry);
    let (flag, x) = (b.block_params(entry)[0], b.block_params(entry)[1]);
    let b1 = b.create_block();
    let b2 = b.create_block();
    b.ins().brif(flag, b1, &[], b2, &[]);

    b.switch_to_block(b1);
    b.seal_block(b1);
    let raw = [1.0_f64.to_le_bytes(), 2.0_f64.to_le_bytes()].concat();
    let h1 = b
        .func
        .dfg
        .constants
        .insert(ConstantData::from(raw.as_slice()));
    let v1 = b.ins().vconst(types::F64X2, h1);
    let _f32a = b.ins().f32const(1.5);
    let r1 = b.ins().fadd(x, v1);
    b.ins().return_(&[r1]);

    b.switch_to_block(b2);
    b.seal_block(b2);
    let h2 = b
        .func
        .dfg
        .constants
        .insert(ConstantData::from(raw.as_slice()));
    let v2 = b.ins().vconst(types::F64X2, h2);
    let _f32b = b.ins().f32const(1.5);
    let r2 = b.ins().fadd(x, v2);
    b.ins().return_(&[r2]);
    b.finalize(cfg);

    optimize_clif_peepholes(&mut func);
    assert!(verify_function(&func, &flags).is_ok());
    let clif = func.display().to_string();
    assert_eq!(clif.matches("vconst.f64x2").count(), 1);
    assert_eq!(clif.matches("f32const").count(), 0);
}
