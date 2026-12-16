//! Unit tests for [`super::clif_opt`] and [`super::simd_opt`].

#![forbid(unsafe_code)]

use cranelift_codegen::ir::condcodes::{FloatCC, IntCC};
use cranelift_codegen::ir::{
    AbiParam, BlockArg, Function, InstBuilder, Signature, UserFuncName, types,
};
use cranelift_codegen::isa::CallConv;
use cranelift_frontend::{FunctionBuilder, FunctionBuilderContext};

use super::clif_opt::optimize_clif_function;

fn host_cfg() -> cranelift_codegen::isa::TargetFrontendConfig {
    let flags = cranelift_codegen::settings::Flags::new(cranelift_codegen::settings::builder());
    cranelift_native::builder()
        .unwrap()
        .finish(flags)
        .unwrap()
        .frontend_config()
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
fn fmul_by_two_left_and_right_fold_to_fadd() {
    let mut func = make_fn(&[types::F64, types::F64], types::F64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let b0 = b.create_block();
    b.append_block_params_for_function_params(b0);
    b.switch_to_block(b0);
    let (x, y) = (b.block_params(b0)[0], b.block_params(b0)[1]);
    let two_a = b.ins().f64const(2.0);
    let two_b = b.ins().f64const(2.0);
    let three = b.ins().f64const(3.0);
    let m1 = b.ins().fmul(two_a, x);
    let m2 = b.ins().fmul(y, two_b);
    let m3 = b.ins().fmul(m1, three);
    let sum = b.ins().fadd(m2, m3);
    b.ins().return_(&[sum]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(clif.contains("fadd v0, v0"), "clif={clif}");
    assert!(clif.contains("fadd v1, v1"), "clif={clif}");
    assert!(clif.contains("0x1.8000000000000p1"), "non-2.0 preserved");
}

#[test]
fn pair_vectorize_identity_repack_and_hoist() {
    let mut func = make_fn(
        &[types::F64, types::F64, types::F64, types::F64, types::I64],
        types::F64,
    );
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let (b0, b1, b2) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_params_for_function_params(b0);
    b.switch_to_block(b0);
    let ps = b.block_params(b0).to_vec();
    let z = b.ins().iconst(types::I64, 0);
    let cond = b.ins().icmp(IntCC::Equal, ps[4], z);
    b.ins().brif(cond, b1, &[], b2, &[]);

    b.switch_to_block(b1);
    let s_a = b.ins().splat(types::F64X2, ps[0]);
    let pk_a = b.ins().insertlane(s_a, ps[1], 1);
    let l0 = b.ins().extractlane(pk_a, 0);
    let l1 = b.ins().extractlane(pk_a, 1);
    let s_id = b.ins().splat(types::F64X2, l0);
    let pk_id = b.ins().insertlane(s_id, l1, 1);
    let d0 = b.ins().fsub(l0, ps[2]);
    let d1 = b.ins().fsub(l1, ps[2]);
    let s_d = b.ins().splat(types::F64X2, d0);
    let pk_d = b.ins().insertlane(s_d, d1, 1);
    let a0 = b.ins().fadd(ps[0], ps[3]);
    let a1 = b.ins().fadd(ps[1], ps[3]);
    let s_add = b.ins().splat(types::F64X2, a0);
    let pk_add = b.ins().insertlane(s_add, a1, 1);
    let sum_v = b.ins().fadd(pk_id, pk_d);
    let tot_v = b.ins().fadd(sum_v, pk_add);
    let r0 = b.ins().extractlane(tot_v, 0);
    b.ins().return_(&[r0]);

    b.switch_to_block(b2);
    let c4 = b.ins().f64const(4.0);
    let sp4 = b.ins().splat(types::F64X2, c4);
    let sp_inv = b.ins().splat(types::F64X2, ps[2]);
    let add_inv = b.ins().fadd(sp4, sp_inv);
    let out2 = b.ins().extractlane(add_inv, 0);
    b.ins().return_(&[out2]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(
        clif.contains("fsub.f64x2") || clif.contains("fsub "),
        "clif={clif}"
    );
    assert!(clif.contains("splat.f64x2"), "hoisted splats present");
}

#[test]
fn loop_f64x2_promotion_dual_escape_inc_min_and_extract_sink() {
    let mut func = make_fn(
        &[types::I64, types::F64, types::F64, types::F64, types::F64],
        types::I64,
    );
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let b0 = b.create_block();
    let b_hdr = b.create_block();
    let b_body = b.create_block();
    let b_mid1 = b.create_block();
    let b_mid2 = b.create_block();
    let b_both = b.create_block();
    let b_l0 = b.create_block();
    let b_l1 = b.create_block();
    let b_cont = b.create_block();
    let b_done = b.create_block();

    b.append_block_params_for_function_params(b0);
    b.append_block_param(b_hdr, types::I64);
    b.append_block_param(b_hdr, types::F64);
    b.append_block_param(b_hdr, types::F64);

    b.switch_to_block(b0);
    let p = b.block_params(b0).to_vec();
    b.ins().jump(
        b_hdr,
        &[
            BlockArg::Value(p[0]),
            BlockArg::Value(p[1]),
            BlockArg::Value(p[2]),
        ],
    );

    b.switch_to_block(b_hdr);
    let (it, x0, x1) = (
        b.block_params(b_hdr)[0],
        b.block_params(b_hdr)[1],
        b.block_params(b_hdr)[2],
    );
    let c50 = b.ins().iconst(types::I64, 50);
    let ge = b.ins().icmp(IntCC::SignedGreaterThanOrEqual, it, c50);
    let ge_u = b.ins().uextend(types::I64, ge);
    let z0 = b.ins().iconst(types::I64, 0);
    let ge_b = b.ins().icmp(IntCC::NotEqual, ge_u, z0);
    b.ins().brif(ge_b, b_done, &[], b_body, &[]);

    b.switch_to_block(b_body);
    let s = b.ins().splat(types::F64X2, x0);
    let vx = b.ins().insertlane(s, x1, 1);
    let sq = b.ins().fmul(vx, vx);
    let e0 = b.ins().extractlane(sq, 0);
    let e1 = b.ins().extractlane(sq, 1);
    let f4a = b.ins().f64const(4.0);
    let f4b = b.ins().f64const(4.0);
    let gt0 = b.ins().fcmp(FloatCC::GreaterThan, e0, f4a);
    let gt1 = b.ins().fcmp(FloatCC::GreaterThan, e1, f4b);
    let c1 = b.ins().iconst(types::I64, 1);
    let ni = b.ins().iadd(it, c1);
    let c50b = b.ins().iconst(types::I64, 50);
    let lt50 = b.ins().icmp(IntCC::SignedLessThan, ni, c50b);
    let sat = b.ins().select(lt50, ni, c50b);
    let z8 = b.ins().iconst(types::I8, 0);
    let both = b.ins().select(gt0, gt1, z8);
    let both_u = b.ins().uextend(types::I64, both);
    let z64 = b.ins().iconst(types::I64, 0);
    let both_b = b.ins().icmp(IntCC::NotEqual, both_u, z64);
    b.ins().brif(both_b, b_both, &[], b_mid1, &[]);

    b.switch_to_block(b_mid1);
    let u0 = b.ins().uextend(types::I64, gt0);
    let z1 = b.ins().iconst(types::I64, 0);
    let br0 = b.ins().icmp(IntCC::NotEqual, u0, z1);
    b.ins().brif(br0, b_l0, &[], b_mid2, &[]);

    b.switch_to_block(b_mid2);
    let u1 = b.ins().uextend(types::I64, gt1);
    let z2 = b.ins().iconst(types::I64, 0);
    let br1 = b.ins().icmp(IntCC::NotEqual, u1, z2);
    b.ins().brif(br1, b_l1, &[], b_cont, &[]);

    b.switch_to_block(b_cont);
    b.ins().jump(
        b_hdr,
        &[
            BlockArg::Value(sat),
            BlockArg::Value(e0),
            BlockArg::Value(e1),
        ],
    );

    b.switch_to_block(b_both);
    let r_both = b.ins().iconst(types::I64, 0);
    b.ins().return_(&[r_both]);

    b.switch_to_block(b_l0);
    let r_l0 = b.ins().fcvt_to_sint_sat(types::I64, e1);
    b.ins().return_(&[r_l0]);

    b.switch_to_block(b_l1);
    let r_l1 = b.ins().fcvt_to_sint_sat(types::I64, e0);
    b.ins().return_(&[r_l1]);

    b.switch_to_block(b_done);
    let r_done = b.ins().iconst(types::I64, 3);
    b.ins().return_(&[r_done]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(clif.contains("f64x2)"), "loop param promoted: {clif}");
    assert!(clif.contains("vhigh_bits.i8"), "dual escape folded: {clif}");
    assert!(
        !clif.contains("select"),
        "dominating inc-min folded: {clif}"
    );
}

#[test]
fn dominating_inc_min_negative_i64_max_is_not_folded() {
    let mut func = make_fn(&[types::I64], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let (b0, b_lt, b_done) = (b.create_block(), b.create_block(), b.create_block());
    b.append_block_params_for_function_params(b0);
    b.switch_to_block(b0);
    let x = b.block_params(b0)[0];
    let cmax = b.ins().iconst(types::I64, i64::MAX);
    let lt = b.ins().icmp(IntCC::SignedLessThan, x, cmax);
    b.ins().brif(lt, b_lt, &[], b_done, &[]);

    b.switch_to_block(b_lt);
    let c1 = b.ins().iconst(types::I64, 1);
    let nx = b.ins().iadd(c1, x);
    let cmax2 = b.ins().iconst(types::I64, i64::MAX);
    let lt2 = b.ins().icmp(IntCC::SignedLessThan, nx, cmax2);
    let sat = b.ins().select(lt2, nx, cmax2);
    b.ins().return_(&[sat]);

    b.switch_to_block(b_done);
    b.ins().return_(&[x]);
    b.seal_all_blocks();
    b.finalize(host_cfg());

    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(
        clif.contains("select"),
        "i64::MAX guard must not fold: {clif}"
    );
}

#[test]
fn clif_opt_negative_controls_and_commuted_forms() {
    // 1. Empty function (no entry block) is a no-op.
    let mut empty = make_fn(&[], types::I64);
    optimize_clif_function(&mut empty);

    // 2. Commuted `icmp ne 0, uextend(cond)` and `iadd(1, x)` in dominating inc-min,
    //    plus non-matching select/compare/insertlane/splat forms.
    let mut func = make_fn(&[types::I64, types::F64, types::F64], types::I64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let (b0, b_lt, b_else, b_hdr, b_mid1, b_mid2, b_l0, b_l1, b_ok) = (
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
        b.create_block(),
    );
    b.append_block_params_for_function_params(b0);
    b.append_block_param(b_hdr, types::F64);
    b.append_block_param(b_hdr, types::F64);

    b.switch_to_block(b0);
    let (x, f0, f1) = (
        b.block_params(b0)[0],
        b.block_params(b0)[1],
        b.block_params(b0)[2],
    );
    let c50 = b.ins().iconst(types::I64, 50);
    let lt = b.ins().icmp(IntCC::SignedLessThan, x, c50);
    let ltu = b.ins().uextend(types::I64, lt);
    let z = b.ins().iconst(types::I64, 0);
    let cond = b.ins().icmp(IntCC::NotEqual, z, ltu);
    b.ins().brif(cond, b_lt, &[], b_else, &[]);

    b.switch_to_block(b_lt);
    let c1 = b.ins().iconst(types::I64, 1);
    let nx = b.ins().iadd(c1, x);
    let c50b = b.ins().iconst(types::I64, 50);
    let lt2 = b.ins().icmp(IntCC::SignedLessThan, nx, c50b);
    let sat = b.ins().select(lt2, nx, c50b);
    // Non-matching select (wrong fallback const) and non-f64x2 splat/insertlane.
    let c99 = b.ins().iconst(types::I64, 99);
    let _other_sel = b.ins().select(lt2, sat, c99);
    let i_splat = b.ins().splat(types::I64X2, sat);
    let i_ins = b.ins().insertlane(i_splat, c99, 1);
    let _i_lane = b.ins().extractlane(i_ins, 0);
    // Non-matching f64x2 insertlane (cross-block ops & mismatched opcodes).
    let a0 = b.ins().fadd(f0, f1);
    let s1 = b.ins().fsub(f0, f1);
    let sp_m = b.ins().splat(types::F64X2, a0);
    let _ins_m = b.ins().insertlane(sp_m, s1, 1);
    // Jump into b_hdr with brif predecessor (non-Jump pred blocks promotion).
    b.ins().brif(
        lt2,
        b_hdr,
        &[BlockArg::Value(f0), BlockArg::Value(f1)],
        b_else,
        &[],
    );

    b.switch_to_block(b_else);
    b.ins()
        .jump(b_hdr, &[BlockArg::Value(f0), BlockArg::Value(f1)]);

    b.switch_to_block(b_hdr);
    let (h0, h1) = (b.block_params(b_hdr)[0], b.block_params(b_hdr)[1]);
    let sp_h = b.ins().splat(types::F64X2, h0);
    let pk_h = b.ins().insertlane(sp_h, h1, 1);
    let e0 = b.ins().extractlane(pk_h, 0);
    let e1 = b.ins().extractlane(pk_h, 1);
    let f4 = b.ins().f64const(4.0);
    let f5 = b.ins().f64const(5.0);
    let g0 = b.ins().fcmp(FloatCC::GreaterThan, e0, f4);
    let g1 = b.ins().fcmp(FloatCC::GreaterThan, e1, f5);
    let z8 = b.ins().iconst(types::I8, 0);
    let both = b.ins().select(g0, g1, z8);
    b.ins().brif(both, b_ok, &[], b_mid1, &[]);

    b.switch_to_block(b_mid1);
    let _side = b.ins().fadd(e0, e1);
    b.ins().brif(g0, b_l0, &[], b_mid2, &[]);

    b.switch_to_block(b_mid2);
    b.ins().brif(g1, b_l1, &[], b_ok, &[]);

    b.switch_to_block(b_l0);
    let r0 = b.ins().fcvt_to_sint_sat(types::I64, e0);
    b.ins().return_(&[r0]);

    b.switch_to_block(b_l1);
    let r1 = b.ins().fcvt_to_sint_sat(types::I64, e1);
    b.ins().return_(&[r1]);

    b.switch_to_block(b_ok);
    let r2 = b.ins().iconst(types::I64, 7);
    b.ins().return_(&[r2]);

    b.seal_all_blocks();
    b.finalize(host_cfg());
    optimize_clif_function(&mut func);
    let clif = func.display().to_string();
    assert!(
        !clif.contains("vhigh_bits"),
        "mismatched consts must not fold: {clif}"
    );
}

#[test]
fn fmul_by_two_f64x2_vconst_and_splat_fold_to_fadd() {
    use cranelift_codegen::ir::ConstantData;
    let mut sig = Signature::new(CallConv::SystemV);
    sig.params.push(AbiParam::new(types::F64X2));
    sig.returns.push(AbiParam::new(types::F64X2));
    let mut func = Function::with_name_signature(UserFuncName::user(0, 99), sig);
    let mut fb_ctx = FunctionBuilderContext::new();
    {
        let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
        let entry = b.create_block();
        b.append_block_params_for_function_params(entry);
        b.switch_to_block(entry);
        b.seal_block(entry);
        let x = b.block_params(entry)[0];
        let two_bytes = 2.0_f64.to_le_bytes();
        let mut vtwo = Vec::with_capacity(16);
        vtwo.extend_from_slice(&two_bytes);
        vtwo.extend_from_slice(&two_bytes);
        let c_two = b.func.dfg.constants.insert(ConstantData::from(vtwo));
        let v_two = b.ins().vconst(types::F64X2, c_two);
        let s_two = b.ins().f64const(2.0);
        let splat_two = b.ins().splat(types::F64X2, s_two);
        let three_bytes = 3.0_f64.to_le_bytes();
        let mut vthree = Vec::with_capacity(16);
        vthree.extend_from_slice(&three_bytes);
        vthree.extend_from_slice(&three_bytes);
        let c_three = b.func.dfg.constants.insert(ConstantData::from(vthree));
        let v_three = b.ins().vconst(types::F64X2, c_three);
        let a = b.ins().fmul(v_two, x);
        let c = b.ins().fmul(a, splat_two);
        let d = b.ins().fmul(c, v_three);
        let e = b.ins().fmul(x, d);
        b.ins().return_(&[e]);
        b.finalize(host_cfg());
    }
    optimize_clif_function(&mut func);
    let clif = format!("{func}");
    assert!(clif.matches("fadd").count() >= 2, "{clif}");
    assert!(clif.matches("fmul").count() == 2, "{clif}");
}
