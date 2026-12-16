//! Edge-guard unit tests for [`super::simd_opt`].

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
fn simd_opt_edge_guards_and_retained_scalar_params() {
    // 1. Loop where both promoted scalar params remain used in body (no pruning).
    let mut func = make_fn(&[types::F64, types::F64], types::F64);
    let mut fb_ctx = FunctionBuilderContext::new();
    let mut b = FunctionBuilder::new(&mut func, &mut fb_ctx);
    let (b0, b_hdr, b_body, b_mid1, b_mid2, b_arg, b_exit) = (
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
    b.append_block_param(b_arg, types::F64);

    b.switch_to_block(b0);
    let (p0, p1) = (b.block_params(b0)[0], b.block_params(b0)[1]);
    b.ins()
        .jump(b_hdr, &[BlockArg::Value(p0), BlockArg::Value(p1)]);

    b.switch_to_block(b_hdr);
    let (h0, h1) = (b.block_params(b_hdr)[0], b.block_params(b_hdr)[1]);
    let sp = b.ins().splat(types::F64X2, h0);
    let pk = b.ins().insertlane(sp, h1, 1);
    let sq = b.ins().fmul(pk, pk);
    let l0 = b.ins().extractlane(sq, 0);
    let l1 = b.ins().extractlane(sq, 1);
    let c4 = b.ins().f64const(4.0);
    let g0 = b.ins().fcmp(FloatCC::GreaterThan, l0, c4);
    let g1 = b.ins().fcmp(FloatCC::GreaterThan, l1, c4);
    // Keep h0 and h1 alive in scalar sum so prune_dead_header_params retains both.
    let keep = b.ins().fadd(h0, h1);
    let one8 = b.ins().iconst(types::I8, 1);
    let bad_sel = b.ins().select(g0, g1, one8);
    b.ins()
        .brif(bad_sel, b_arg, &[BlockArg::Value(keep)], b_mid1, &[]);

    b.switch_to_block(b_mid1);
    // Wrong cond (g1 instead of g0) + jump into b_mid2.
    b.ins().brif(g1, b_body, &[], b_mid2, &[]);

    b.switch_to_block(b_body);
    b.ins()
        .jump(b_hdr, &[BlockArg::Value(l0), BlockArg::Value(l1)]);

    b.switch_to_block(b_mid2);
    // Non-brif terminator in mid2.
    b.ins().jump(b_exit, &[]);

    b.switch_to_block(b_arg);
    let a = b.block_params(b_arg)[0];
    b.ins().return_(&[a]);

    b.switch_to_block(b_exit);
    b.ins().return_(&[keep]);

    b.seal_all_blocks();
    b.finalize(host_cfg());
    optimize_clif_function(&mut func);

    // 2. Dual escape where mid1 has a branch with args and mid2 has 2 preds.
    let mut f2 = make_fn(&[types::F64, types::F64], types::I64);
    let mut fb2 = FunctionBuilderContext::new();
    let mut b2 = FunctionBuilder::new(&mut f2, &mut fb2);
    let (e0, e_m1, e_m2, e_a, e_b) = (
        b2.create_block(),
        b2.create_block(),
        b2.create_block(),
        b2.create_block(),
        b2.create_block(),
    );
    b2.append_block_params_for_function_params(e0);
    b2.append_block_param(e_a, types::I64);
    b2.switch_to_block(e0);
    let (q0, q1) = (b2.block_params(e0)[0], b2.block_params(e0)[1]);
    let sp2 = b2.ins().splat(types::F64X2, q0);
    let pk2 = b2.ins().insertlane(sp2, q1, 1);
    let x0 = b2.ins().extractlane(pk2, 0);
    let x1 = b2.ins().extractlane(pk2, 1);
    let k4 = b2.ins().f64const(4.0);
    let c0 = b2.ins().fcmp(FloatCC::GreaterThan, x0, k4);
    let c1 = b2.ins().fcmp(FloatCC::GreaterThan, x1, k4);
    let z8 = b2.ins().iconst(types::I8, 0);
    let sel = b2.ins().select(c0, c1, z8);
    b2.ins().brif(sel, e_m2, &[], e_m1, &[]);
    b2.switch_to_block(e_m1);
    let z64 = b2.ins().iconst(types::I64, 0);
    b2.ins().brif(c0, e_a, &[BlockArg::Value(z64)], e_m2, &[]);
    b2.switch_to_block(e_m2);
    b2.ins().brif(c1, e_b, &[], e_b, &[]);
    b2.switch_to_block(e_a);
    let ra = b2.block_params(e_a)[0];
    b2.ins().return_(&[ra]);
    b2.switch_to_block(e_b);
    let rb = b2.ins().iconst(types::I64, 1);
    b2.ins().return_(&[rb]);
    b2.seal_all_blocks();
    b2.finalize(host_cfg());
    optimize_clif_function(&mut f2);

    // 3. Dual escape where mid1 has non-allowed op, wrong cond, non-fcmp, and mid2 has 2 preds.
    let mut f3 = make_fn(&[types::F64, types::F64], types::I64);
    let mut fb3 = FunctionBuilderContext::new();
    let mut b3 = FunctionBuilder::new(&mut f3, &mut fb3);
    let (c0b, cm1, cm2, cb, cl0, cl1, cn) = (
        b3.create_block(),
        b3.create_block(),
        b3.create_block(),
        b3.create_block(),
        b3.create_block(),
        b3.create_block(),
        b3.create_block(),
    );
    b3.append_block_params_for_function_params(c0b);
    b3.switch_to_block(c0b);
    let (u0, u1) = (b3.block_params(c0b)[0], b3.block_params(c0b)[1]);
    let sp3 = b3.ins().splat(types::F64X2, u0);
    let pk3 = b3.ins().insertlane(sp3, u1, 1);
    let y0 = b3.ins().extractlane(pk3, 0);
    let y1 = b3.ins().extractlane(pk3, 1);
    let k4 = b3.ins().f64const(4.0);
    let fc0 = b3.ins().fcmp(FloatCC::GreaterThan, y0, k4);
    let fc1 = b3.ins().fcmp(FloatCC::GreaterThan, y1, k4);
    let z8 = b3.ins().iconst(types::I8, 0);
    let both3 = b3.ins().select(fc0, fc1, z8);
    b3.ins().brif(both3, cb, &[], cm1, &[]);
    b3.switch_to_block(cm1);
    let _extra = b3.ins().fadd(y0, y1);
    b3.ins().brif(fc0, cl0, &[], cm2, &[]);
    b3.switch_to_block(cm2);
    b3.ins().brif(fc1, cl1, &[], cn, &[]);
    for blk in [cb, cl0, cl1, cn] {
        b3.switch_to_block(blk);
        let z = b3.ins().iconst(types::I64, 0);
        b3.ins().return_(&[z]);
    }
    b3.seal_all_blocks();
    b3.finalize(host_cfg());
    optimize_clif_function(&mut f3);

    // 4. Dual escape where mid1 branches on wrong cond and fcmp compares non-lane param.
    let mut f4 = make_fn(&[types::F64, types::F64], types::I64);
    let mut fb4 = FunctionBuilderContext::new();
    let mut b4 = FunctionBuilder::new(&mut f4, &mut fb4);
    let (d0b, dm1, dm2, db, dn) = (
        b4.create_block(),
        b4.create_block(),
        b4.create_block(),
        b4.create_block(),
        b4.create_block(),
    );
    b4.append_block_params_for_function_params(d0b);
    b4.switch_to_block(d0b);
    let (w0, w1) = (b4.block_params(d0b)[0], b4.block_params(d0b)[1]);
    let sp4 = b4.ins().splat(types::F64X2, w0);
    let pk4 = b4.ins().insertlane(sp4, w1, 1);
    let z0 = b4.ins().extractlane(pk4, 0);
    let z1 = b4.ins().extractlane(pk4, 1);
    let k4b = b4.ins().f64const(4.0);
    let g0b = b4.ins().fcmp(FloatCC::GreaterThan, z0, k4b);
    let g1b = b4.ins().fcmp(FloatCC::GreaterThan, z1, k4b);
    let z8b = b4.ins().iconst(types::I8, 0);
    let s4 = b4.ins().select(g0b, g1b, z8b);
    b4.ins().brif(s4, db, &[], dm1, &[]);
    b4.switch_to_block(dm1);
    b4.ins().brif(g1b, db, &[], dm2, &[]);
    b4.switch_to_block(dm2);
    b4.ins().jump(dn, &[]);
    for blk in [db, dn] {
        b4.switch_to_block(blk);
        let z = b4.ins().iconst(types::I64, 0);
        b4.ins().return_(&[z]);
    }
    b4.seal_all_blocks();
    b4.finalize(host_cfg());
    optimize_clif_function(&mut f4);

    // 5. Dual escape where select conds are a block param (non-Result) and an icmp (non-Fcmp).
    let mut f5 = make_fn(&[types::I8, types::I64], types::I64);
    let mut fb5 = FunctionBuilderContext::new();
    let mut b5 = FunctionBuilder::new(&mut f5, &mut fb5);
    let (p0b, pm1, pb, pn) = (
        b5.create_block(),
        b5.create_block(),
        b5.create_block(),
        b5.create_block(),
    );
    b5.append_block_params_for_function_params(p0b);
    b5.switch_to_block(p0b);
    let (bp, ix) = (b5.block_params(p0b)[0], b5.block_params(p0b)[1]);
    let z0 = b5.ins().iconst(types::I64, 0);
    let ic = b5.ins().icmp(IntCC::Equal, ix, z0);
    let z8c = b5.ins().iconst(types::I8, 0);
    let sel_p = b5.ins().select(bp, ic, z8c);
    b5.ins().brif(sel_p, pb, &[], pm1, &[]);
    b5.switch_to_block(pm1);
    let sel_ic = b5.ins().select(ic, bp, z8c);
    b5.ins().brif(sel_ic, pb, &[], pn, &[]);
    for blk in [pb, pn] {
        b5.switch_to_block(blk);
        let r = b5.ins().iconst(types::I64, 0);
        b5.ins().return_(&[r]);
    }
    b5.seal_all_blocks();
    b5.finalize(host_cfg());
    optimize_clif_function(&mut f5);

    // 6. Dual escape rejection guards: non-zero select false arm, mismatched lane/const,
    // and b_mid1/b_mid2 with block arguments or multiple predecessors.
    let mut f6 = make_fn(&[types::F64, types::F64], types::I64);
    let mut fb6 = FunctionBuilderContext::new();
    let mut b6 = FunctionBuilder::new(&mut f6, &mut fb6);
    let (e0, e1, e2, e3, e_ret) = (
        b6.create_block(),
        b6.create_block(),
        b6.create_block(),
        b6.create_block(),
        b6.create_block(),
    );
    b6.append_block_params_for_function_params(e0);
    b6.append_block_param(e_ret, types::I64);
    b6.switch_to_block(e0);
    let (q0, q1) = (b6.block_params(e0)[0], b6.block_params(e0)[1]);
    let sp6 = b6.ins().splat(types::F64X2, q0);
    let pk6 = b6.ins().insertlane(sp6, q1, 1);
    let lx0 = b6.ins().extractlane(pk6, 0);
    let lx1 = b6.ins().extractlane(pk6, 1);
    let kc4 = b6.ins().f64const(4.0);
    let kc5 = b6.ins().f64const(5.0);
    let g_a = b6.ins().fcmp(FloatCC::GreaterThan, lx0, kc4);
    let g_b = b6.ins().fcmp(FloatCC::GreaterThan, lx1, kc5);
    let one8 = b6.ins().iconst(types::I8, 1);
    let z8d = b6.ins().iconst(types::I8, 0);
    let sel_nz = b6.ins().select(g_a, g_b, one8);
    b6.ins().brif(sel_nz, e3, &[], e1, &[]);
    b6.switch_to_block(e1);
    let sel_mis = b6.ins().select(g_a, g_b, z8d);
    b6.ins().brif(sel_mis, e3, &[], e2, &[]);
    b6.switch_to_block(e2);
    let v0 = b6.ins().iconst(types::I64, 0);
    b6.ins().brif(g_a, e_ret, &[BlockArg::Value(v0)], e3, &[]);
    b6.switch_to_block(e3);
    let v1 = b6.ins().iconst(types::I64, 1);
    b6.ins().jump(e_ret, &[BlockArg::Value(v1)]);
    b6.switch_to_block(e_ret);
    let rv = b6.block_params(e_ret)[0];
    b6.ins().return_(&[rv]);
    b6.seal_all_blocks();
    b6.finalize(host_cfg());
    optimize_clif_function(&mut f6);
}
