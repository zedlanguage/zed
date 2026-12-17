//! Slice C2 soundness & regression tests for top-level `ssa_*.rs` and `jit_*.rs`.
//!
//! Covers:
//! 1. `jit_move.rs`: `call_by_name_move` releases all `JitArg::Move` heap words on
//!    lookup failure (`live_objects() == 0`).
//! 2. `ssa_rpc_split.rs`: `RpcNativeClientJit::{call_rpc_owned, encode_frame_owned,
//!    decode_frame_owned}` reject foreign-heap `OwnedWord`s without UAF or leaks.
//! 3. Arithmetic trap safety: `i64::MIN / -1`, `i64::MIN % -1`, div/mod by `0`,
//!    out-of-range shifts (`-1`, `64`, `1 << 63`), NaN/`-0.0`/`Inf` float ops, and
//!    float-to-int conversions through Cranelift JIT.
//! 4. `jit_config.rs` `compile_for_target`, `ssa_resource.rs` `ResourceNativeJit`,
//!    and Perceus RC conservation (`ctx.heap.live_objects() == 0`).

use std::error::Error;

use zed_codegen::ssa_resource::ResourceNativeJit;
use zed_codegen::ssa_rpc_split::{RpcDecodeSpec, RpcNativeClientJit};
use zed_codegen::strategy::TargetSpec;
use zed_codegen::{AtomTable, JitArg, JitConfig, JitModule, OptLevel};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext, Word, tag};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, plan_module_rc,
    verify_rc_balance,
};

type TestRes = Result<(), Box<dyn Error>>;

#[expect(
    unsafe_code,
    reason = "test helper wrapping a freshly allocated RtHeap word into OwnedWord"
)]
fn alloc_flat_i64(ctx: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let w = ctx.heap.alloc_flat_i64(vals, vals.len())?;
    // SAFETY: `w` was freshly allocated on `ctx.heap` with `rc == 1`.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, w)? })
}

#[expect(
    unsafe_code,
    reason = "test helper wrapping a freshly allocated UTF-8 string into OwnedWord"
)]
fn alloc_str(ctx: &mut RtContext, s: &str) -> Result<OwnedWord, Box<dyn Error>> {
    let w = ctx.heap.alloc_rope_str(s)?;
    // SAFETY: `w` was freshly allocated on `ctx.heap` with `rc == 1`.
    Ok(unsafe { OwnedWord::from_raw_word(&ctx.heap, w)? })
}

fn compile_binary_prim(
    interner: &mut Interner,
    atoms: AtomTable,
    name: &str,
    op: PrimOp,
    lhs_ty: ZirType,
    rhs_ty: ZirType,
    out_ty: ZirType,
) -> Result<(JitModule, zed_zir::FuncId), Box<dyn Error>> {
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let sym = interner.intern(name);
    let (fid, reg, ps) = b.begin_function(
        sym,
        &[
            ParamSpec::new(EdgeFact::typed(lhs_ty)),
            ParamSpec::new(EdgeFact::typed(rhs_ty)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, out) = b.emit_prim(reg, op, &[ps[0], ps[1]], EdgeFact::typed(out_ty), sp)?;
    b.set_region_results(reg, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    verify_rc_balance(&m, &rc)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;
    Ok((jit, fid))
}

#[test]
fn call_by_name_move_releases_moved_args_on_unknown_symbol() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let f_sym = interner.intern("existing_fn");
    let missing_sym = interner.intern("nonexistent_fn");
    let (fid, reg, _) = b.begin_function(f_sym, &[], true, sp)?;
    b.set_entry(fid);
    let (_, c) = b.emit_const(
        reg,
        ConstVal::Int(Int::from(7)),
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(reg, &[c])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let mut ctx = RtContext::default();
    let a1 = alloc_flat_i64(&mut ctx, &[10, 20, 30])?;
    let a2 = alloc_flat_i64(&mut ctx, &[40, 50])?;
    assert_eq!(ctx.heap.live_objects(), 2);

    let mut args = [JitArg::Move(a1), JitArg::Move(a2)];
    let res = jit.call_by_name_move(missing_sym, &mut ctx, &mut args);
    assert!(
        res.is_err(),
        "unknown function lookup must fail with CodegenError"
    );
    assert_eq!(
        ctx.heap.live_objects(),
        0,
        "call_by_name_move must release every JitArg::Move on lookup failure"
    );
    Ok(())
}

#[test]
fn rpc_native_client_rejects_foreign_heap_words_without_leak() -> TestRes {
    let rpc = RpcNativeClientJit::compile(OptLevel::Fast)?;
    let mut ctx_a = RtContext::default();
    let mut ctx_b = RtContext::default();

    let route_a = alloc_str(&mut ctx_a, "svc.echo")?;
    let digest_a = alloc_str(&mut ctx_a, "deadbeef")?;
    let payload_a = alloc_str(&mut ctx_a, "hello")?;
    let foreign_b = alloc_str(&mut ctx_b, "foreign_heap_payload")?;

    assert!(
        rpc.call_rpc_owned(&mut ctx_a, &route_a, &digest_a, &foreign_b, true)
            .is_err(),
        "call_rpc_owned must reject foreign-heap payload"
    );
    assert!(
        rpc.encode_frame_owned(&mut ctx_a, 1, 1, &digest_a, &route_a, &foreign_b)
            .is_err(),
        "encode_frame_owned must reject foreign-heap payload"
    );
    let spec = RpcDecodeSpec {
        expected_kind: 1,
        last_nonce: 0,
        as_utf8: true,
    };
    assert!(
        rpc.decode_frame_owned(&mut ctx_a, spec, &digest_a, &route_a, &foreign_b)
            .is_err(),
        "decode_frame_owned must reject foreign-heap frame"
    );

    ctx_a.heap.release(route_a)?;
    ctx_a.heap.release(digest_a)?;
    ctx_a.heap.release(payload_a)?;
    ctx_b.heap.release(foreign_b)?;
    assert_eq!(ctx_a.heap.live_objects(), 0);
    assert_eq!(ctx_b.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn arithmetic_trap_boundaries_never_sigfpe_or_leak() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    let (jit_div, f_div) = compile_binary_prim(
        &mut interner,
        atoms,
        "div_dyn",
        PrimOp::Div,
        ZirType::Unknown,
        ZirType::Unknown,
        ZirType::Unknown,
    )?;
    let (jit_mod, f_mod) = compile_binary_prim(
        &mut interner,
        atoms,
        "mod_dyn",
        PrimOp::Mod,
        ZirType::Unknown,
        ZirType::Unknown,
        ZirType::Unknown,
    )?;
    let (jit_shl, f_shl) = compile_binary_prim(
        &mut interner,
        atoms,
        "shl_dyn",
        PrimOp::Shl,
        ZirType::Unknown,
        ZirType::Unknown,
        ZirType::Unknown,
    )?;
    let (jit_shr, f_shr) = compile_binary_prim(
        &mut interner,
        atoms,
        "shr_dyn",
        PrimOp::Shr,
        ZirType::Unknown,
        ZirType::Unknown,
        ZirType::Unknown,
    )?;

    let mut ctx = RtContext::default();
    let min_w = OwnedWord::int(i64::MIN);
    let neg1 = OwnedWord::int(-1);
    let zero = OwnedWord::int(0);
    let one = OwnedWord::int(1);
    let sixty3 = OwnedWord::int(63);
    let sixty4 = OwnedWord::int(64);

    // i64::MIN / -1 promotes to BigInt (or overflow-safe Word), never SIGFPE.
    let q_min = jit_div.call_func_owned(f_div, &mut ctx, &[&min_w, &neg1])?;
    assert_ne!(q_min.tag(), tag::ATOM, "i64::MIN / -1 must not fail");
    ctx.heap.release(q_min)?;

    // i64::MIN % -1 never traps with SIGFPE (returns 0 or domain-error atom).
    let r_min = jit_mod.call_func_owned(f_mod, &mut ctx, &[&min_w, &neg1])?;
    assert!(
        r_min.as_raw_word() == Word::int(0) || r_min.tag() == tag::ATOM,
        "unexpected i64::MIN % -1 result: {:?}",
        r_min.as_raw_word()
    );
    ctx.heap.release(r_min)?;

    // Division and modulo by 0 return failure atom, never SIGFPE.
    let div0 = jit_div.call_func_owned(f_div, &mut ctx, &[&one, &zero])?;
    assert_eq!(div0.tag(), tag::ATOM);
    ctx.heap.release(div0)?;
    let mod0 = jit_mod.call_func_owned(f_mod, &mut ctx, &[&one, &zero])?;
    assert_eq!(mod0.tag(), tag::ATOM);
    ctx.heap.release(mod0)?;

    // Out-of-range shifts (64, -1) and signed overflow (1 << 63) never mask via x86 & 63.
    let shl_ovf = jit_shl.call_func_owned(f_shl, &mut ctx, &[&one, &sixty3])?;
    assert_ne!(
        shl_ovf.as_raw_word(),
        Word::int(i64::MIN),
        "1 << 63 must not silently wrap to i64::MIN"
    );
    ctx.heap.release(shl_ovf)?;

    let shl_64 = jit_shl.call_func_owned(f_shl, &mut ctx, &[&one, &sixty4])?;
    assert_ne!(
        shl_64.as_raw_word(),
        Word::int(1),
        "1 << 64 must not mask shift count to 0"
    );
    ctx.heap.release(shl_64)?;

    let shr_64 = jit_shr.call_func_owned(f_shr, &mut ctx, &[&min_w, &sixty4])?;
    assert_ne!(
        shr_64.as_raw_word(),
        Word::int(i64::MIN),
        "i64::MIN >> 64 must not mask shift count to 0"
    );
    ctx.heap.release(shr_64)?;

    let shl_neg = jit_shl.call_func_owned(f_shl, &mut ctx, &[&one, &neg1])?;
    assert_eq!(shl_neg.tag(), tag::ATOM);
    ctx.heap.release(shl_neg)?;

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn float_nan_signed_zero_and_f64_to_int_edge_cases() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);

    let (jit_eq, f_eq) = compile_binary_prim(
        &mut interner,
        atoms,
        "feq",
        PrimOp::Eq,
        ZirType::F64,
        ZirType::F64,
        ZirType::Bool,
    )?;
    let (jit_lt, f_lt) = compile_binary_prim(
        &mut interner,
        atoms,
        "flt",
        PrimOp::Lt,
        ZirType::F64,
        ZirType::F64,
        ZirType::Bool,
    )?;

    let mut ctx = RtContext::default();
    let nan_w = OwnedWord::f64(f64::NAN);
    let pos0 = OwnedWord::f64(0.0);
    let neg0 = OwnedWord::f64(-0.0);
    let inf_w = OwnedWord::f64(f64::INFINITY);

    // IEEE 754: NaN != NaN, !(NaN < Inf), -0.0 == +0.0.
    let nan_eq = jit_eq.call_func_owned(f_eq, &mut ctx, &[&nan_w, &nan_w])?;
    assert_eq!(nan_eq.as_raw_word(), Word::bool(false));
    let nan_lt = jit_lt.call_func_owned(f_lt, &mut ctx, &[&nan_w, &inf_w])?;
    assert_eq!(nan_lt.as_raw_word(), Word::bool(false));
    let zero_eq = jit_eq.call_func_owned(f_eq, &mut ctx, &[&neg0, &pos0])?;
    assert_eq!(zero_eq.as_raw_word(), Word::bool(true));

    // Float -> Int conversion on NaN/Inf fails cleanly without trapping.
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let sym = interner.intern("f_to_i");
    let (fid, reg, ps) = b.begin_function(
        sym,
        &[ParamSpec::new(EdgeFact::typed(ZirType::F64))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, out) = b.emit_prim(
        reg,
        PrimOp::CastToInt,
        &[ps[0]],
        EdgeFact::typed(ZirType::Unknown),
        sp,
    )?;
    b.set_region_results(reg, &[out])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit_conv = JitModule::compile(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
    )?;

    let c_ok = jit_conv.call_func_owned(fid, &mut ctx, &[&OwnedWord::f64(-42.9)])?;
    assert_eq!(c_ok.as_raw_word(), Word::int(-42));
    let c_nan = jit_conv.call_func_owned(fid, &mut ctx, &[&nan_w])?;
    assert_eq!(c_nan.tag(), tag::ATOM);
    let c_inf = jit_conv.call_func_owned(fid, &mut ctx, &[&inf_w])?;
    assert_eq!(c_inf.tag(), tag::ATOM);
    ctx.heap.release(c_ok)?;
    ctx.heap.release(c_nan)?;
    ctx.heap.release(c_inf)?;

    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn compile_for_target_and_resource_native_jit_conserve_rc() -> TestRes {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();
    let sym = interner.intern("add_two");
    let (fid, reg, ps) = b.begin_function(
        sym,
        &[
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
            ParamSpec::new(EdgeFact::typed(ZirType::Int)),
        ],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, sum) = b.emit_prim(
        reg,
        PrimOp::Add,
        &[ps[0], ps[1]],
        EdgeFact::typed(ZirType::Int),
        sp,
    )?;
    b.set_region_results(reg, &[sum])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let spec = TargetSpec::default().single_core();
    let jit = JitModule::compile_for_target(
        &m,
        &rc,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms,
        },
        None,
        &spec,
    )?;

    let mut ctx = RtContext::default();
    let out = jit.call_func_owned(fid, &mut ctx, &[&OwnedWord::int(19), &OwnedWord::int(23)])?;
    assert_eq!(out.as_raw_word(), Word::int(42));
    ctx.heap.release(out)?;

    let res_jit = ResourceNativeJit::compile(OptLevel::Speed)?;
    let ok_w = res_jit.run_early_return(&mut ctx, 99, false);
    assert_eq!(ok_w, Word::int(99));
    let fail_w = res_jit.run_early_return(&mut ctx, 99, true);
    assert_eq!(fail_w.tag(), tag::ATOM);
    let mut batch_ctx = RtContext::default();
    let closed = res_jit.run_resource_batch(&mut batch_ctx, 16);
    assert_eq!(closed, 16);
    assert_eq!(batch_ctx.heap.live_objects(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
