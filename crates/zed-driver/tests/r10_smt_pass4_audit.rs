//! Offline Z3 SMT Soundness Audit & Superoptimization Synthesis (Pass 4):
//! - Bug 1 regression (`ssa_range_opt::try_emit_gamma_range_check` purity / RC guard)
//! - Bug 2 regression (`vmap_batch_lift::strides` `shl >= 63` negative-stride guard)
//! - Pass 4 Z3-proven rules (`Or(Le, Gt)`, `Or(Le, Ge)`, congruence-zero `BitAnd`,
//!   non-negative `Shr -> ushr`, same-SSA self-identity/self-cancellation)
//! - 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`)
//!   with `live_objects() == 0` and negative controls.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_codegen::ssa_prim::prim_opcode;
use zed_codegen::ssa_range_opt::{RangeCheckPlan, fuse_range_bounds, is_congruent_zero_bitmask};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, RunConfig, compile_source, run_jit,
    verify_differential,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::vmap_batch_lift::{BatchLiftConfig, plan_batch_lifts};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    Congruence, ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionKind, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn assert_4way_parity(name: &str, src: &str, expected: &str) -> TestRes {
    let compiled = compile_source(&format!("{name}.zed"), src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "unexpected diagnostics for {name}:\n{}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let jit_out = run_jit(&compiled, &RunConfig::default(), None)?;
    assert_eq!(jit_out.live_objects, 0, "heap leak in {name}");

    let speed = verify_differential(name, src, &OracleConfig::default())?;
    let fast = verify_differential(
        &format!("{name}_fast"),
        src,
        &OracleConfig {
            opt_level: OptLevel::Fast,
            enable_proof_opts: false,
            ..OracleConfig::default()
        },
    )?;
    assert_eq!(speed.max_check_executions, 1);
    assert!(speed.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert_eq!(speed.kernel_canonical, expected);
    assert_eq!(speed.jit_pre_pe_canonical, expected);
    assert_eq!(speed.jit_post_pe_canonical, expected);
    assert_eq!(speed.aot_canonical, expected);
    assert_eq!(fast.kernel_canonical, expected);
    assert_eq!(fast.aot_canonical, expected);
    Ok(())
}

#[test]
fn unit_fuse_range_bounds_or_le_gt_ge_and_negative_controls() {
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, -5, PrimOp::Gt, 5),
        Some(RangeCheckPlan {
            base: -4,
            width: 9,
            inclusive: true,
            outside: true,
        })
    );
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, 0, PrimOp::Ge, 10),
        Some(RangeCheckPlan {
            base: 1,
            width: 9,
            inclusive: false,
            outside: true,
        })
    );
    let p_gt = fuse_range_bounds(false, PrimOp::Le, i64::MIN, PrimOp::Gt, 0).expect("valid");
    let p_ge = fuse_range_bounds(false, PrimOp::Le, -1, PrimOp::Ge, i64::MAX).expect("valid");
    for x in [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX] {
        let (lo_min, hi_max) = (i64::MIN, i64::MAX);
        let lhs_gt = x <= lo_min || x > 0;
        let rhs_gt = x.wrapping_sub(p_gt.base).cast_unsigned() > p_gt.width;
        assert_eq!(lhs_gt, rhs_gt, "Or(Le,Gt) mismatch at x={x}");

        let lhs_ge = x <= -1 || x >= hi_max;
        let rhs_ge = x.wrapping_sub(p_ge.base).cast_unsigned() >= p_ge.width;
        assert_eq!(lhs_ge, rhs_ge, "Or(Le,Ge) mismatch at x={x}");
    }
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, i64::MAX, PrimOp::Gt, i64::MAX),
        None
    );
    assert_eq!(
        fuse_range_bounds(false, PrimOp::Le, i64::MAX, PrimOp::Ge, i64::MAX),
        None
    );
    assert_eq!(fuse_range_bounds(false, PrimOp::Le, 5, PrimOp::Gt, 5), None);
    assert_eq!(fuse_range_bounds(false, PrimOp::Le, 5, PrimOp::Ge, 4), None);
}

#[test]
fn unit_congruent_zero_bitmask_and_negative_controls() {
    assert!(is_congruent_zero_bitmask(0, 0, 2));
    assert!(is_congruent_zero_bitmask(1, 0, 2));
    assert!(is_congruent_zero_bitmask(7, 0, 8));
    assert!(is_congruent_zero_bitmask(5, 0, 8));
    assert!(is_congruent_zero_bitmask(i64::MAX, 0, 1i128 << 63));
    assert!(!is_congruent_zero_bitmask(7, 1, 8));
    assert!(!is_congruent_zero_bitmask(3, 0, 6));
    assert!(!is_congruent_zero_bitmask(1, 0, 1));
    assert!(!is_congruent_zero_bitmask(1, 0, 0));
    assert!(!is_congruent_zero_bitmask(8, 0, 8));
    assert!(!is_congruent_zero_bitmask(-1, 0, 8));
    assert!(!is_congruent_zero_bitmask(1, 0, 1i128 << 64));
}

#[test]
fn bug1_gamma_range_check_preserves_heap_rc_and_branch_effects_4way() -> TestRes {
    let src = r#"
helper(x: int) -> bool = x <= 10;

check_alloc_in_branch(x: int) -> bool =
    if x >= 0 {
        xs = [1, 2, 3];
        if xs.len == 3 then x <= 10 else false
    } else {
        false
    };

check_call_in_branch(x: int) -> bool =
    if x >= 0 {
        helper(x)
    } else {
        false
    };

main() -> int {
    a = if check_alloc_in_branch(5) then 1 else 0;
    b = if check_alloc_in_branch(15) then 2 else 0;
    c = if check_alloc_in_branch(-1) then 4 else 0;
    d = if check_call_in_branch(10) then 8 else 0;
    e = if check_call_in_branch(11) then 16 else 0;
    a + b + c + d + e
}
"#;
    assert_4way_parity("smt_pass4_bug1_gamma_purity", src, "int:9")
}

#[test]
fn pass4_rules_4way_differential_parity_and_boundaries() -> TestRes {
    let src = r#"
outside_le_gt(x: int) -> bool = x <= 10 || x > 50;
outside_le_ge(x: int) -> bool = x <= 0 || x >= 100;

self_identities(x: int) -> int {
    z1 = x - x;
    z2 = bitXor(x, x);
    i1 = bitAnd(x, x);
    i2 = bitOr(x, x);
    z1 + z2 + (i1 - i2)
}

nonneg_shr(n: int[0..=1000000]) -> int = shr(n, 3);

main() -> int {
    r1 = if outside_le_gt(10) then 1 else 0;
    r2 = if outside_le_gt(11) then 2 else 0;
    r3 = if outside_le_gt(51) then 4 else 0;
    r4 = if outside_le_ge(0) then 8 else 0;
    r5 = if outside_le_ge(99) then 16 else 0;
    r6 = if outside_le_ge(100) then 32 else 0;
    s0 = self_identities(42) + self_identities(-999999);
    sh = nonneg_shr(64);
    r1 + r2 + r3 + r4 + r5 + r6 + s0 + sh
}
"#;
    assert_4way_parity("smt_pass4_rules_4way", src, "int:53")
}

#[test]
fn pass4_congruence_zero_bitmask_and_self_cancel_zir_jit() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let name = interner.intern("cong_zero_mask");
    let mut b = ModuleBuilder::new();
    let i64_iv = Some(IntInterval::closed(
        Int::from(-10_000i64),
        Int::from(10_000i64),
    ));
    let f_congruent_8 = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        is_bottom: false,
        interval: i64_iv.clone(),
        congruence: Some(Congruence {
            rem: Int::from(0i64),
            modulus: Int::from(8i64),
        }),
        finite_set: None,
    });
    let f_int = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary {
        is_bottom: false,
        interval: i64_iv,
        congruence: None,
        finite_set: None,
    });
    let (fid, rid, ps) = b.begin_function(name, &[ParamSpec::new(f_congruent_8)], true, sp)?;
    b.set_entry(fid);
    let (_, c7) = b.emit_const(rid, ConstVal::Int(Int::from(7i64)), f_int.clone(), sp)?;
    let (_, masked) = b.emit_prim(rid, PrimOp::BitAnd, &[ps[0], c7], f_int.clone(), sp)?;
    let (_, self_sub) = b.emit_prim(rid, PrimOp::Sub, &[ps[0], ps[0]], f_int.clone(), sp)?;
    let (_, self_xor) = b.emit_prim(rid, PrimOp::BitXor, &[ps[0], ps[0]], f_int.clone(), sp)?;
    let (_, self_and) = b.emit_prim(rid, PrimOp::BitAnd, &[ps[0], ps[0]], f_int.clone(), sp)?;
    let (_, self_or) = b.emit_prim(rid, PrimOp::BitOr, &[ps[0], ps[0]], f_int.clone(), sp)?;
    let (_, diff) = b.emit_prim(rid, PrimOp::Sub, &[self_and, self_or], f_int.clone(), sp)?;
    let (_, s1) = b.emit_prim(rid, PrimOp::Add, &[masked, self_sub], f_int.clone(), sp)?;
    let (_, s2) = b.emit_prim(rid, PrimOp::Add, &[s1, self_xor], f_int.clone(), sp)?;
    let (_, out) = b.emit_prim(rid, PrimOp::Add, &[s2, diff], f_int, sp)?;
    b.set_region_results(rid, &[out])?;
    let module = b.finish();
    let rc_plan = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    for k in [-64i64, -8, 0, 8, 1024] {
        let arg = OwnedWord::int(k);
        let res = jit.call_func_owned(fid, &mut ctx, &[&arg])?;
        assert_eq!(res.as_int(), Some(0), "expected 0 for congruent x={k}");
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn bug2_vmap_batch_lift_rejects_shl_63_negative_stride_overflow() -> TestRes {
    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let name = interner.intern("shl63_stride");
    let mut b = ModuleBuilder::new();
    let f_arr = EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)));
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let (fid, root, ps) = b.begin_function(
        name,
        &[ParamSpec::new(f_arr), ParamSpec::new(f_int.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0i64)), f_int.clone(), sp)?;
    let (_, c1) = b.emit_const(root, ConstVal::Int(Int::from(1i64)), f_int.clone(), sp)?;
    let (_, c63) = b.emit_const(root, ConstVal::Int(Int::from(63i64)), f_int.clone(), sp)?;
    let (obody, oparams) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int.clone())])?;
    let (ibody, iparams) =
        b.create_region(RegionKind::ThetaBody, &[ParamSpec::new(f_int.clone())])?;
    // Inner index: (b << 63) + j — previously yielded negative stride i64::MIN!
    let (_, shifted_b) = b.emit_prim(ibody, PrimOp::Shl, &[oparams[0], c63], f_int.clone(), sp)?;
    let (_, idx) = b.emit_prim(
        ibody,
        PrimOp::Add,
        &[shifted_b, iparams[0]],
        f_int.clone(),
        sp,
    )?;
    let (_, _rd) = b.emit_prim(ibody, PrimOp::ArrayGet, &[ps[0], idx], f_int.clone(), sp)?;
    let (_, next_j) = b.emit_prim(ibody, PrimOp::Add, &[iparams[0], c1], f_int.clone(), sp)?;
    let (_, icond) = b.emit_prim(ibody, PrimOp::Lt, &[next_j, ps[1]], f_bool.clone(), sp)?;
    b.set_region_results(ibody, &[icond, next_j])?;
    let (_, _inner_outs) = b.emit_theta(obody, ibody, &[c0], std::slice::from_ref(&f_int), sp)?;
    let (_, next_b) = b.emit_prim(obody, PrimOp::Add, &[oparams[0], c1], f_int.clone(), sp)?;
    let (_, ocond) = b.emit_prim(obody, PrimOp::Lt, &[next_b, ps[1]], f_bool, sp)?;
    b.set_region_results(obody, &[ocond, next_b])?;
    let (_, outer_outs) = b.emit_theta(root, obody, &[c0], &[f_int], sp)?;
    b.set_region_results(root, &[outer_outs[0]])?;
    let module = b.finish();

    let report = plan_batch_lifts(&module, &BatchLiftConfig::default())?;
    assert!(
        report.plans.is_empty(),
        "Shl(..., 63) must NOT produce a negative-stride LiftPlan, got: {:?}",
        report.plans
    );
    Ok(())
}

#[test]
fn bug3_f32_boxed_flag_preserves_ieee_f32_rounding() -> TestRes {
    for op in [
        PrimOp::Abs,
        PrimOp::Pow,
        PrimOp::Not,
        PrimOp::Xor,
        PrimOp::BitNot,
    ] {
        assert!(prim_opcode(op).is_ok());
    }
    for op in [
        PrimOp::TupleMake,
        PrimOp::AtomTag,
        PrimOp::RecordMake,
        PrimOp::ArrayPush,
        PrimOp::MapMake,
        PrimOp::MapContains,
        PrimOp::SetRemove,
        PrimOp::BytesConcat,
        PrimOp::RangeGet,
        PrimOp::Discard,
        PrimOp::SeqConcat,
        PrimOp::SeqRangeSummary,
        PrimOp::JoinNWay,
        PrimOp::StrFromCodepoint,
        PrimOp::StrByteLen,
        PrimOp::StrLower,
        PrimOp::StoreOp,
    ] {
        assert!(prim_opcode(op).is_err());
    }

    let sp = Span::synthetic();
    let mut interner = Interner::new();
    let f32_name = interner.intern("f32_boxed_add");
    let mut b = ModuleBuilder::new();
    let f_f32 = EdgeFact::typed(ZirType::F32);
    let (fid, rid, ps) = b.begin_function(
        f32_name,
        &[ParamSpec::new(f_f32.clone()), ParamSpec::new(f_f32.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, sum) = b.emit_prim(rid, PrimOp::Add, &[ps[0], ps[1]], f_f32, sp)?;
    b.set_region_results(rid, &[sum])?;
    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    for enable_proof_opts in [false, true] {
        let jit = JitModule::compile(
            &m,
            &rc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts,
                ..JitConfig::default()
            },
        )?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let a = OwnedWord::f64(16_777_216.0);
        let one = OwnedWord::f64(1.0);
        let out = jit.call_func_owned(fid, &mut ctx, &[&a, &one])?;
        assert_eq!(out.as_f64(), Some(16_777_216.0), "opts={enable_proof_opts}");
        assert_eq!(ctx.heap.live_objects(), 0);
    }
    Ok(())
}
