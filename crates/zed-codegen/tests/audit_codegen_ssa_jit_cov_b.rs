//! Slice C2 (`crates/zed-codegen/src/{ssa_*,jit_*}.rs`) coverage closure suite B:
//! exercises 2D skewed row-ping-pong `Theta` lowering (`ssa_fast_loop_2d_skew`,
//! `ssa_fast_loop_2d_skew_step`, `ssa_fast_loop_2d`, `ssa_fast_loop_2d_plan`,
//! `ssa_fast_loop_2d_inner`) with dynamic & constant bounds, `outer_reads`,
//! `inner_ext_reads`, carried scalars, and `Gamma` inside the inner loop.

use std::error::Error;

use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::Span;
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ParamSpec, PrimOp, RegionId,
    RegionKind, ValueId, ZirType, plan_module_rc,
};

type TestRes = Result<(), Box<dyn Error>>;

fn unk() -> EdgeFact {
    EdgeFact::unknown()
}

fn int_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(0_i64),
        Int::from(1_000_000_i64),
    )))
}

fn bool_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}

fn arr_i64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn cfg_speed(interner: &mut Interner) -> JitConfig {
    JitConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        atoms: AtomTable::from_interner(interner),
    }
}

fn add_fn(
    b: &mut ModuleBuilder,
    sym: SymId,
    params: &[ParamSpec],
    sp: Span,
) -> Result<(RegionId, Vec<ValueId>), Box<dyn Error>> {
    let (reg, p) = b.create_region(RegionKind::Function, params)?;
    let _ = b.add_function(sym, reg, true, sp)?;
    Ok((reg, p))
}

/// Builds a 2D row-ping-pong DP loop eligible for `can_skew_2x`:
///   outer Theta (i = 0..rows, row):
///     ai = ext_a[i]
///     seed = [i + 1]
///     inner Theta (j = 0..cols, out = seed, prev = i + 1):
///       bj = ext_b[j]
///       r0 = row[j]
///       r1 = row[j + 1]
///       cell = if ai == bj { r0 } else { (r1 + prev) + 1 }
///       out' = ArrayPush(out, cell)
///     returns (i + 1, inner_out)
fn build_skew_2d_dp(
    b: &mut ModuleBuilder,
    sym: SymId,
    const_bounds: Option<(i64, i64)>,
    inclusive: bool,
    sp: Span,
) -> TestRes {
    let params = vec![
        ParamSpec::new(arr_i64_f()), // row0
        ParamSpec::new(arr_i64_f()), // ext_a
        ParamSpec::new(arr_i64_f()), // ext_b
        ParamSpec::new(int_f()),     // rows
        ParamSpec::new(int_f()),     // cols
    ];
    let (fn_reg, fp) = add_fn(b, sym, &params, sp)?;
    let (row0, ext_a, ext_b, rows_p, cols_p) = (fp[0], fp[1], fp[2], fp[3], fp[4]);
    let (_, z0) = b.emit_const(fn_reg, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;

    let outer_params = vec![
        ParamSpec::new(int_f()),     // i
        ParamSpec::new(arr_i64_f()), // row
    ];
    let (outer_body, op) = b.create_region(RegionKind::ThetaBody, &outer_params)?;
    let (oi, orow) = (op[0], op[1]);
    let (_, one_o) = b.emit_const(outer_body, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, zero_o) = b.emit_const(outer_body, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, ai) = b.emit_prim(outer_body, PrimOp::ArrayGet, &[ext_a, oi], int_f(), sp)?;
    let (_, seed_val) = b.emit_prim(outer_body, PrimOp::Add, &[oi, one_o], int_f(), sp)?;
    let (_, seed_arr) = b.emit_prim(outer_body, PrimOp::ArrayMake, &[seed_val], arr_i64_f(), sp)?;

    let inner_params = vec![
        ParamSpec::new(int_f()),     // j
        ParamSpec::new(arr_i64_f()), // out
        ParamSpec::new(int_f()),     // prev
    ];
    let (inner_body, ip) = b.create_region(RegionKind::ThetaBody, &inner_params)?;
    let (ij, iout, iprev) = (ip[0], ip[1], ip[2]);
    let (_, one_i) = b.emit_const(inner_body, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, bj) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[ext_b, ij], int_f(), sp)?;
    let (_, r0) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[orow, ij], int_f(), sp)?;
    let (_, j_p1) = b.emit_prim(inner_body, PrimOp::Add, &[ij, one_i], int_f(), sp)?;
    let (_, r1) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[orow, j_p1], int_f(), sp)?;
    let (_, eq) = b.emit_prim(inner_body, PrimOp::Eq, &[ai, bj], bool_f(), sp)?;

    // Gamma choosing between r0 and (r1 + prev) + 1
    let g_params = vec![
        ParamSpec::new(int_f()),
        ParamSpec::new(int_f()),
        ParamSpec::new(int_f()),
    ];
    let (br_f, bfp) = b.create_region(RegionKind::GammaBranch, &g_params)?;
    let (_, one_g) = b.emit_const(br_f, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, s1) = b.emit_prim(br_f, PrimOp::Add, &[bfp[1], bfp[2]], int_f(), sp)?;
    let (_, s2) = b.emit_prim(br_f, PrimOp::Add, &[s1, one_g], int_f(), sp)?;
    b.set_region_results(br_f, &[s2])?;

    let (br_t, btp) = b.create_region(RegionKind::GammaBranch, &g_params)?;
    b.set_region_results(br_t, &[btp[0]])?;

    let (_, g_outs) = b.emit_gamma(
        inner_body,
        eq,
        &[r0, r1, iprev],
        &[br_f, br_t],
        &[int_f()],
        sp,
    )?;
    let cell = g_outs[0];
    let (_, next_out) = b.emit_prim(
        inner_body,
        PrimOp::ArrayPush,
        &[iout, cell],
        arr_i64_f(),
        sp,
    )?;
    let inner_bound = if let Some((_, c)) = const_bounds {
        let (_, cv) = b.emit_const(outer_body, ConstVal::Int(Int::from(c)), int_f(), sp)?;
        cv
    } else {
        cols_p
    };
    let cmp_op = if inclusive { PrimOp::Le } else { PrimOp::Lt };
    let (_, inner_cont) = b.emit_prim(inner_body, cmp_op, &[j_p1, inner_bound], bool_f(), sp)?;
    b.set_region_results(inner_body, &[inner_cont, j_p1, next_out, cell])?;

    let (_, inner_outs) = b.emit_theta(
        outer_body,
        inner_body,
        &[zero_o, seed_arr, seed_val],
        &[int_f(), arr_i64_f(), int_f()],
        sp,
    )?;

    let (_, i_p1) = b.emit_prim(outer_body, PrimOp::Add, &[oi, one_o], int_f(), sp)?;
    let outer_bound = if let Some((r, _)) = const_bounds {
        let (_, rv) = b.emit_const(fn_reg, ConstVal::Int(Int::from(r)), int_f(), sp)?;
        rv
    } else {
        rows_p
    };
    let (_, outer_cont) = b.emit_prim(outer_body, cmp_op, &[i_p1, outer_bound], bool_f(), sp)?;
    b.set_region_results(outer_body, &[outer_cont, i_p1, inner_outs[1]])?;

    let (_, outer_outs) =
        b.emit_theta(fn_reg, outer_body, &[z0, row0], &[int_f(), arr_i64_f()], sp)?;
    let (_, last_idx) = b.emit_const(fn_reg, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, res) = b.emit_prim(
        fn_reg,
        PrimOp::ArrayGet,
        &[outer_outs[1], last_idx],
        unk(),
        sp,
    )?;
    b.set_region_results(fn_reg, &[res])?;
    Ok(())
}

#[test]
fn fast_loop_2d_skew_covers_dyn_const_inclusive_even_odd_and_remainder() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    let s_dyn = interner.intern("dp_skew_dyn");
    let s_const_inc = interner.intern("dp_skew_const_inc");
    build_skew_2d_dp(&mut b, s_dyn, None, false, sp)?;
    build_skew_2d_dp(&mut b, s_const_inc, Some((3, 3)), true, sp)?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    let row0 = ctx.heap.alloc_flat_i64(&[0, 1, 2, 3, 4, 5, 6, 7], 8)?;
    let ext_a = ctx.heap.alloc_flat_i64(&[10, 20, 30, 40, 50, 60], 8)?;
    let ext_b = ctx.heap.alloc_flat_i64(&[10, 25, 30, 45, 50, 65], 8)?;

    // Odd rows (5 -> 2 skewed pairs + 1 remainder), even rows (4 -> 2 skewed pairs), 1 row (fallback).
    for (rows, cols) in [(5_i64, 5_i64), (4, 5), (1, 4), (2, 1)] {
        #[expect(unsafe_code, reason = "calling compiled 2D skewed DP JIT function")]
        // SAFETY: JIT code and heap words are valid in this test context.
        let r = unsafe {
            jit.call_by_name(
                s_dyn,
                &mut ctx,
                &[row0, ext_a, ext_b, Word::int(rows), Word::int(cols)],
            )
        }?;
        assert_eq!(r, Word::int(rows));
    }

    // Const + inclusive bounds (rows=0..=3 -> 4 rows, cols=0..=3 -> 4 cols).
    #[expect(unsafe_code, reason = "calling compiled const-inclusive 2D skewed DP")]
    // SAFETY: JIT code and heap words are valid in this test context.
    let r_inc = unsafe {
        jit.call_by_name(
            s_const_inc,
            &mut ctx,
            &[row0, ext_a, ext_b, Word::int(3), Word::int(3)],
        )
    }?;
    assert_eq!(r_inc, Word::int(4));

    #[expect(unsafe_code, reason = "releasing test arrays")]
    // SAFETY: JIT code and heap words are valid in this test context.
    unsafe {
        let _ = ctx.heap.dec_rc(row0);
        let _ = ctx.heap.dec_rc(ext_a);
        let _ = ctx.heap.dec_rc(ext_b);
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}

fn f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::F64)
}

fn arr_f64_f() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::F64)))
}

#[test]
fn fast_loop_2d_skew_f64_and_offset_reads_and_plan_edges() -> TestRes {
    let mut interner = Interner::new();
    let cfg = cfg_speed(&mut interner);
    let sp = Span::synthetic();
    let mut b = ModuleBuilder::new();

    // 1. FlatF64 2D skewed loop with outer_read at ext_a[i+1] and inner_ext_read at ext_b[j+1]
    //    and carried F64 scalar `prev` -> hits all FlatF64/F64 paths across 2d_skew, 2d_skew_step, 2d, opt_emit!
    let s_f64 = interner.intern("dp_skew_2d_f64");
    let params = vec![
        ParamSpec::new(arr_f64_f()), // row0
        ParamSpec::new(arr_f64_f()), // ext_a
        ParamSpec::new(arr_f64_f()), // ext_b
        ParamSpec::new(int_f()),     // rows
        ParamSpec::new(int_f()),     // cols
    ];
    let (fn_reg, fp) = add_fn(&mut b, s_f64, &params, sp)?;
    let (row0, ext_a, ext_b, rows_p, cols_p) = (fp[0], fp[1], fp[2], fp[3], fp[4]);
    let (_, z0) = b.emit_const(fn_reg, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;

    let (outer_body, op) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(arr_f64_f())],
    )?;
    let (oi, orow) = (op[0], op[1]);
    let (_, one_o) = b.emit_const(outer_body, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, zero_o) = b.emit_const(outer_body, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, i_p1) = b.emit_prim(outer_body, PrimOp::Add, &[oi, one_o], int_f(), sp)?;
    let (_, ai) = b.emit_prim(outer_body, PrimOp::ArrayGet, &[ext_a, i_p1], f64_f(), sp)?;
    let (_, seed_arr) = b.emit_prim(outer_body, PrimOp::ArrayMake, &[ai], arr_f64_f(), sp)?;

    let (inner_body, ip) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(int_f()),
            ParamSpec::new(arr_f64_f()),
            ParamSpec::new(f64_f()),
        ],
    )?;
    let (ij, iout, iprev) = (ip[0], ip[1], ip[2]);
    let (_, one_i) = b.emit_const(inner_body, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, j_p1) = b.emit_prim(inner_body, PrimOp::Add, &[ij, one_i], int_f(), sp)?;
    let (_, bj) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[ext_b, ij], f64_f(), sp)?;
    let (_, r0) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[orow, ij], f64_f(), sp)?;
    let (_, r1) = b.emit_prim(inner_body, PrimOp::ArrayGet, &[orow, j_p1], f64_f(), sp)?;
    let (_, s1) = b.emit_prim(inner_body, PrimOp::Add, &[r0, r1], f64_f(), sp)?;
    let (_, s2) = b.emit_prim(inner_body, PrimOp::Add, &[s1, bj], f64_f(), sp)?;
    let (_, cell) = b.emit_prim(inner_body, PrimOp::Add, &[s2, iprev], f64_f(), sp)?;
    let (_, next_out) = b.emit_prim(
        inner_body,
        PrimOp::ArrayPush,
        &[iout, cell],
        arr_f64_f(),
        sp,
    )?;
    let (_, inner_cont) = b.emit_prim(inner_body, PrimOp::Lt, &[j_p1, cols_p], bool_f(), sp)?;
    b.set_region_results(inner_body, &[inner_cont, j_p1, next_out, cell])?;

    let (_, inner_outs) = b.emit_theta(
        outer_body,
        inner_body,
        &[zero_o, seed_arr, ai],
        &[int_f(), arr_f64_f(), f64_f()],
        sp,
    )?;
    let (_, outer_cont) = b.emit_prim(outer_body, PrimOp::Lt, &[i_p1, rows_p], bool_f(), sp)?;
    b.set_region_results(outer_body, &[outer_cont, i_p1, inner_outs[1]])?;

    let (_, outer_outs) =
        b.emit_theta(fn_reg, outer_body, &[z0, row0], &[int_f(), arr_f64_f()], sp)?;
    let (_, idx0) = b.emit_const(fn_reg, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, res) = b.emit_prim(fn_reg, PrimOp::ArrayGet, &[outer_outs[1], idx0], unk(), sp)?;
    b.set_region_results(fn_reg, &[res])?;

    // 2. Non-skewable 2D loop with inner_ext_read at ext_b[j+1] (max_off=1 -> non-skewed 2D path + F64!)
    let s_f64_ns = interner.intern("dp_nonskew_2d_f64");
    let (fn2, fp2) = add_fn(&mut b, s_f64_ns, &params, sp)?;
    let (_, z2) = b.emit_const(fn2, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (ob2, op2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(arr_f64_f())],
    )?;
    let (_, one2) = b.emit_const(ob2, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, zero2) = b.emit_const(ob2, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, ai2) = b.emit_prim(ob2, PrimOp::ArrayGet, &[fp2[1], op2[0]], f64_f(), sp)?;
    let (_, seed2) = b.emit_prim(ob2, PrimOp::ArrayMake, &[ai2], arr_f64_f(), sp)?;

    let (ib2, ip2) = b.create_region(
        RegionKind::ThetaBody,
        &[ParamSpec::new(int_f()), ParamSpec::new(arr_f64_f())],
    )?;
    let (_, one_i2) = b.emit_const(ib2, ConstVal::Int(Int::from(1_i64)), int_f(), sp)?;
    let (_, jp1_2) = b.emit_prim(ib2, PrimOp::Add, &[ip2[0], one_i2], int_f(), sp)?;
    let (_, bj2) = b.emit_prim(ib2, PrimOp::ArrayGet, &[fp2[2], jp1_2], f64_f(), sp)?;
    let (_, r0_2) = b.emit_prim(ib2, PrimOp::ArrayGet, &[op2[1], ip2[0]], f64_f(), sp)?;
    let (_, c2) = b.emit_prim(ib2, PrimOp::Add, &[r0_2, bj2], f64_f(), sp)?;
    let (_, no2) = b.emit_prim(ib2, PrimOp::ArrayPush, &[ip2[1], c2], arr_f64_f(), sp)?;
    let (_, ic2) = b.emit_prim(ib2, PrimOp::Lt, &[jp1_2, fp2[4]], bool_f(), sp)?;
    b.set_region_results(ib2, &[ic2, jp1_2, no2])?;

    let (_, io2) = b.emit_theta(ob2, ib2, &[zero2, seed2], &[int_f(), arr_f64_f()], sp)?;
    let (_, ip1_2) = b.emit_prim(ob2, PrimOp::Add, &[op2[0], one2], int_f(), sp)?;
    let (_, oc2) = b.emit_prim(ob2, PrimOp::Lt, &[ip1_2, fp2[3]], bool_f(), sp)?;
    b.set_region_results(ob2, &[oc2, ip1_2, io2[1]])?;

    let (_, oo2) = b.emit_theta(fn2, ob2, &[z2, fp2[0]], &[int_f(), arr_f64_f()], sp)?;
    let (_, idx02) = b.emit_const(fn2, ConstVal::Int(Int::from(0_i64)), int_f(), sp)?;
    let (_, res2) = b.emit_prim(fn2, PrimOp::ArrayGet, &[oo2[1], idx02], unk(), sp)?;
    b.set_region_results(fn2, &[res2])?;

    let m = b.finish();
    let rc = plan_module_rc(&m)?;
    let jit = JitModule::compile(&m, &rc, cfg)?;

    let mut ctx = RtContext::new(64);
    let r0 = ctx
        .heap
        .alloc_flat_f64(&[1.0, 2.0, 3.0, 4.0, 5.0, 6.0], 8)?;
    let ea = ctx
        .heap
        .alloc_flat_f64(&[0.5, 1.5, 2.5, 3.5, 4.5, 5.5], 8)?;
    let eb = ctx
        .heap
        .alloc_flat_f64(&[0.25, 0.75, 1.25, 1.75, 2.25, 2.75], 8)?;

    #[expect(unsafe_code, reason = "calling compiled F64 2D skewed & non-skewed DP")]
    {
        // SAFETY: JIT code and heap words are valid in this test context.
        let out1 = unsafe {
            jit.call_by_name(s_f64, &mut ctx, &[r0, ea, eb, Word::int(4), Word::int(4)])
        }?;
        assert_eq!(out1, Word::f64(4.5));
        // SAFETY: JIT code and heap words are valid in this test context.
        let out2 = unsafe {
            jit.call_by_name(
                s_f64_ns,
                &mut ctx,
                &[r0, ea, eb, Word::int(3), Word::int(4)],
            )
        }?;
        assert_eq!(out2, Word::f64(2.5));
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(r0) };
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(ea) };
        // SAFETY: JIT code and heap words are valid in this test context.
        let _ = unsafe { ctx.heap.dec_rc(eb) };
    }
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
