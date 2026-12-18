//! Unit tests for profitability-guided counted `Theta` loop unrolling (`2x`/`4x`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_intern::Interner;
use zed_num::Int;
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType,
    validate_module,
};

use super::{LoopUnrollConfig, unroll_counted_loops, unroll_counted_loops_validated};

type Res = Result<(), Box<dyn Error>>;
const SP: Span = Span::synthetic();

fn fi() -> EdgeFact {
    EdgeFact::typed(ZirType::Int)
}
fn fb() -> EdgeFact {
    EdgeFact::typed(ZirType::Bool)
}
fn farr_int() -> EdgeFact {
    EdgeFact::typed(ZirType::Array(Box::new(ZirType::Int)))
}

fn build_counted_sum_module(
    extra_adds: usize,
    stride: i64,
    with_push: bool,
) -> Result<ZirModule, Box<dyn Error>> {
    let mut it = Interner::new();
    let mut b = ModuleBuilder::new();
    let fname = it.intern("counted_sum");
    let (root, rp) = b.create_region(
        RegionKind::Function,
        &[ParamSpec::new(fi()), ParamSpec::new(farr_int())],
    )?;
    let (_, c0) = b.emit_const(root, ConstVal::Int(Int::from(0)), fi(), SP)?;

    let specs = if with_push {
        vec![
            ParamSpec::new(fi()),
            ParamSpec::new(fi()),
            ParamSpec::new(farr_int()),
        ]
    } else {
        vec![ParamSpec::new(fi()), ParamSpec::new(fi())]
    };
    let (tb, tp) = b.create_region(RegionKind::ThetaBody, &specs)?;
    let (_, cstep) = b.emit_const(tb, ConstVal::Int(Int::from(stride)), fi(), SP)?;
    let (_, iv_next) = b.emit_prim(tb, PrimOp::Add, &[tp[0], cstep], fi(), SP)?;
    let (_, cont) = b.emit_prim(tb, PrimOp::Lt, &[iv_next, rp[0]], fb(), SP)?;
    let mut acc = tp[1];
    let (_, elem) = b.emit_prim(tb, PrimOp::ArrayGet, &[rp[1], tp[0]], fi(), SP)?;
    acc = b.emit_prim(tb, PrimOp::Add, &[acc, elem], fi(), SP)?.1;
    for _ in 0..extra_adds {
        acc = b.emit_prim(tb, PrimOp::Add, &[acc, cstep], fi(), SP)?.1;
    }
    if with_push {
        let (_, pushed) = b.emit_prim(tb, PrimOp::ArrayPush, &[tp[2], acc], farr_int(), SP)?;
        b.set_region_results(tb, &[cont, iv_next, acc, pushed])?;
        let (_, outs) = b.emit_theta(root, tb, &[c0, c0, rp[1]], &[fi(), fi(), farr_int()], SP)?;
        b.set_region_results(root, &[outs[1]])?;
    } else {
        b.set_region_results(tb, &[cont, iv_next, acc])?;
        let (_, outs) = b.emit_theta(root, tb, &[c0, c0], &[fi(), fi()], SP)?;
        b.set_region_results(root, &[outs[1]])?;
    }
    b.add_function(fname, root, true, SP)?;
    Ok(b.finish())
}

#[test]
fn unrolls_small_body_4x_and_medium_body_2x() -> Res {
    let mut m4 = build_counted_sum_module(0, 1, false)?;
    let rep4 = unroll_counted_loops(&mut m4, &LoopUnrollConfig::release())?;
    assert!(rep4.changed());
    assert_eq!(rep4.loops_unrolled_4x, 1);
    assert_eq!(rep4.loops_unrolled_2x, 0);
    validate_module(&m4)?;

    // 22 extra adds + 5 base nodes = 27 nodes -> in (20..=40) -> 2x unroll
    let mut m2 = build_counted_sum_module(22, 1, false)?;
    let rep2 = unroll_counted_loops(&mut m2, &LoopUnrollConfig::release())?;
    assert!(rep2.changed());
    assert_eq!(rep2.loops_unrolled_4x, 0);
    assert_eq!(rep2.loops_unrolled_2x, 1);
    validate_module(&m2)?;
    Ok(())
}

#[test]
fn fail_closed_on_large_body_non_unit_stride_alloc_and_growth_cap() -> Res {
    // > 40 nodes -> skipped
    let mut m_big = build_counted_sum_module(40, 1, false)?;
    let r_big = unroll_counted_loops(&mut m_big, &LoopUnrollConfig::release())?;
    assert!(!r_big.changed());
    assert_eq!(r_big.loops_skipped, 1);

    // Non-unit stride (i' = i + 2) -> skipped
    let mut m_stride = build_counted_sum_module(0, 2, false)?;
    let r_stride = unroll_counted_loops(&mut m_stride, &LoopUnrollConfig::release())?;
    assert!(!r_stride.changed());
    assert_eq!(r_stride.loops_skipped, 1);

    // Allocating ArrayPush inside body -> skipped
    let mut m_push = build_counted_sum_module(0, 1, true)?;
    let r_push = unroll_counted_loops(&mut m_push, &LoopUnrollConfig::release())?;
    assert!(!r_push.changed());
    assert_eq!(r_push.loops_skipped, 1);

    // Tight growth cap -> skipped
    let mut m_cap = build_counted_sum_module(0, 1, false)?;
    let cap_cfg = LoopUnrollConfig {
        max_module_growth_nodes: 10,
        ..LoopUnrollConfig::release()
    };
    let r_cap = unroll_counted_loops(&mut m_cap, &cap_cfg)?;
    assert!(!r_cap.changed());
    assert_eq!(r_cap.loops_skipped, 1);

    // Disabled config -> no-op
    let mut m_dis = build_counted_sum_module(0, 1, false)?;
    let r_dis = unroll_counted_loops(&mut m_dis, &LoopUnrollConfig::disabled())?;
    assert!(!r_dis.changed());
    assert_eq!(r_dis.loops_inspected, 0);

    // Validated convenience wrapper
    let mut m_val = build_counted_sum_module(0, 1, false)?;
    let r_val = unroll_counted_loops_validated(&mut m_val);
    assert_eq!(r_val.loops_unrolled_4x, 1);
    validate_module(&m_val)?;
    Ok(())
}

#[test]
fn unrolled_bulk_plus_epilogue_iteration_count_is_exact_for_all_bounds() {
    let bounds: &[i64] = &[-5, -1, 0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 17, 1000];
    for &u in &[2_i64, 4_i64] {
        for &n in bounds {
            // Original do-while Theta starting at i0 = 0
            let orig_iters = {
                let mut i = 0_i64;
                let mut steps = 0_i64;
                loop {
                    steps += 1;
                    i += 1;
                    if !(i < n) {
                        break;
                    }
                }
                (steps, i)
            };
            // Unrolled bulk (i + u <= n) + exact scalar epilogue (!has_bulk || i_mid < n)
            let unrolled_iters = {
                let mut i = 0_i64;
                let mut steps = 0_i64;
                let has_bulk = i + u <= n;
                if has_bulk {
                    loop {
                        steps += u;
                        i += u;
                        if !(i + u <= n) {
                            break;
                        }
                    }
                }
                let need_rem = !has_bulk || i < n;
                if need_rem {
                    loop {
                        steps += 1;
                        i += 1;
                        if !(i < n) {
                            break;
                        }
                    }
                }
                (steps, i)
            };
            assert_eq!(orig_iters, unrolled_iters, "mismatch for u={u}, n={n}");
        }
    }
}
