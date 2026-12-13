//! `zed-benchkit` `1x -> 8x` scaling & negative-control gates for the
//! `zed-rt` / `zed/backend/link` / Waves O8-O14 adversarial audit fixes.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box, check_scaling,
    check_scaling_allocating, check_scaling_fresh,
};
use zed_driver::{CompileConfig, RunConfig, compile_source, run_jit};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{InlineSmallConfig, inline_small_helpers};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_doubling_chain_res(depth: usize) -> Result<zed_zir::ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let it = EdgeFact::typed(ZirType::Int);
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let (l_body, lp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
    let (_, c1) = b.emit_const(l_body, ConstVal::Int(Int::from(1)), it.clone(), sp)?;
    let (_, l_add) = b.emit_prim(l_body, PrimOp::Add, &[lp[0], c1], it.clone(), sp)?;
    b.set_region_results(l_body, &[l_add])?;
    let mut prev = b.add_function(interner.intern("f0"), l_body, false, sp)?;
    for k in 1..=depth {
        let (fb, fp) = b.create_region(RegionKind::Function, &[ParamSpec::new(it.clone())])?;
        let (_, a) = b.emit_apply(
            fb,
            ApplyTarget::Direct(prev),
            &[fp[0]],
            std::slice::from_ref(&it),
            sp,
        )?;
        let (_, c) = b.emit_apply(
            fb,
            ApplyTarget::Direct(prev),
            &[fp[0]],
            std::slice::from_ref(&it),
            sp,
        )?;
        let (_, s) = b.emit_prim(fb, PrimOp::Add, &[a[0], c[0]], it.clone(), sp)?;
        b.set_region_results(fb, &[s])?;
        prev = b.add_function(interner.intern(&format!("f{k}")), fb, k == depth, sp)?;
    }
    Ok(b.finish())
}

fn build_doubling_chain(depth: usize) -> Option<zed_zir::ZirModule> {
    build_doubling_chain_res(depth).ok()
}

fn assert_linear(rep: &ScalingReport, expect_bytes: BytesExpectation) -> TestRes {
    eprintln!(
        "[audit_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(expect_bytes)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED_RATIO,
        "{} work ratio {:.2}x > {:.1}x",
        rep.name,
        rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "{} bytes ratio {:.2}x > {:.1}x",
            rep.name,
            br,
            PREFERRED_RATIO
        );
    }
    Ok(())
}

#[test]
fn scaling_inline_small_doubling_chain_linear() -> TestRes {
    let cfg = InlineSmallConfig {
        max_callee_nodes: 8,
        max_caller_growth: 16,
        max_module_growth: 64,
        ..InlineSmallConfig::default()
    };
    let rep = check_scaling_fresh(
        "inline_small_doubling_chain",
        32,
        11,
        build_doubling_chain,
        |mut zir_opt| {
            assert!(zir_opt.is_some());
            if let Some(ref mut zir) = zir_opt {
                let st = inline_small_helpers(zir, &cfg);
                black_box((zir.nodes.len(), st.inlined_calls));
            }
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_scalar_ret_try_reuse_loop_linear() -> TestRes {
    let make_src = |n: usize| {
        format!(
            r#"
bump_pair(x: f64, y: f64, flag: bool) -> (f64, f64) {{
  tmp = if flag then (x + 1.0, y + 2.0) else (x + 3.0, y + 4.0);
  (a, b) = tmp;
  a1 = a + 1.0; a2 = a1 + 1.0; a3 = a2 - 1.0; a4 = a3 + 1.0; a5 = a4 - 1.0;
  a6 = a5 + 1.0; a7 = a6 - 1.0; a8 = a7 + 1.0; a9 = a8 - 1.0; a10 = a9 + 1.0; a11 = a10 - 1.0;
  b1 = b + 2.0; b2 = b1 + 1.0; b3 = b2 - 1.0; b4 = b3 + 1.0; b5 = b4 - 1.0;
  b6 = b5 + 1.0; b7 = b6 - 1.0; b8 = b7 + 1.0; b9 = b8 - 1.0; b10 = b9 + 1.0; b11 = b10 - 1.0;
  (a11, b11)
}}

main() -> f64 {{
  loop i {{
    initial .acc = 0.0;
    while i < {n};
    (qa, qb) = bump_pair(1.0, 2.0, i == 0);
    acc' = acc + qa + qb;
  }}.acc
}}
"#
        )
    };
    let rep = check_scaling_allocating(
        "scalar_ret_try_reuse_loop",
        512,
        9,
        |n| compile_source("sr.zed", &make_src(n), CompileConfig::default()).ok(),
        |comp_opt| {
            assert!(comp_opt.is_some());
            if let Some(comp) = comp_opt {
                let out = run_jit(comp, &RunConfig::default(), None);
                assert!(out.is_ok());
                if let Ok(o) = out {
                    assert_eq!(o.live_objects, 0);
                    black_box(o.canonical);
                }
            }
        },
    )?;
    assert_linear(&rep, BytesExpectation::MustAllocate)
}

#[test]
fn scaling_negative_controls_fail_closed() -> TestRes {
    // 1. Quadratic O(n^2) workload must be rejected by `check_scaling`.
    let quad = check_scaling(
        "neg_ctrl_quadratic",
        128,
        7,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = black_box(acc.wrapping_add((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        quad.is_err(),
        "negative control expected error, got {quad:?}"
    );

    // 2. Allocating closure must fail `BytesExpectation::ExpectZero`.
    let alloc = check_scaling(
        "neg_ctrl_alloc_expect_zero",
        128,
        7,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        alloc.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "negative control expected UnexpectedAllocation"
    );
    Ok(())
}
