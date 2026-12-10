#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for `zed/selfhost/codegen/` Shard 3
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) Wasm WAT function lowering (`N -> 8N` nodes).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `FuelSccPlan` call-graph Tarjan SCC (`N -> 8N` funcs).
//! 3. Linear `O(N)` (`<= 9.0x`, `ExpectZero`) `validate_trmc_hole_ops` fast path + `O(N)` `validate_lowering_plan`.
//! 4. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `target_profile` table lookup.
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_codegen_s3/helpers.rs"]
mod helpers;

use std::error::Error;

use helpers::{Oracle, bytes_val};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_driver::kernel_to_word;
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, ZirType, encode_binary,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const LINEAR_GLUE: &str = r#"//! Linear scaling probes for Shard 3 Wasm lowering, Fuel SCC, TRMC validation, and Strategy.
import codegen.s3_core.abi.{atom_table_default};
import codegen.s3_core.zir_nav.{s3_func_at};
import codegen.ssa_lower_fuel.scc.{fuel_limits_insert, fuel_limits_new, fuel_scc_plan_build};
import codegen.strategy.catalog.{LoweringPassId};
import codegen.strategy.profiles.{target_profile};
import codegen.strategy.validate.{validate_lowering_plan};
import codegen.wasm.lower.{wasm_emit_func};
import intern.interner.{interner_new};
import zir.codec_bin.{decode_binary};
import zir.ir.{ZirModule};
import zir.rc_insert.{plan_module_rc};
import zir.rc_model.{ModuleRcPlan};

/// Decodes a binary ZIR fixture and computes its RC plan outside the measured closure.
bench_dec_zir(bs: [int]) -> (ZirModule, ModuleRcPlan) | #none = match decode_binary(bs, interner_new()) {
  #err(_) -> #none,
  fx -> match plan_module_rc(fx[1]) {
    #err(_) -> #none,
    #ok(rc) -> (fx[1], rc),
  },
};

/// Measures `O(N)` `wasm_emit_func` directly over a pre-decoded `N`-node function body.
probe_wasm_scale(fx: (ZirModule, ModuleRcPlan) | #none) -> int = match fx {
  #none -> -1,
  pair -> {
    (zir, rc) = pair;
    body = s3_func_at(zir, 0).body;
    match wasm_emit_func(zir, rc, 0, body, atom_table_default(), [], #none) {
      #ok(ef) -> ef.wat.byte_len,
      #err(_) -> -1,
    }
  },
};

/// Measures `O(V + E)` `fuel_scc_plan_build` over a pre-decoded `N`-function call graph.
probe_fuel_scc_scale(fx: (ZirModule, ModuleRcPlan) | #none) -> int = match fx {
  #none -> -1,
  pair -> {
    fl = fuel_limits_insert(fuel_limits_new(), 0, 50);
    fuel_scc_plan_build(pair[0], fl).effective.limit_keys.len
  },
};

/// Builds an `N`-pass valid lowering pipeline outside the measured closure.
bench_passes(n: int) -> [LoweringPassId] = loop i {
  initial .out: [LoweringPassId] = [];
  while i < n;
  out' = out.push(#clifPreopt);
}.out;

/// Measures `O(N)` `validate_lowering_plan` over pre-built pass slice.
probe_strategy_scale(passes: [LoweringPassId]) -> int = match validate_lowering_plan(
  target_profile(#x86_64Avx2),
  passes,
  false,
) {
  #ok(p) -> p.passes.len,
  #err(_) -> -1,
};

/// Entry point.
main() -> int {
  1
}
"#;

/// Separate minimal module with zero indirect calls so `trmc_module_has_hole_op` allocates `0` bytes.
const TRMC_GLUE: &str = r#"//! Zero-allocation linear `trmc_module_has_hole_op` fast-path probe.
import codegen.trmc_validate.{trmc_module_has_hole_op};
import zir.ir.{Node, ZirModule, zir_module_new};
import zir.ir_ops.{IdSpan};

/// Builds a hole-free `n`-node `ZirModule` outside the measured closure with zero indirect calls.
bench_make_trmc_zir(n: int) -> ZirModule {
  nodes = loop i {
    initial .out: [Node] = [];
    while i < n;
    out' = out.push(
      Node(region: 0, kind: #prim(#add), inputs: IdSpan(start: 0, len: 0), outputs: IdSpan(start: 0, len: 0)),
    );
  }.out;
  zir_module_new() with { nodes = nodes }
}

/// Measures `O(N)` zero-allocation `trmc_module_has_hole_op` fast path over a pre-built `ZirModule`.
probe_trmc_scale(zir: ZirModule) -> int = if trmc_module_has_hole_op(zir) { -1 } else { zir.nodes.len + 1 };

/// Entry point.
main() -> int {
  1
}
"#;

const CONST_LOOKUP_GLUE: &str = r#"//! Zero-allocation `O(1)` target-profile lookup probe.
import codegen.tests_s3.probe_strategy.{probe_strategy_profile_bits};

/// `O(1)` zero-allocation SIMD lane-bit query for target code `k mod 12`.
probe_const_target(k: int) -> int = probe_strategy_profile_bits(k mod 12);

/// Entry point.
main() -> int {
  1
}
"#;

fn build_chain_func_zir_wire(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let (fid, body, _) = b.begin_function(it.intern("main"), &[], true, sp)?;
    let (_, one) = b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
    let mut acc = one;
    for _ in 0..n {
        acc = b
            .emit_prim(body, PrimOp::Add, &[acc, one], int_f.clone(), sp)?
            .1;
    }
    b.set_region_results(body, &[acc])?;
    b.set_entry(fid);
    Ok(encode_binary(&b.finish(), &it)?)
}

fn build_cycle_zir_wire(n: usize) -> Result<Vec<u8>, Box<dyn Error>> {
    let mut it = Interner::new();
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int);
    let mut b = ModuleBuilder::new();
    let mut funcs = Vec::with_capacity(n);
    let int_param = ParamSpec::new(int_f.clone());
    for i in 0..n {
        let name = if i == 0 {
            it.intern("main")
        } else {
            it.intern(&format!("f{i}"))
        };
        let params: &[ParamSpec] = if i == 0 {
            &[]
        } else {
            std::slice::from_ref(&int_param)
        };
        funcs.push(b.begin_function(name, params, i == 0, sp)?);
    }
    for i in 0..n {
        let (_fid, body, ref ps) = funcs[i];
        let next_fid = funcs[(i + 1) % n].0;
        let arg = if i == 0 {
            b.emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?
                .1
        } else {
            let one = b
                .emit_const(body, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?
                .1;
            b.emit_prim(body, PrimOp::Add, &[ps[0], one], int_f.clone(), sp)?
                .1
        };
        if i + 1 < n {
            let outs = b
                .emit_apply(
                    body,
                    ApplyTarget::Direct(next_fid),
                    &[arg],
                    std::slice::from_ref(&int_f),
                    sp,
                )?
                .1;
            b.set_region_results(body, &[outs[0]])?;
        } else {
            b.set_region_results(body, &[arg])?;
        }
    }
    b.set_entry(funcs[0].0);
    Ok(encode_binary(&b.finish(), &it)?)
}

fn alloc_bytes(rt: &mut RtContext, bytes: &[u8]) -> Result<OwnedWord, Box<dyn Error>> {
    Ok(kernel_to_word(rt, &bytes_val(bytes))?)
}

fn measure(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> Result<ScalingReport, Box<dyn Error>> {
    let sym = sh.sym(fn_name)?;
    let pick = |n: usize| if n == small_n { args[0] } else { args[1] };
    let reps = if cfg!(debug_assertions) { 3 } else { 5 };
    let rep = check_scaling(label, small_n, reps, pick, |a| {
        let v = sh
            .call_sym_owned(sym, rt, a)
            .ok()
            .and_then(|out| {
                let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                let _ = rt.heap.release(out);
                iv
            })
            .unwrap_or(-1);
        assert!(v > 0, "{fn_name} returned {v}");
        black_box(v)
    })?;
    assert!(
        rep.work_ratio < HARD_CAP,
        "{label} work {:.2}x >= {HARD_CAP}x",
        rep.work_ratio
    );
    Ok(rep)
}

fn check_linear(
    sh: &Oracle,
    rt: &mut RtContext,
    label: &str,
    fn_name: &str,
    small_n: usize,
    args: [&[&OwnedWord]; 2],
) -> BenchRes {
    let rep = measure(sh, rt, label, fn_name, small_n, args)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        !rep.above_preferred && rep.work_ratio <= PREFERRED,
        "{label} work {:.2}x > {PREFERRED}x",
        rep.work_ratio
    );
    if let Some(b) = rep.bytes_ratio {
        assert!(b <= PREFERRED, "{label} bytes {b:.2}x > {PREFERRED}x");
    }
    Ok(())
}

fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> BenchRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "Perceus RC leak");
    Ok(())
}

#[test]
fn scaling_codegen_s3_wasm_fuel_trmc_and_strategy_linear() -> BenchRes {
    let small_n = if cfg!(debug_assertions) { 8 } else { 16 };
    let sh = Oracle::compile_staged(
        "s3_linear",
        LINEAR_GLUE,
        &[
            "bench_dec_zir",
            "bench_passes",
            "probe_wasm_scale",
            "probe_fuel_scc_scale",
            "probe_strategy_scale",
        ],
    )?;
    let trmc_sh = Oracle::compile_staged(
        "s3_trmc",
        TRMC_GLUE,
        &["bench_make_trmc_zir", "probe_trmc_scale"],
    )?;
    let mut rt = RtContext::default();
    let dec_sym = sh.sym("bench_dec_zir")?;
    let w_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let wb_s = alloc_bytes(&mut rt, &build_chain_func_zir_wire(w_n)?)?;
    let wb_l = alloc_bytes(&mut rt, &build_chain_func_zir_wire(w_n * 8)?)?;
    let wf_s = sh.call_sym_owned(dec_sym, &mut rt, &[&wb_s])?;
    let wf_l = sh.call_sym_owned(dec_sym, &mut rt, &[&wb_l])?;
    check_linear(
        &sh,
        &mut rt,
        "codegen_s3_wasm_lower_linear",
        "probe_wasm_scale",
        w_n,
        [&[&wf_s][..], &[&wf_l][..]],
    )?;

    let bs_s = alloc_bytes(&mut rt, &build_cycle_zir_wire(small_n)?)?;
    let bs_l = alloc_bytes(&mut rt, &build_cycle_zir_wire(small_n * 8)?)?;
    let fx_s = sh.call_sym_owned(dec_sym, &mut rt, &[&bs_s])?;
    let fx_l = sh.call_sym_owned(dec_sym, &mut rt, &[&bs_l])?;
    check_linear(
        &sh,
        &mut rt,
        "codegen_s3_fuel_scc_linear",
        "probe_fuel_scc_scale",
        small_n,
        [&[&fx_s][..], &[&fx_l][..]],
    )?;

    let trmc_n = if cfg!(debug_assertions) { 64 } else { 128 };
    let trmc_mk_sym = trmc_sh.sym("bench_make_trmc_zir")?;
    let tf_s = trmc_sh.call_sym_owned(trmc_mk_sym, &mut rt, &[&OwnedWord::int(trmc_n as i64)])?;
    let tf_l = trmc_sh.call_sym_owned(
        trmc_mk_sym,
        &mut rt,
        &[&OwnedWord::int((trmc_n * 8) as i64)],
    )?;
    let trmc_rep = measure(
        &trmc_sh,
        &mut rt,
        "codegen_s3_trmc_validate_linear",
        "probe_trmc_scale",
        trmc_n,
        [&[&tf_s][..], &[&tf_l][..]],
    )?;
    trmc_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    trmc_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(trmc_rep.work_ratio <= PREFERRED);

    let p_n = if cfg!(debug_assertions) { 16 } else { 32 };
    let ps_sym = sh.sym("bench_passes")?;
    let p_s = sh.call_sym_owned(ps_sym, &mut rt, &[&OwnedWord::int(p_n as i64)])?;
    let p_l = sh.call_sym_owned(ps_sym, &mut rt, &[&OwnedWord::int((p_n * 8) as i64)])?;
    check_linear(
        &sh,
        &mut rt,
        "codegen_s3_strategy_validate_linear",
        "probe_strategy_scale",
        p_n,
        [&[&p_s][..], &[&p_l][..]],
    )?;
    release_all(
        &mut rt,
        vec![
            wb_s, wb_l, wf_s, wf_l, tf_s, tf_l, bs_s, bs_l, fx_s, fx_l, p_s, p_l,
        ],
    )
}

#[test]
fn scaling_codegen_s3_target_profile_constant_expect_zero() -> BenchRes {
    let sh = Oracle::compile_staged("s3_const", CONST_LOOKUP_GLUE, &["probe_const_target"])?;
    let mut rt = RtContext::default();
    let a_s = OwnedWord::int(0);
    let a_l = OwnedWord::int(1);
    let rep = measure(
        &sh,
        &mut rt,
        "codegen_s3_target_profile_o1",
        "probe_const_target",
        64,
        [&[&a_s][..], &[&a_l][..]],
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![a_s, a_l])
}

#[test]
fn scaling_codegen_s3_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_cg_s3_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r8_cg_s3_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r8_cg_s3_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
