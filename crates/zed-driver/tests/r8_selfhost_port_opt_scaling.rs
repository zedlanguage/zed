#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for the `zed/selfhost/opt/` port
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Covers:
//! 1. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) constant folding over a `ZirGraph` chain (`32 -> 256`).
//! 2. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) canonical balanced-tree `fold_f64` (`64 -> 512`).
//! 3. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `EGraph` hashconsed DAG insertion + rebuild (`32 -> 256`).
//! 4. Linear `O(N)` (`<= 9.0x`, `MustAllocate`) `symbolic.simplify` over a linear add chain (`32 -> 256`).
//! 5. Constant `O(1)` (`<= 1.5x`, `ExpectZero`) `strategy` pass index & complexity lookup.
//! 6. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail loudly.

#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/corpus.rs"]
mod corpus;
#[expect(dead_code, reason = "shared test helper module")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod helpers;

use std::error::Error;

use corpus::Oracle;
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const HARD_CAP: f64 = 10.5;
const PREFERRED: f64 = 9.0;

const FOLD_GLUE: &str = r#"//! Linear-scaling probes for `opt.lib.fold_constants` and `opt.fold_plan_exec.fold_f64`.
import opt.fold_plan.{FoldPlan, fold_plan_new};
import opt.fold_plan_exec.{fold_f64, opt_f64_none};
import opt.lib.{fold_constants};
import zir.rc_plan.{ZirGraph, ZirNode, ZirRegion};

/// Builds a `ZirGraph` chain of `n` additions outside the measured closure.
bench_build_graph(n: int) -> ZirGraph = {
  nodes = loop i {
    initial .acc: [ZirNode] = [ZirNode(op: #constI64(1), inputs: [])];
    while i < n;
    acc' = acc.push(ZirNode(op: #addI64, inputs: [i, 0]));
  }.acc;
  ZirGraph(regions: [ZirRegion(nodes:, result: #some(n))])
};

/// Measures `fold_constants` over a pre-built `ZirGraph`.
probe_fold_constants(g: ZirGraph) -> int = match fold_constants(g) {
  #invalidZir(_) -> -1,
  #invalidCert(_) -> -1,
  out -> out.graph.regions.len + out.cert.steps.len,
};

/// Builds a canonical `f64` addition `FoldPlan` outside the measured closure.
bench_f64_plan() -> FoldPlan | #none = match fold_plan_new(#add, #f64, #auto, #bitIdentical) {
  #unsupportedCombiner(_, _) -> #none,
  #policyRejected(_, _, _, _) -> #none,
  #carrierMismatch(_, _) -> #none,
  p -> p,
};

/// Builds an `[f64]` array of `n` ones outside the measured closure.
bench_f64_vals(n: int) -> [f64] = loop i {
  initial .acc: [f64] = [];
  while i < n;
  acc' = acc.push(1.0);
}.acc;

/// Measures `fold_f64` over a pre-built plan and array.
probe_fold_f64(plan: FoldPlan | #none, vals: [f64]) -> int = match plan {
  #none -> -1,
  p -> match fold_f64(p, vals, opt_f64_none()) {
    #unsupportedCombiner(_, _) -> -1,
    #policyRejected(_, _, _, _) -> -1,
    #carrierMismatch(_, _) -> -1,
    res -> if res.has_val && res.val > 0.0 then vals.len else -1,
  },
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

const EG_SYM_GLUE: &str = r#"//! Linear-scaling probes for `opt.egraph` and `opt.symbolic`.
import opt.egraph.{egraph_add, egraph_counts, egraph_rebuild};
import opt.egraph.core.{eg_with_capacity};
import opt.egraph.node.{eac_add, enode_ac_multi, enode_const_int, enode_var};
import opt.egraph.node_limits.{egraph_limits_default};
import opt.symbolic.{sym_default_budget, sym_new_arena, sym_simplify};
import opt.symbolic.arena.{SymArena, sym_add, sym_int, sym_var};
import opt.symbolic.assumptions.{BinderAssumptions, binder_assumptions_from_specs};
import opt.symbolic.types.{carrier_int};

/// Pre-built symbolic expression input pair `(arena, root)`.
struct SymBenchInput { arena: SymArena, root: int, assump: BinderAssumptions }

/// Measures inserting `n` hashconsed nodes into a pre-sized `EGraph` followed by `egraph_rebuild`.
probe_egraph_dag(n: int) -> int = {
  eg0 = eg_with_capacity(n + 4, egraph_limits_default()).eg;
  r0 = egraph_add(eg0, enode_var(0));
  r1 = egraph_add(r0.eg, enode_const_int(1));
  built = loop i {
    initial .eg = r1.eg;
    initial .cur = r0.id;
    while i < n;
    nxt = egraph_add(eg, enode_ac_multi(eac_add(), [cur, r1.id]));
    eg' = nxt.eg;
    cur' = nxt.id;
  };
  reb = egraph_rebuild(built.eg);
  counts = egraph_counts(reb.eg);
  counts[1]
};

/// Builds a linear symbolic add-zero chain of `n` nodes outside the measured closure.
bench_build_sym(n: int) -> SymBenchInput = {
  a0 = sym_new_arena();
  (a1, x) = sym_var(a0, 0, carrier_int());
  (a2, z) = sym_int(a1, 0);
  built = loop i {
    initial .ar = a2;
    initial .cur = x;
    while i < n;
    (ar2, nid) = sym_add(ar, cur, z);
    ar' = ar2;
    cur' = nid;
  };
  SymBenchInput(arena: built.ar, root: built.cur, assump: binder_assumptions_from_specs([]))
};

/// Measures `sym_simplify` over a pre-built symbolic arena and root.
probe_sym_simplify(inp: SymBenchInput) -> int = {
  out = sym_simplify(inp.arena, inp.root, inp.assump, 0, sym_default_budget());
  if out.result.expr >= 0 then out.arena.nodes.len else -1
};

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

/// Separate minimal module with zero heap allocation so `O(1)` lookup allocates `0` bytes.
const CONST_GLUE: &str = r#"//! `O(1)` zero-allocation `opt.strategy.types` pass index lookup probe.
import opt.strategy.types.{ClassicalPassId, classical_pass_index};

/// `O(1)` zero-allocation pass-index lookup on `id`.
probe_pass_index(id: ClassicalPassId) -> int = classical_pass_index(id) + 1;

/// Returns a sample `ClassicalPassId` outside the measured closure.
bench_pass_id(n: int) -> ClassicalPassId = if n < 100 then #licm else #loopVectorize;

/// Entry point required by the workspace loader.
main() -> int {
  1
}
"#;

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
    eprintln!(
        "[r8_selfhost_port_opt_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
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
fn scaling_opt_fold_constants_and_fold_f64_linear_must_allocate() -> BenchRes {
    let small_g = if cfg!(debug_assertions) { 16 } else { 32 };
    let small_f = if cfg!(debug_assertions) { 32 } else { 64 };
    let sh = Oracle::compile_staged(
        "scaling_fold",
        FOLD_GLUE,
        &[
            "bench_build_graph",
            "probe_fold_constants",
            "bench_f64_plan",
            "bench_f64_vals",
            "probe_fold_f64",
        ],
    )?;
    let mut rt = RtContext::default();
    let g_s = sh.call_owned(
        &mut rt,
        "bench_build_graph",
        &[&OwnedWord::int(small_g as i64)],
    )?;
    let g_l = sh.call_owned(
        &mut rt,
        "bench_build_graph",
        &[&OwnedWord::int((small_g * 8) as i64)],
    )?;
    check_linear(
        &sh,
        &mut rt,
        &format!("opt_fold_constants_{small_g}_to_{}", small_g * 8),
        "probe_fold_constants",
        small_g,
        [&[&g_s][..], &[&g_l][..]],
    )?;

    let plan = sh.call_owned(&mut rt, "bench_f64_plan", &[])?;
    let v_s = sh.call_owned(
        &mut rt,
        "bench_f64_vals",
        &[&OwnedWord::int(small_f as i64)],
    )?;
    let v_l = sh.call_owned(
        &mut rt,
        "bench_f64_vals",
        &[&OwnedWord::int((small_f * 8) as i64)],
    )?;
    check_linear(
        &sh,
        &mut rt,
        &format!("opt_fold_f64_tree_{small_f}_to_{}", small_f * 8),
        "probe_fold_f64",
        small_f,
        [&[&plan, &v_s][..], &[&plan, &v_l][..]],
    )?;
    release_all(&mut rt, vec![g_s, g_l, plan, v_s, v_l])
}

#[test]
fn scaling_opt_egraph_and_symbolic_linear_must_allocate() -> BenchRes {
    let small_n = 16;
    let sh = Oracle::compile_staged(
        "scaling_eg_sym",
        EG_SYM_GLUE,
        &["probe_egraph_dag", "bench_build_sym", "probe_sym_simplify"],
    )?;
    let mut rt = RtContext::default();
    let n_s = OwnedWord::int(small_n as i64);
    let n_l = OwnedWord::int((small_n * 8) as i64);
    check_linear(
        &sh,
        &mut rt,
        &format!("opt_egraph_dag_{small_n}_to_{}", small_n * 8),
        "probe_egraph_dag",
        small_n,
        [&[&n_s][..], &[&n_l][..]],
    )?;

    let sym_s = sh.call_owned(&mut rt, "bench_build_sym", &[&n_s])?;
    let sym_l = sh.call_owned(&mut rt, "bench_build_sym", &[&n_l])?;
    check_linear(
        &sh,
        &mut rt,
        &format!("opt_symbolic_simplify_{small_n}_to_{}", small_n * 8),
        "probe_sym_simplify",
        small_n,
        [&[&sym_s][..], &[&sym_l][..]],
    )?;
    release_all(&mut rt, vec![sym_s, sym_l])
}

#[test]
fn scaling_opt_strategy_lookup_constant_expect_zero() -> BenchRes {
    let small_n = 32;
    let large_n = small_n * 8;
    let sh = Oracle::compile_staged(
        "scaling_strategy_const",
        CONST_GLUE,
        &["bench_pass_id", "probe_pass_index"],
    )?;
    let mut rt = RtContext::default();
    let p_s = sh.call_owned(&mut rt, "bench_pass_id", &[&OwnedWord::int(small_n as i64)])?;
    let p_l = sh.call_owned(&mut rt, "bench_pass_id", &[&OwnedWord::int(large_n as i64)])?;
    let rep_c = measure(
        &sh,
        &mut rt,
        &format!("opt_strategy_pass_index_{small_n}_to_{large_n}"),
        "probe_pass_index",
        small_n,
        [&[&p_s][..], &[&p_l][..]],
    )?;
    rep_c.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_c.assert_bytes(BytesExpectation::ExpectZero)?;
    release_all(&mut rt, vec![p_s, p_l])
}

#[test]
fn scaling_opt_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r8_opt_neg_quad",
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
        "r8_opt_neg_alloc",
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
        "r8_opt_neg_sublin",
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
