//! Pinned hardware-PMU `1x -> 8x` scaling verification for the pure-Zed `zed/selfhost/kernel`
//! Half-2 evaluator, lazy family, fixpoint, and generator port. All ASTs, sessions, and pre-built
//! structures are constructed strictly outside timed closures.
#![forbid(unsafe_code)]

#[path = "port_kernel_core/support.rs"]
pub mod support;

use support::{JitHarness, Res, TestRes};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box,
    check_scaling,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const SCALING_ENTRY: &str = "
import kernel.tests.probe_eval_scaling.{
  EvalBenchCase,
  LazyBenchHandle,
  eval_case_quadratic,
  eval_case_run,
  eval_lazy_demand_o1,
  make_fam_fold_case,
  make_fix_chain_case,
  make_gen_case,
  make_lazy_handle,
};

/// Pairs a pre-built benchmark case with a quadratic repeat count.
struct QuadArg { c: EvalBenchCase, reps: int }

/// Builds a pre-built `Fam` + `Fold` case outside measurement.
mk_fam_fold(n: int) -> EvalBenchCase = make_fam_fold_case(n);

/// Builds a pre-built `DefinednessFix` chain outside measurement.
mk_fix_chain(n: int) -> EvalBenchCase = make_fix_chain_case(n);

/// Builds a pre-built `Gen` + `Sum` case outside measurement.
mk_gen(n: int) -> EvalBenchCase = make_gen_case(n);

/// Builds a pre-built live lazy `Fam(0..n)` session outside measurement.
mk_lazy(n: int) -> LazyBenchHandle = make_lazy_handle(n);

/// Builds a pre-built quadratic negative-control argument outside measurement.
make_quad_arg(n: int) -> QuadArg = QuadArg(c: make_fam_fold_case(n), reps: n);

/// Runs the quadratic `O(n^2)` negative control.
run_quad_control(q: QuadArg) -> int = eval_case_quadratic(q.c, q.reps);

/// Runs a linear `Fam` + `Fold` evaluation benchmark.
run_fam_fold_linear(c: EvalBenchCase) -> int = eval_case_run(c);

/// Runs a linear `DefinednessFix` dependency chain benchmark.
run_fix_chain_linear(c: EvalBenchCase) -> int = eval_case_run(c);

/// Runs a linear `Gen` + `Sum` evaluation benchmark.
run_gen_linear(c: EvalBenchCase) -> int = eval_case_run(c);

/// Runs an `O(1)` allocating demand lookup on a pre-built lazy `Fam(0..n)`.
run_lazy_demand_o1(h: LazyBenchHandle) -> int = eval_lazy_demand_o1(h);

/// Unused package entry point.
main() -> int = 0;
";

const SCALING_QUERY_ENTRY: &str = "
import kernel.family_ops.{is_contiguous_int_interval};
import kernel.value_coll_sort.{val_family_get};
import kernel.value_types.{
  FamilyEntry, IntRange, ValArena, ValId, int_range_is_unbounded, val_arena_new, val_get, val_i64,
};
import num.int.{int_from_zed};
import num.int.convert.{int_to_i64};

/// Pre-built concrete sorted family handle for closure-free `O(log n)` lookup and `O(1)` checks.
struct ConcreteQueryHandle { va: ValArena, entries: [FamilyEntry], target_key: ValId }

/// Pre-built finite integer range handle for closure-free `O(1)` zero-allocation unboundedness checks.
struct RangeQueryHandle { range: IntRange }

/// Builds a contiguous sorted concrete family of `n` integer keys outside measurement.
mk_conc_q(n: int) -> ConcreteQueryHandle {
  st = loop i {
    initial .va = val_arena_new();
    initial .es: [FamilyEntry] = [];
    while i < n;
    (va1, kv) = val_i64(va, i);
    (va2, vv) = val_i64(va1, i * 5 + 3);
    va' = va2;
    es' = es.push(FamilyEntry(key: kv, val: vv));
  };
  (va3, tk) = val_i64(st.va, n - 2);
  ConcreteQueryHandle(va: va3, entries: st.es, target_key: tk)
}

/// Builds a finite integer range `0..<n` outside measurement.
mk_unb_q(n: int) -> RangeQueryHandle = RangeQueryHandle(
  range: IntRange(start: int_from_zed(0), end: int_from_zed(n), inclusive: false),
);

/// Runs an `O(log n)` binary-search lookup on a pre-built concrete family (`val_family_get`).
run_concrete_lookup_log(h: ConcreteQueryHandle) -> int = match val_family_get(
  h.va,
  h.entries,
  h.target_key,
) {
  #none -> -1,
  v -> match val_get(h.va, v) { #int(n) -> int_to_i64(n) else #none -> -1, _ -> -2 },
};

/// Runs an `O(1)` contiguous-interval check on a pre-built concrete family (`is_contiguous_int_interval`).
run_contiguous_interval_o1(h: ConcreteQueryHandle) -> int = if is_contiguous_int_interval(
  h.va,
  h.entries,
) then 1 else 0;

/// Runs an `O(1)` zero-allocation boundedness check on a pre-built range (`int_range_is_unbounded`).
run_range_unbounded_o1(h: RangeQueryHandle) -> int = if int_range_is_unbounded(h.range) then 1 else 0;

/// Unused package entry point.
main() -> int = 0;
";

fn func_id(sh: &JitHarness, name: &str) -> Res<zed_zir::FuncId> {
    let sym = sh.unit.interner.get(name).ok_or("missing entry")?;
    let index = sh
        .unit
        .residual()
        .ok_or("missing residual")?
        .residual_module
        .funcs
        .values()
        .position(|f| f.name == sym)
        .ok_or("missing residual function")?;
    Ok(zed_zir::FuncId(u32::try_from(index)?))
}

fn call_i64(
    sh: &JitHarness,
    func: zed_zir::FuncId,
    rt: &mut RtContext,
    arg: &OwnedWord,
    want: i64,
    failed: &mut bool,
) -> i64 {
    let Ok(value) = sh.jit.call_func_owned(func, rt, &[arg]) else {
        *failed = true;
        return 0;
    };
    let observed = value
        .as_ref(&rt.heap)
        .ok()
        .and_then(|r| r.as_int())
        .unwrap_or_else(|| {
            *failed = true;
            0
        });
    if observed != want {
        *failed = true;
    }
    if rt.heap.release(value).is_err() {
        *failed = true;
    }
    black_box(observed)
}

#[test]
fn pinned_kernel_eval_scaling() -> TestRes {
    let sh = JitHarness::compile("kernel_eval_scaling", SCALING_ENTRY)?;
    let sh_q = JitHarness::compile("kernel_eval_scaling_query", SCALING_QUERY_ENTRY)?;
    let mut rt = RtContext::default();
    let mut rt_q = RtContext::default();

    // Pre-build all 1x and 8x evaluator inputs strictly outside timed closures.
    let mk_fam = func_id(&sh, "mk_fam_fold")?;
    let mk_fix = func_id(&sh, "mk_fix_chain")?;
    let mk_gen = func_id(&sh, "mk_gen")?;
    let mk_lazy = func_id(&sh, "mk_lazy")?;
    let mk_quad = func_id(&sh, "make_quad_arg")?;
    let mk_conc_q = func_id(&sh_q, "mk_conc_q")?;
    let mk_unb_q = func_id(&sh_q, "mk_unb_q")?;

    let fam_s = sh
        .jit
        .call_func_owned(mk_fam, &mut rt, &[&OwnedWord::int(32)])?;
    let fam_l = sh
        .jit
        .call_func_owned(mk_fam, &mut rt, &[&OwnedWord::int(256)])?;
    let fix_s = sh
        .jit
        .call_func_owned(mk_fix, &mut rt, &[&OwnedWord::int(16)])?;
    let fix_l = sh
        .jit
        .call_func_owned(mk_fix, &mut rt, &[&OwnedWord::int(128)])?;
    let gen_s = sh
        .jit
        .call_func_owned(mk_gen, &mut rt, &[&OwnedWord::int(32)])?;
    let gen_l = sh
        .jit
        .call_func_owned(mk_gen, &mut rt, &[&OwnedWord::int(256)])?;
    let lazy_s = sh
        .jit
        .call_func_owned(mk_lazy, &mut rt, &[&OwnedWord::int(64)])?;
    let lazy_l = sh
        .jit
        .call_func_owned(mk_lazy, &mut rt, &[&OwnedWord::int(512)])?;
    let conc_s = sh_q
        .jit
        .call_func_owned(mk_conc_q, &mut rt_q, &[&OwnedWord::int(64)])?;
    let conc_l = sh_q
        .jit
        .call_func_owned(mk_conc_q, &mut rt_q, &[&OwnedWord::int(512)])?;
    let unb_s = sh_q
        .jit
        .call_func_owned(mk_unb_q, &mut rt_q, &[&OwnedWord::int(64)])?;
    let unb_l = sh_q
        .jit
        .call_func_owned(mk_unb_q, &mut rt_q, &[&OwnedWord::int(512)])?;
    let quad_s = sh
        .jit
        .call_func_owned(mk_quad, &mut rt, &[&OwnedWord::int(8)])?;
    let quad_l = sh
        .jit
        .call_func_owned(mk_quad, &mut rt, &[&OwnedWord::int(64)])?;

    struct ScalingSpec<'a> {
        name: &'static str,
        small_n: usize,
        inputs: [&'a OwnedWord; 2],
        wants: [i64; 2],
        kind: u8,
        query_harness: bool,
    }

    // kind: 0 = O(n) MustAllocate, 1 = O(log n) <= 2.0x, 2 = O(1) MustAllocate <= 1.5x,
    //       3 = O(1) ExpectZero <= 1.5x, 4 = O(n^2) negative control (WorkLimitExceeded).
    let specs: &[ScalingSpec<'_>] = &[
        ScalingSpec {
            name: "run_fam_fold_linear",
            small_n: 32,
            inputs: [&fam_s, &fam_l],
            wants: [1520, 98_176],
            kind: 0,
            query_harness: false,
        },
        ScalingSpec {
            name: "run_fix_chain_linear",
            small_n: 16,
            inputs: [&fix_s, &fix_l],
            wants: [16, 128],
            kind: 0,
            query_harness: false,
        },
        ScalingSpec {
            name: "run_gen_linear",
            small_n: 32,
            inputs: [&gen_s, &gen_l],
            wants: [528, 32_896],
            kind: 0,
            query_harness: false,
        },
        ScalingSpec {
            name: "run_concrete_lookup_log",
            small_n: 64,
            inputs: [&conc_s, &conc_l],
            wants: [313, 2553],
            kind: 1,
            query_harness: true,
        },
        ScalingSpec {
            name: "run_contiguous_interval_o1",
            small_n: 64,
            inputs: [&conc_s, &conc_l],
            wants: [1, 1],
            kind: 2,
            query_harness: true,
        },
        ScalingSpec {
            name: "run_lazy_demand_o1",
            small_n: 64,
            inputs: [&lazy_s, &lazy_l],
            wants: [97, 769],
            kind: 2,
            query_harness: false,
        },
        ScalingSpec {
            name: "run_range_unbounded_o1",
            small_n: 64,
            inputs: [&unb_s, &unb_l],
            wants: [0, 0],
            kind: 3,
            query_harness: true,
        },
        ScalingSpec {
            name: "run_quad_control",
            small_n: 8,
            inputs: [&quad_s, &quad_l],
            wants: [736, 391_168],
            kind: 4,
            query_harness: false,
        },
    ];

    for spec in specs {
        let &ScalingSpec {
            name,
            small_n,
            inputs,
            wants,
            kind,
            query_harness,
        } = spec;
        let (harness, ctx) = if query_harness {
            (&sh_q, &mut rt_q)
        } else {
            (&sh, &mut rt)
        };
        let func = func_id(harness, name)?;
        let mut failed = false;
        let run = check_scaling(
            name,
            small_n,
            3,
            |n| {
                let idx = usize::from(n != small_n);
                (inputs[idx], wants[idx])
            },
            |&(arg, want)| call_i64(harness, func, ctx, arg, want, &mut failed),
        );
        assert!(!failed, "[{name}] benchmark entry failed during sampling");
        if kind == 4 {
            assert!(
                matches!(run, Err(BenchError::WorkLimitExceeded { .. })),
                "[{name}] quadratic control did not fail with WorkLimitExceeded: {run:?}"
            );
            eprintln!("{name}: negative control caught WorkLimitExceeded as required");
            continue;
        }
        let report = run?;
        eprintln!(
            "{name} {:?} work {} -> {} ({:.3}x), bytes {} -> {} ({:?})",
            report.metric,
            report.work_small,
            report.work_large,
            report.work_ratio,
            report.bytes_small,
            report.bytes_large,
            report.bytes_ratio
        );
        if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
            assert_eq!(report.metric, WorkMetric::RetiredInstructions);
        }
        match kind {
            0 => {
                report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(
                    report.work_ratio <= 9.0,
                    "[{name}] work ratio {:.3}x > 9.0x",
                    report.work_ratio
                );
                assert!(
                    report.bytes_ratio.is_some_and(|r| r <= 9.0),
                    "[{name}] bytes ratio {:?} > 9.0x",
                    report.bytes_ratio
                );
            }
            1 => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })?;
                if report.bytes_small > 0 || report.bytes_large > 0 {
                    report.assert_bytes(BytesExpectation::MustAllocate)?;
                    assert!(
                        report.bytes_ratio.is_some_and(|r| r <= 2.0),
                        "[{name}] bytes ratio {:?} > 2.0x",
                        report.bytes_ratio
                    );
                } else {
                    report.assert_bytes(BytesExpectation::ExpectZero)?;
                }
            }
            2 => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
                report.assert_bytes(BytesExpectation::MustAllocate)?;
                assert!(
                    report.bytes_ratio.is_some_and(|r| r <= 1.5),
                    "[{name}] bytes ratio {:?} > 1.5x",
                    report.bytes_ratio
                );
            }
            _ => {
                report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
                report.assert_bytes(BytesExpectation::ExpectZero)?;
            }
        }
    }

    for word in [
        fam_s, fam_l, fix_s, fix_l, gen_s, gen_l, lazy_s, lazy_l, quad_s, quad_l,
    ] {
        rt.heap.release(word).map_err(|e| format!("{e:?}"))?;
    }
    for word in [conc_s, conc_l, unb_s, unb_l] {
        rt_q.heap.release(word).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "leaked RtHeap after eval scaling"
    );
    assert_eq!(
        rt_q.heap.live_objects(),
        0,
        "leaked query RtHeap after eval scaling"
    );
    Ok(())
}
