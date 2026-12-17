//! Hardware-PMU `1x -> 8x` scaling verification and fail-closed negative controls
//! for Wave Q3 (`design/03-03 §3.4.1`): `for ... where match`, `.partition`,
//! `.whereMap`, KMP `O(n + m)` `indexOfSubseq`, `OrderTable`-folded `O(1)`
//! `isSorted`, and lazy `O(k)` `(0..).takeWhile`.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test wave_q3_coll_part_win_scaling -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{CompileConfig, DiagFormat, MiddleEndLevel, compile_source};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const O1_WORK_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct CompiledHarness {
    jit: JitModule,
    fn_sym: SymId,
}

fn compile_harness(tag: &str, src: &str, fn_name: &str) -> Result<CompiledHarness, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(MiddleEndLevel::Release))?;
    assert!(
        !unit.has_errors(),
        "scaling fixture `{tag}` failed:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    let res = unit.residual().ok_or("missing residual")?;
    let jit_cfg = JitConfig {
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jit_cfg)?;
    let fn_sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}` symbol"))?;
    Ok(CompiledHarness { jit, fn_sym })
}

fn assert_report(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> BenchRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[wave_q3_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(bytes_exp)?;
    rep.assert_work(work_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn q3_for_where_match_linear_scaling() -> BenchRes {
    let src = r#"
mk_events(n: int) -> [#ok(int) | #skip] {
  for i in 0 ..< n { if i mod 2 == 0 { #ok(i) } else { #skip } }
}
run_wm(xs: [#ok(int) | #skip]) -> [int] {
  for e in xs where match { #ok(v) -> v + 1 }
}
main() -> int { 0 }
"#;
    let mk = compile_harness("mk_ev.zed", src, "mk_events")?;
    let run = compile_harness("run_wm.zed", src, "run_wm")?;
    let ctx = RefCell::new(RtContext::new(4096));
    let inputs: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());

    let rep = check_scaling(
        "q3_for_where_match_linear",
        512,
        5,
        |n| {
            let arg = OwnedWord::int(n as i64);
            let arr = mk
                .jit
                .call_by_name_owned(mk.fn_sym, &mut ctx.borrow_mut(), &[&arg])
                .expect("mk_events");
            let idx = inputs.borrow().len();
            inputs.borrow_mut().push(arr);
            idx
        },
        |&idx| {
            let borrowed = inputs.borrow();
            let out = run
                .jit
                .call_by_name_owned(run.fn_sym, &mut ctx.borrow_mut(), &[&borrowed[idx]])
                .expect("run_wm");
            black_box(&out);
            ctx.borrow_mut().heap.release(out).expect("release");
        },
    )?;
    for w in inputs.borrow_mut().drain(..) {
        ctx.borrow_mut().heap.release(w).expect("release");
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn q3_partition_and_where_map_linear_scaling() -> BenchRes {
    let src = r#"
mk_nums(n: int) -> [int] { for i in 0 ..< n { i } }
run_part(xs: [int]) -> ([int], [int]) { xs.partition(v -> v mod 2 == 0) }
main() -> int { 0 }
"#;
    let mk = compile_harness("mk_nums.zed", src, "mk_nums")?;
    let run = compile_harness("run_part.zed", src, "run_part")?;
    let ctx = RefCell::new(RtContext::new(4096));
    let inputs: RefCell<Vec<OwnedWord>> = RefCell::new(Vec::new());

    let rep = check_scaling(
        "q3_partition_linear",
        512,
        5,
        |n| {
            let arg = OwnedWord::int(n as i64);
            let arr = mk
                .jit
                .call_by_name_owned(mk.fn_sym, &mut ctx.borrow_mut(), &[&arg])
                .expect("mk_nums");
            let idx = inputs.borrow().len();
            inputs.borrow_mut().push(arr);
            idx
        },
        |&idx| {
            let borrowed = inputs.borrow();
            let out = run
                .jit
                .call_by_name_owned(run.fn_sym, &mut ctx.borrow_mut(), &[&borrowed[idx]])
                .expect("run_part");
            black_box(&out);
            ctx.borrow_mut().heap.release(out).expect("release");
        },
    )?;
    for w in inputs.borrow_mut().drain(..) {
        ctx.borrow_mut().heap.release(w).expect("release");
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn q3_kmp_adversarial_subseq_linear_scaling() -> BenchRes {
    let src = r#"
mk_hay(n: int) -> [int] { for i in 0 ..< n { if i == n - 1 { 1 } else { 0 } } }
mk_ndl(n: int) -> [int] {
  m = n / 2;
  for i in 0 ..< m { if i == m - 1 { 1 } else { 0 } }
}
run_kmp(h: [int], p: [int]) -> int | #none { h.indexOfSubseq(p) }
main() -> int { 0 }
"#;
    let mk_h = compile_harness("mk_h.zed", src, "mk_hay")?;
    let mk_p = compile_harness("mk_p.zed", src, "mk_ndl")?;
    let run = compile_harness("run_kmp.zed", src, "run_kmp")?;
    let ctx = RefCell::new(RtContext::new(4096));
    let inputs: RefCell<Vec<(OwnedWord, OwnedWord)>> = RefCell::new(Vec::new());

    let rep = check_scaling(
        "q3_kmp_adversarial_linear",
        512,
        5,
        |n| {
            let arg = OwnedWord::int(n as i64);
            let h = mk_h
                .jit
                .call_by_name_owned(mk_h.fn_sym, &mut ctx.borrow_mut(), &[&arg])
                .expect("mk_hay");
            let p = mk_p
                .jit
                .call_by_name_owned(mk_p.fn_sym, &mut ctx.borrow_mut(), &[&arg])
                .expect("mk_ndl");
            let idx = inputs.borrow().len();
            inputs.borrow_mut().push((h, p));
            idx
        },
        |&idx| {
            let borrowed = inputs.borrow();
            let (h, p) = &borrowed[idx];
            let out = run
                .jit
                .call_by_name_owned(run.fn_sym, &mut ctx.borrow_mut(), &[h, p])
                .expect("run_kmp");
            black_box(&out);
            ctx.borrow_mut().heap.release(out).expect("release");
        },
    )?;
    for (h, p) in inputs.borrow_mut().drain(..) {
        let mut c = ctx.borrow_mut();
        c.heap.release(h).expect("release");
        c.heap.release(p).expect("release");
    }
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_report(
        &rep,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        HARD_LIMIT_RATIO,
    )
}

#[test]
fn q3_order_table_is_sorted_o1_zero_alloc_and_lazy_open_range() -> BenchRes {
    let src = r#"
run_sorted(n: int) -> bool {
  r = 0 ..< n;
  r.isSorted
}
run_lazy_tw(n: int) -> [int] {
  _ = n;
  (0..).takeWhile(v -> v < 16)
}
main() -> int { 0 }
"#;
    let h_sorted = compile_harness("o1_sorted.zed", src, "run_sorted")?;
    let h_lazy = compile_harness("ok_lazy.zed", src, "run_lazy_tw")?;
    let ctx = RefCell::new(RtContext::new(4096));

    let rep_sorted = check_scaling(
        "q3_order_table_is_sorted_o1",
        1000,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = h_sorted
                .jit
                .call_by_name_owned(h_sorted.fn_sym, &mut ctx.borrow_mut(), &[arg])
                .expect("run_sorted");
            black_box(&out);
            ctx.borrow_mut().heap.release(out).expect("release");
        },
    )?;
    assert_report(
        &rep_sorted,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::ExpectZero,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )?;

    let rep_lazy = check_scaling(
        "q3_lazy_open_range_take_while_ok",
        1000,
        5,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let out = h_lazy
                .jit
                .call_by_name_owned(h_lazy.fn_sym, &mut ctx.borrow_mut(), &[arg])
                .expect("run_lazy_tw");
            black_box(&out);
            ctx.borrow_mut().heap.release(out).expect("release");
        },
    )?;
    assert_eq!(ctx.borrow().heap.live_objects(), 0);
    assert_report(
        &rep_lazy,
        WorkExpectation::Sublinear {
            max_ratio: O1_WORK_CAP,
        },
        BytesExpectation::MustAllocate,
        O1_WORK_CAP,
        O1_WORK_CAP,
    )
}

#[test]
fn q3_negative_controls_fail_closed() -> BenchRes {
    let quad = check_scaling(
        "q3_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad:?}"
    );

    let alloc_leak = check_scaling(
        "q3_neg_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![1_u8; n];
            black_box(v)
        },
    )?;
    assert!(
        alloc_leak
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err(),
        "ExpectZero must reject allocating workload"
    );
    Ok(())
}
