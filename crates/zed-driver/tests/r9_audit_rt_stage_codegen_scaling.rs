//! Hardware-PMU `1x -> 8x` scaling benchmarks (`ZED_BENCH_REQUIRE_PMU=1`,
//! `WorkMetric::RetiredInstructions`, `CountingAllocator`) and negative controls
//! verifying every `O(N^2) -> O(N) / O(N log N)` algorithmic upgrade landed in
//! the `zed-rt` / `zed-stage` / `zed-codegen` audit:
//! 1. `CancelToken::on_interrupt` + FIFO `disarm` (`512 -> 4096`): `O(N log N)` (was `O(N^2)`).
//! 2. `PortCaps::intersect` hierarchical paths + `ProcGrant`s (`256 -> 2048`): `O(N log N)` (was `O(N^2)`).
//! 3. `zed_stage::tree_shake::executable_entry_roots` (`1024 -> 8192`): `O(N)` (was `O(N^2)`).
//! 4. `zed_codegen::extract_loop_body` iterative deep `Gamma` chain (`64 -> 512`): `O(N)` iterative.
//! 5. Negative controls proving BOTH `WorkLimitExceeded` (`O(N^2)`) and
//!    `UnexpectedAllocation` (`ExpectZero`) fail closed.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep, nlogn_ratio_limit,
};
use zed_codegen::{LoopBodyKind, extract_loop_body};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::PortCaps;
use zed_rt::cancel_group::CancelToken;
use zed_rt::port_proc::ProcGrant;
use zed_span::Span;
use zed_stage::tree_shake::{TreeShakeRoots, executable_entry_roots};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder, ParamSpec, PrimOp,
    RegionId, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn assert_report(report: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[r9_audit_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    assert!(
        report.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {report:?}",
        bytes,
        report.name
    );
    assert!(
        report.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
}

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn try_build_nested_gamma_fixture(
    depth: usize,
) -> Result<(ZirModule, RegionId, Interner), Box<dyn Error>> {
    let mut interner = Interner::new();
    let sp = Span::synthetic();
    let int_f = bounded_int(-10_000, 10_000);
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let mut b = ModuleBuilder::new();
    let (fid, root, ps) = b.begin_function(
        interner.intern("g"),
        &[ParamSpec::new(int_f.clone()), ParamSpec::new(int_f.clone())],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let mut cur_rid = root;
    let mut cur_val = ps[0];
    let mut stack = Vec::with_capacity(depth);
    for d in 0..depth {
        let (_, ck) = b.emit_const(
            cur_rid,
            ConstVal::Int(Int::from(d as i64)),
            bounded_int(d as i64, d as i64),
            sp,
        )?;
        let (_, cond) = b.emit_prim(cur_rid, PrimOp::Gt, &[cur_val, ck], bool_f.clone(), sp)?;
        let (br_f, pf) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        let (br_t, pt) =
            b.create_region(RegionKind::GammaBranch, &[ParamSpec::new(int_f.clone())])?;
        b.set_region_results(br_f, &[pf[0]])?;
        let (_, g_outs) = b.emit_gamma(
            cur_rid,
            cond,
            &[cur_val],
            &[br_f, br_t],
            std::slice::from_ref(&int_f),
            sp,
        )?;
        stack.push((cur_rid, g_outs[0]));
        cur_rid = br_t;
        cur_val = pt[0];
    }
    b.set_region_results(cur_rid, &[cur_val])?;
    for (rid, out_v) in stack.into_iter().rev() {
        b.set_region_results(rid, &[out_v])?;
    }
    Ok((b.finish(), root, interner))
}

#[test]
fn r9_audit_rt_stage_codegen_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. CancelToken::on_interrupt + FIFO disarm (`512 -> 4096`): O(N log N) (was O(N^2)).
    let r_disarm = check_scaling_fresh(
        "cancel_token_on_interrupt_fifo_disarm_512_to_4096",
        512,
        3,
        |n| {
            let tok = CancelToken::new();
            let mut regs = Vec::with_capacity(n);
            for _ in 0..n {
                regs.push(tok.on_interrupt(|| {}));
            }
            (tok, regs)
        },
        |(tok, mut regs)| {
            let mut count = 0usize;
            for reg in &mut regs {
                if reg.disarm() {
                    count += 1;
                }
            }
            keep(&tok);
            black_box(count)
        },
    )?;
    // Disarming removes nodes from BTreeMap without allocating.
    assert_report(
        &r_disarm,
        BytesExpectation::ExpectZero,
        nlogn_ratio_limit(512, 0.25).min(10.4),
        1.5,
    );

    // 2. PortCaps::intersect over N paths + N ProcGrants (`256 -> 2048`): O(N log N) (was O(N^2)).
    let r_caps = check_scaling(
        "port_caps_intersect_paths_and_procs_256_to_2048",
        256,
        3,
        |n| {
            let mut a = PortCaps::deny_all();
            let mut b = PortCaps::deny_all();
            for i in 0..n {
                a = a
                    .allow_read(&format!("/srv/tenant_{i}/data"))
                    .expect("path");
                b = b
                    .allow_read(&format!("/srv/tenant_{i}/data/file.txt"))
                    .expect("path");
                a = a.allow_proc_spawn(
                    ProcGrant::new(&format!("/usr/bin/tool_{i}"))
                        .expect("proc")
                        .allow_env("K")
                        .expect("env"),
                );
                b = b.allow_proc_spawn(
                    ProcGrant::new(&format!("/usr/bin/tool_{i}"))
                        .expect("proc")
                        .allow_env("K")
                        .expect("env"),
                );
            }
            (a, b)
        },
        |(a, b)| {
            let narrow = a.intersect(b);
            let out = narrow.read_paths.len() + narrow.proc_spawn.len();
            keep(&narrow);
            black_box(out)
        },
    )?;
    assert_report(
        &r_caps,
        BytesExpectation::MustAllocate,
        nlogn_ratio_limit(256, 0.25).min(10.4),
        PREFERRED_RATIO,
    );

    // 3. zed_stage::tree_shake::executable_entry_roots (`1024 -> 8192`): O(N) (was O(N^2)).
    let r_roots = check_scaling(
        "stage_tree_shake_executable_entry_roots_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut b = ModuleBuilder::new();
            let mut interner = Interner::new();
            let sp = Span::synthetic();
            let int_f = EdgeFact::typed(ZirType::Int);
            let (fid, rid, _) = b
                .begin_function(interner.intern("main"), &[], true, sp)
                .expect("main");
            b.set_entry(fid);
            let (_, c0) = b
                .emit_const(rid, ConstVal::Int(Int::from(0)), int_f, sp)
                .expect("c0");
            b.set_region_results(rid, &[c0]).expect("res");
            let m = b.finish();
            let extra: Vec<FuncId> = (0..n).map(|i| FuncId(i as u32)).collect();
            (m, extra)
        },
        |(m, extra)| {
            let roots = executable_entry_roots(m, extra);
            let len = match &roots {
                TreeShakeRoots::Explicit(v) => v.len(),
                TreeShakeRoots::EntryAndExported => 0,
            };
            keep(&roots);
            black_box(len)
        },
    )?;
    assert_report(
        &r_roots,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 4. Iterative extract_loop_body over nested Gamma chain (`64 -> 512`): O(N) linear.
    let r_gamma = check_scaling(
        "codegen_extract_loop_body_nested_gamma_64_to_512",
        64,
        3,
        |depth| try_build_nested_gamma_fixture(depth).expect("gamma fixture"),
        |(m, root, interner)| {
            let prog = extract_loop_body(m, *root, LoopBodyKind::ParallelPatch, interner)
                .expect("extract");
            let len = prog.insts.len();
            keep(&prog);
            black_box(len)
        },
    )?;
    assert_report(
        &r_gamma,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    );

    // 5. Negative controls: deliberate O(N^2) fails with WorkLimitExceeded, and
    //    deliberate allocation fails BytesExpectation::ExpectZero with UnexpectedAllocation.
    let neg_quad = check_scaling(
        "negative_control_quadratic_work",
        64,
        2,
        |n| n,
        |&n| {
            let mut sum = 0u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    sum = sum.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(sum)
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2) negative control, got {neg_quad:?}"
    );

    let neg_alloc = check_scaling(
        "negative_control_unexpected_alloc",
        64,
        2,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..black_box(n as u64)).collect();
            let sum = v.len();
            keep(&v);
            black_box(sum)
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        neg_alloc.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
