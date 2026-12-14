//! Hardware-PMU `1x -> 8x` scaling verification and negative control for the
//! PE-driven Minimal-Runtime Static-Syscall Linux ELF64 fast path.

#![forbid(unsafe_code)]
#![expect(clippy::expect_used, reason = "scaling benchmark harness setup")]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{
    AotOutputMode, AtomTable, MinimalStaticPlan, StaticElfArch, StaticWrite,
    detect_minimal_static_plan, emit_minimal_static_elf,
};
use zed_intern::SymId;
use zed_rt::{MainLimits, PortCaps};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PortOp, RegionKind, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn log_report(rep: &ScalingReport) {
    println!(
        "[r10_pe_minimal_static_elf_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_linear(rep: &ScalingReport, min_work: f64, max_work: f64, max_bytes: f64) -> TestRes {
    log_report(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear {
        min_ratio: min_work,
    })?;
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

fn build_multi_write_plan(n: usize) -> MinimalStaticPlan {
    let writes = (0..n)
        .map(|i| StaticWrite {
            fd: if i % 2 == 0 { 1 } else { 2 },
            bytes: format!("w{i:04}\n").into_bytes(),
        })
        .collect();
    MinimalStaticPlan {
        writes,
        exit_code: 0,
    }
}

fn build_multi_write_module(n: usize) -> ZirModule {
    let mut b = ModuleBuilder::new();
    let (body, params) = b
        .create_region(
            RegionKind::Function,
            &[ParamSpec::new(EdgeFact::typed(ZirType::Atom(None)))],
        )
        .expect("region");
    let mut cur_state = params[0];
    for i in 0..n {
        let port = if i % 2 == 0 { 10 } else { 11 };
        let (_, pv) = b
            .emit_const(
                body,
                ConstVal::Str(format!("chunk-{i:04}\n")),
                EdgeFact::typed(ZirType::Str),
                Span::synthetic(),
            )
            .expect("const");
        let (_, outs) = b
            .emit_port_call(
                body,
                SymId(port),
                PortOp::Push,
                &[cur_state, pv],
                &[EdgeFact::typed(ZirType::State(SymId(port)))],
                Span::synthetic(),
            )
            .expect("push");
        cur_state = outs[0];
    }
    let (_, rv) = b
        .emit_const(
            body,
            ConstVal::Unit,
            EdgeFact::typed(ZirType::Unit),
            Span::synthetic(),
        )
        .expect("unit");
    b.set_region_results(body, &[rv, cur_state]).expect("res");
    let fid = b
        .add_function(SymId(1), body, true, Span::synthetic())
        .expect("fn");
    b.set_entry(fid);
    b.finish()
}

#[test]
fn static_syscall_elf_scales_linearly_1x_to_8x() -> TestRes {
    // 1. O(N) ELF64 multi-write stub emission for x86_64 (N = 64 -> 512 write stubs).
    let rep_x64 = check_scaling(
        "r10_emit_minimal_static_elf_x86_64_64_to_512_writes",
        64,
        5,
        build_multi_write_plan,
        |plan| {
            let elf = emit_minimal_static_elf(plan, StaticElfArch::X86_64);
            black_box(elf.len());
        },
    )?;
    assert_linear(&rep_x64, 4.0, 12.0, 10.0)?;

    // 2. O(N) ELF64 multi-write stub emission for aarch64 (N = 64 -> 512 write stubs).
    let rep_a64 = check_scaling(
        "r10_emit_minimal_static_elf_aarch64_64_to_512_writes",
        64,
        5,
        build_multi_write_plan,
        |plan| {
            let elf = emit_minimal_static_elf(plan, StaticElfArch::Aarch64);
            black_box(elf.len());
        },
    )?;
    assert_linear(&rep_a64, 4.0, 12.0, 10.0)?;

    // 3. O(N) ZIR plan detection + emission over N = 64 -> 512 alternating writes.
    let atoms = AtomTable {
        stdout_port: 10,
        stderr_port: 11,
        ..AtomTable::default()
    };
    let caps = PortCaps {
        stdout: true,
        stderr: true,
        ..PortCaps::default()
    };
    let limits = MainLimits::unbounded();
    let rep_det = check_scaling(
        "r10_detect_and_emit_static_elf_64_to_512_writes",
        64,
        5,
        build_multi_write_module,
        |module| {
            let plan =
                detect_minimal_static_plan(module, &atoms, &caps, &limits, AotOutputMode::Silent)
                    .expect("certified plan");
            let elf = emit_minimal_static_elf(&plan, StaticElfArch::X86_64);
            black_box(elf.len());
        },
    )?;
    assert_linear(&rep_det, 4.0, 12.0, 10.0)?;
    Ok(())
}

#[test]
fn static_syscall_elf_scaling_negative_control_catches_quadratic() -> TestRes {
    let err = check_scaling(
        "r10_static_elf_neg_ctrl_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(i ^ j);
                }
            }
            black_box(acc);
        },
    )
    .expect_err("quadratic workload must fail linear work bound");
    assert!(
        matches!(err, BenchError::WorkLimitExceeded { .. }),
        "expected WorkLimitExceeded, got {err:?}"
    );
    Ok(())
}
