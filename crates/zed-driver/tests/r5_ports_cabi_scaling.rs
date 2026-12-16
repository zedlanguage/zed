//! Hardware counters for source compilation and execution of capability writes.
#![forbid(unsafe_code)]

use std::error::Error;
use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, black_box, check_scaling,
    check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule};
use zed_driver::{CompileConfig, RunConfig, compile_source, run_jit_recorded};
use zed_rt::{MockPortHost, PortCaps, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

#[test]
fn compile_and_execute_port_writes() -> Result<(), Box<dyn Error>> {
    let report = check_scaling(
        "compile_and_execute_stdout",
        16,
        3,
        |n| {
            (
                format!("main() -> int = {{ {} 7 }};", "stdout <- \"v\";".repeat(n)),
                n,
            )
        },
        |(src, n)| {
            let unit = compile_source(
                "writes.zed",
                src,
                CompileConfig {
                    use_prelude: false,
                    ..Default::default()
                },
            )
            .expect("compile source");
            let caps = PortCaps::stdio();
            let cfg = RunConfig {
                port_caps: caps.clone(),
                ..RunConfig::default()
            };
            let (run, log) = run_jit_recorded(&unit, &cfg, MockPortHost::new(caps))
                .expect("run compiled writes");
            assert_eq!(run.live_objects, 0);
            assert_eq!(run.canonical, "int:7");
            assert_eq!(log.len(), *n);
            black_box((unit, log))
        },
    )?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= 9.0 && report.bytes_ratio.is_some_and(|v| v <= 9.0),
        "{report:?}"
    );
    eprintln!("{report:?}");
    Ok(())
}

struct DeniedCall {
    ctx: RtContext,
    arg: zed_rt::OwnedWord,
}

impl Drop for DeniedCall {
    fn drop(&mut self) {
        let arg = std::mem::replace(&mut self.arg, zed_rt::OwnedWord::unit());
        assert!(self.ctx.heap.release(arg).is_ok());
        assert_eq!(self.ctx.heap.live_objects(), 0);
    }
}

#[test]
fn denied_push_cost_is_independent_of_payload_length() -> Result<(), Box<dyn Error>> {
    let src = "send(msg: Utf8String) -> int = { stdout <- msg; 7 }; main() -> int = send(\"x\");";
    let unit = compile_source("deny.zed", src, CompileConfig::default())?;
    let elab = unit.elaborated().ok_or("missing elaboration")?;
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let send = unit.interner.get("send").ok_or("send")?;
    let report = check_scaling_fresh(
        "denied_push_rope_bytes",
        4096,
        5,
        |n| {
            let mut ctx =
                RtContext::new(100).with_ports(Box::new(MockPortHost::new(PortCaps::deny_all())));
            let arg = ctx
                .heap
                .alloc_rope_str_owned(&"x".repeat(n))
                .expect("valid input");
            DeniedCall { ctx, arg }
        },
        |mut call| {
            let state_tok = zed_rt::OwnedWord::unit();
            let ret = jit
                .call_by_name_owned(send, &mut call.ctx, &[&call.arg, &state_tok])
                .expect("compiled call");
            call.ctx.heap.release(ret).expect("release result");
            black_box(call)
        },
    )?;
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!("{report:?}");
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn clock_denial_is_constant_as_file_grants_grow() -> Result<(), Box<dyn Error>> {
    use zed_zir::{ConstVal, EdgeFact, ModuleBuilder, PortOp, ZirType, plan_module_rc};

    let sp = zed_span::Span::synthetic();
    let mut names = zed_intern::Interner::new();
    let atoms = zed_codegen::AtomTable::from_interner(&mut names);
    let clock = names.intern("clock");
    let mut b = ModuleBuilder::new();
    let (main, region, _) = b.begin_function(names.intern("main"), &[], true, sp)?;
    b.set_entry(main);
    let (_, unit) = b.emit_const(region, ConstVal::Unit, EdgeFact::typed(ZirType::Unit), sp)?;
    let (_, read) = b.emit_port_call(
        region,
        clock,
        PortOp::Read,
        &[unit],
        &[EdgeFact::unknown(), EdgeFact::typed(ZirType::State(clock))],
        sp,
    )?;
    b.set_region_results(region, &[read[0]])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    let jit = JitModule::compile(
        &module,
        &rc,
        JitConfig {
            atoms,
            ..Default::default()
        },
    )?;
    let report = check_scaling_fresh(
        "denied_clock_with_file_grants",
        128,
        5,
        |n| {
            let mut caps = PortCaps::deny_all();
            for i in 0..n {
                caps = caps.allow_read(&format!("files/{i}")).expect("valid path");
            }
            RtContext::new(100).with_ports(Box::new(MockPortHost::new(caps)))
        },
        |mut ctx| {
            let ret = jit.call_entry(&mut ctx).expect("compiled clock read");
            assert_eq!(ret, zed_rt::Word::atom(atoms.permission_denied));
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(ctx)
        },
    )?;
    eprintln!("{report:?}");
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn scaling_negative_controls_prove_harness_can_fail() -> Result<(), Box<dyn std::error::Error>> {
    use zed_benchkit::{BenchError, BytesExpectation, black_box, check_scaling};
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic",
        64,
        2,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n as u64 {
                for j in 0..n as u64 {
                    acc = acc.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));
    let neg_alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        2,
        |n| n,
        |&n| black_box((0..n as u64).collect::<Vec<_>>().len()),
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
