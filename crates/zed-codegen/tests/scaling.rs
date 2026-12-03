//! 1x-vs-8x scaling verification (`<= 9.0x` work and bytes) for `R1-08a`
//! Cranelift JIT compilation/execution and `R1-08b` AOT ELF + DWARF5 object
//! emission (`S6-21`: raised `128 -> 1024`, zero in-closure drops, explicit
//! `WorkExpectation::Linear`, and quadratic negative control).

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling, check_scaling_allocating, check_scaling_fresh,
};
use zed_codegen::{AotConfig, AtomTable, JitConfig, JitModule, OptLevel, emit_module_object};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{RtContext, Word};
use zed_span::{BytePos, SourceMap, Span};
use zed_zir::{
    ConstVal, DomainSummary, EdgeFact, IntInterval, ModuleBuilder, ModuleRcPlan, ParamSpec, PrimOp,
    RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

fn bounded_int(lo: i64, hi: i64) -> EdgeFact {
    EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(IntInterval::closed(
        Int::from(lo),
        Int::from(hi),
    )))
}

fn try_build_multi_func_module(
    func_count: usize,
) -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    for i in 0..func_count {
        let name = interner.intern(&format!("fn_{i}"));
        let (_, rid, params) = b.begin_function(
            name,
            &[
                ParamSpec::new(bounded_int(0, 10_000)),
                ParamSpec::new(bounded_int(1, 100)),
            ],
            i == 0,
            sp,
        )?;
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(3)), bounded_int(3, 3), sp)?;
        let (_, s1) = b.emit_prim(
            rid,
            PrimOp::Add,
            &[params[0], c1],
            bounded_int(3, 10_003),
            sp,
        )?;
        let (_, s2) = b.emit_prim(
            rid,
            PrimOp::Mul,
            &[s1, params[1]],
            bounded_int(3, 1_000_300),
            sp,
        )?;
        let (_, q) = b.emit_prim(
            rid,
            PrimOp::Div,
            &[s2, params[1]],
            bounded_int(0, 1_000_300),
            sp,
        )?;
        b.set_region_results(rid, &[q])?;
    }
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc))
}

fn try_build_theta_loop_module() -> Result<(ZirModule, ModuleRcPlan), Box<dyn Error>> {
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let sp = Span::synthetic();
    let (fid, rid, params) = b.begin_function(
        interner.intern("sum_loop"),
        &[ParamSpec::new(bounded_int(0, 1_000_000))],
        true,
        sp,
    )?;
    b.set_entry(fid);
    let (_, c0) = b.emit_const(rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;

    let (tb_rid, tb_p) = b.create_region(
        RegionKind::ThetaBody,
        &[
            ParamSpec::new(bounded_int(0, 1_000_000)),
            ParamSpec::new(bounded_int(0, 1_000_000_000_000)),
        ],
    )?;
    let (_, one) = b.emit_const(tb_rid, ConstVal::Int(Int::from(1)), bounded_int(1, 1), sp)?;
    let (_, zero) = b.emit_const(tb_rid, ConstVal::Int(Int::from(0)), bounded_int(0, 0), sp)?;
    let (_, next_acc) = b.emit_prim(
        tb_rid,
        PrimOp::Add,
        &[tb_p[1], tb_p[0]],
        bounded_int(0, 1_000_000_000_000),
        sp,
    )?;
    let (_, next_i) = b.emit_prim(
        tb_rid,
        PrimOp::Sub,
        &[tb_p[0], one],
        bounded_int(-1, 1_000_000),
        sp,
    )?;
    let (_, cont) = b.emit_prim(
        tb_rid,
        PrimOp::Gt,
        &[next_i, zero],
        EdgeFact::typed(ZirType::Bool),
        sp,
    )?;
    b.set_region_results(tb_rid, &[cont, next_i, next_acc])?;

    let (_, outs) = b.emit_theta(
        rid,
        tb_rid,
        &[params[0], c0],
        &[
            bounded_int(-1, 1_000_000),
            bounded_int(0, 1_000_000_000_000),
        ],
        sp,
    )?;
    b.set_region_results(rid, &[outs[1]])?;
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc))
}

fn assert_scaling(rep: &ScalingReport, expected_bytes: BytesExpectation) {
    eprintln!(
        "[scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({:?}->{:?})",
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
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })
            .is_ok(),
        "{} failed Linear work expectation: {rep:?}",
        rep.name
    );
    assert!(
        rep.assert_bytes(expected_bytes).is_ok(),
        "{} failed bytes expectation {:?}: {rep:?}",
        rep.name,
        expected_bytes
    );
    assert!(
        rep.work_ratio <= PREFERRED_RATIO,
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
}

#[test]
#[expect(unsafe_code, reason = "test exercises unsafe raw-Word RtHeap/JIT APIs")]
fn codegen_jit_compile_and_exec_scale_linearly() -> Result<(), Box<dyn Error>> {
    // SAFETY: Test operates on live Words allocated in this test's RtHeap.
    unsafe {
        let compile_report = check_scaling_allocating(
            "zed_codegen_jit_compile_128_to_1024",
            128,
            3,
            |n| try_build_multi_func_module(n).expect("build multi-func module"),
            |(m, rc)| {
                let compiled = JitModule::compile(
                    m,
                    rc,
                    JitConfig {
                        opt_level: OptLevel::Fast,
                        enable_proof_opts: true,
                        atoms: AtomTable::default(),
                    },
                )
                .expect("JIT compile must succeed");
                black_box(compiled)
            },
        )?;
        assert_scaling(&compile_report, BytesExpectation::MustAllocate);

        let (lm, lrc) = try_build_theta_loop_module()?;
        let loop_jit = JitModule::compile(
            &lm,
            &lrc,
            JitConfig {
                opt_level: OptLevel::Speed,
                enable_proof_opts: true,
                atoms: AtomTable::default(),
            },
        )?;
        let fid = lm.entry.ok_or("missing loop entry")?;
        let exec_report = check_scaling_fresh(
            "zed_codegen_jit_exec_theta_40k_to_320k",
            40_000,
            5,
            |n| (n as i64, RtContext::default()),
            |(n, mut rt)| {
                let w = loop_jit
                    .call_func(fid, &mut rt, &[Word::int(n)])
                    .expect("theta loop call must succeed");
                let expected = n * (n + 1) / 2;
                assert_eq!(w, Word::int(expected));
                black_box((rt, w))
            },
        )?;
        assert_scaling(&exec_report, BytesExpectation::ExpectZero);

        let aot_report = check_scaling_allocating(
            "zed_codegen_aot_emit_object_128_to_1024",
            128,
            3,
            |n| try_build_multi_func_aot_input(n).expect("build AOT input"),
            |(m, rc, sm, interner)| {
                let emitted = emit_module_object(
                    m,
                    rc,
                    Some(sm),
                    Some(interner),
                    &AotConfig {
                        opt_level: OptLevel::Fast,
                        enable_proof_opts: true,
                        emit_dwarf: true,
                        emit_main: true,
                        ..AotConfig::default()
                    },
                )
                .expect("AOT object emission must succeed");
                black_box(emitted)
            },
        )?;
        assert_scaling(&aot_report, BytesExpectation::MustAllocate);

        let quad = check_scaling(
            "zed_codegen_scaling_quadratic_negative_control",
            256,
            3,
            |n| (0..n as u64).collect::<Vec<u64>>(),
            |xs| {
                let mut acc = 0u64;
                for &x in xs {
                    for &y in xs {
                        acc = acc.wrapping_add(black_box(x ^ y));
                    }
                }
                black_box(acc)
            },
        );
        assert!(
            matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
            "quadratic negative control must fail with WorkLimitExceeded, got {quad:?}"
        );
        Ok(())
    }
}

fn try_build_multi_func_aot_input(
    func_count: usize,
) -> Result<(ZirModule, ModuleRcPlan, SourceMap, Interner), Box<dyn Error>> {
    let mut src = String::with_capacity(func_count * 24);
    for i in 0..func_count {
        src.push_str(&format!("fn_{i}(x: int) -> int = x;\n"));
    }
    let mut sm = SourceMap::new();
    let file_id = sm.add_file("scale.zed".to_owned(), src)?;
    let mut interner = Interner::new();
    let mut b = ModuleBuilder::new();
    let mut offset = 0u32;
    for i in 0..func_count {
        let line_len = format!("fn_{i}(x: int) -> int = x;\n").len() as u32;
        let sp = Span::new(
            file_id,
            BytePos(offset),
            BytePos(offset + line_len.saturating_sub(1)),
        );
        offset += line_len;
        let name = interner.intern(&format!("fn_{i}"));
        let (fid, rid, params) = b.begin_function(
            name,
            &[
                ParamSpec::new(bounded_int(0, 10_000)),
                ParamSpec::new(bounded_int(1, 100)),
            ],
            i == 0,
            sp,
        )?;
        if i == 0 {
            b.set_entry(fid);
        }
        let (_, c1) = b.emit_const(rid, ConstVal::Int(Int::from(3)), bounded_int(3, 3), sp)?;
        let (_, s1) = b.emit_prim(
            rid,
            PrimOp::Add,
            &[params[0], c1],
            bounded_int(3, 10_003),
            sp,
        )?;
        let (_, s2) = b.emit_prim(
            rid,
            PrimOp::Mul,
            &[s1, params[1]],
            bounded_int(3, 1_000_300),
            sp,
        )?;
        let (_, q) = b.emit_prim(
            rid,
            PrimOp::Div,
            &[s2, params[1]],
            bounded_int(0, 1_000_300),
            sp,
        )?;
        b.set_region_results(rid, &[q])?;
    }
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc, sm, interner))
}
