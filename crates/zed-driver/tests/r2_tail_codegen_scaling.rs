//! Pinned hardware-PMU `1x -> 8x` scaling benchmarks for Cranelift
//! `CallConv::Tail`, `return_call`, and `return_call_indirect` (`R2-04/tail-codegen`,
//! `ZED_BENCH_REQUIRE_PMU=1 --profile bench-test --all-features -- --test-threads=1`):
//! 1. `r2_tail_mutual_return_call_4096_to_32768`: 3-way mutual tail recursion
//!    (`step_a -> step_b -> step_c -> step_a`) under tight `stack_limit = 32`,
//!    verifying `<= 9.0x` work AND `BytesExpectation::ExpectZero` (`0 -> 0 B`).
//! 2. `r2_tail_indirect_return_call_4096_to_32768`: escaping CPS ping-pong
//!    closures (`return_call_indirect`) under tight `stack_limit = 32`,
//!    verifying `<= 9.0x` work AND `O(1)` (`1.00x`, 0 B/step) heap bytes.
//! 3. `r2_tail_compile_cycle_16_to_128`: `O(N)` compile-time scaling of
//!    `TailBorrowPlan` + `analyze_func_tail_calls_with_plan` + `JitModule::compile`
//!    across `16 -> 128` mutually tail-recursive functions carrying borrowed RC params.
//! 4. Negative controls: `O(n^2)` work rejected by `WorkLimitExceeded`, allocating
//!    workload rejected by `ExpectZero` (`UnexpectedAllocation`), and linear tail
//!    loop rejected by `Sublinear { max_ratio: 2.0 }`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{CompileConfig, DiagFormat, compile_source};
use zed_intern::Interner;
use zed_num::Int;
use zed_rt::{OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ApplyTarget, ConstVal, DomainSummary, EdgeFact, FuncId, IntInterval, ModuleBuilder,
    ModuleRcPlan, ParamSpec, PrimOp, RegionKind, ZirModule, ZirType, plan_module_rc,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL: usize = 4_096;
const LARGE: usize = 32_768;

const MUTUAL_SRC: &str = r#"
step_a(n: int[0..=100000], acc: int[0..=1000000]) -> int[0..=1000000] =
    if n <= 0 { acc } else {
        local next_n = if n > 0 then n - 1 else 0;
        local next_a = if acc < 999990 then acc + 1 else 0;
        step_b(next_n, next_a)
    };

step_b(n: int[0..=100000], acc: int[0..=1000000]) -> int[0..=1000000] =
    if n <= 0 { acc } else {
        local next_n = if n > 0 then n - 1 else 0;
        local next_a = if acc < 999990 then acc + 2 else 0;
        step_c(next_n, next_a)
    };

step_c(n: int[0..=100000], acc: int[0..=1000000]) -> int[0..=1000000] =
    if n <= 0 { acc } else {
        local next_n = if n > 0 then n - 1 else 0;
        local next_a = if acc < 999990 then acc + 3 else 0;
        step_a(next_n, next_a)
    };

main(n: int[0..=100000]) -> int[0..=1000000] = step_a(n, 0);
"#;

const INDIRECT_SRC: &str = r#"
type Step = (int, int, Step, Step) -> int;

mk_even(bias: int) -> Step =
    (n: int, acc: int, e: Step, o: Step) ->
        if n <= 0 { acc + bias } else { o(n - 1, acc + 1, e, o) };

mk_odd(bias: int) -> Step =
    (n: int, acc: int, e: Step, o: Step) ->
        if n <= 0 { acc + bias } else { e(n - 1, acc + 2, e, o) };

dispatch(n: int, acc: int, a: Step, b: Step) -> int = a(n, acc, a, b);

main(n: int[0..=100000]) -> int = {
    local ev = mk_even(7);
    local od = mk_odd(11);
    dispatch(n, 0, ev, od)
};
"#;

fn mutual_expected(n: usize) -> i64 {
    let mut acc = 0i64;
    for step in 0..n {
        let delta = match step % 3 {
            0 => 1,
            1 => 2,
            _ => 3,
        };
        acc = if acc < 999_990 { acc + delta } else { 0 };
    }
    acc
}

fn indirect_expected(n: usize) -> i64 {
    let pairs = (n / 2) as i64;
    let rem = (n % 2) as i64;
    pairs * 3 + rem + if rem == 0 { 7 } else { 11 }
}

fn compile_jit_checked(
    src: &str,
    want_clif_op: &str,
) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let unit = compile_source("tail_scaling.zed", src, CompileConfig::default())?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        unit.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert!(
        clif.contains(want_clif_op),
        "expected `{want_clif_op}` in CLIF:\n{clif}"
    );
    let main_sym = unit.interner.get("main").ok_or("missing main sym")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let entry_fid = jit.func_by_name(main_sym).ok_or("missing compiled main")?;
    Ok((jit, entry_fid))
}

fn log_report(rep: &ScalingReport) {
    println!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        rep.name,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.metric,
    );
}

fn build_mutual_cycle_zir(
    func_count: usize,
) -> Result<(ZirModule, ModuleRcPlan, AtomTable), Box<dyn Error>> {
    let mut interner = Interner::new();
    let atoms = AtomTable::from_interner(&mut interner);
    let sp = Span::synthetic();
    let int_f = EdgeFact::typed(ZirType::Int).with_domain(DomainSummary::from_interval(
        IntInterval::closed(Int::from(0), Int::from(100_000)),
    ));
    let bool_f = EdgeFact::typed(ZirType::Bool);
    let str_f = EdgeFact::typed(ZirType::Str);

    let mut b = ModuleBuilder::new();
    let mut specs = Vec::with_capacity(func_count);
    for i in 0..func_count {
        let name = interner.intern(&format!("cycle_f_{i}"));
        let (fid, rid, ps) = b.begin_function(
            name,
            &[ParamSpec::new(int_f.clone()), ParamSpec::new(str_f.clone())],
            i == 0,
            sp,
        )?;
        specs.push((fid, rid, ps));
    }
    b.set_entry(specs[0].0);

    for i in 0..func_count {
        let (_, rid, ref ps) = specs[i];
        let next_fid = specs[(i + 1) % func_count].0;
        let (_, z) = b.emit_const(rid, ConstVal::Int(Int::from(0)), int_f.clone(), sp)?;
        let (_, o) = b.emit_const(rid, ConstVal::Int(Int::from(1)), int_f.clone(), sp)?;
        let (_, done) = b.emit_prim(rid, PrimOp::Le, &[ps[0], z], bool_f.clone(), sp)?;
        let (br_rec, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, dec) = b.emit_prim(br_rec, PrimOp::Sub, &[ps[0], o], int_f.clone(), sp)?;
        let (_, call) = b.emit_apply(
            br_rec,
            ApplyTarget::Direct(next_fid),
            &[dec, ps[1]],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(br_rec, &[call[0]])?;
        let (br_base, _) = b.create_region(RegionKind::GammaBranch, &[])?;
        let (_, sl) = b.emit_prim(br_base, PrimOp::ArrayLen, &[ps[1]], EdgeFact::unknown(), sp)?;
        b.set_region_results(br_base, &[sl])?;
        let (_, g) = b.emit_gamma(
            rid,
            done,
            &[],
            &[br_rec, br_base],
            &[EdgeFact::unknown()],
            sp,
        )?;
        b.set_region_results(rid, &[g[0]])?;
    }
    let module = b.finish();
    let rc = plan_module_rc(&module)?;
    Ok((module, rc, atoms))
}

#[test]
fn mutual_and_indirect_tail_calls_scale_linearly_with_pmu_and_negative_controls() -> TestRes {
    // 1. Mutual `return_call` scaling (4,096 -> 32,768): <= 9.0x work, ExpectZero (0 -> 0 B)!
    let (mut_jit, mut_fid) = compile_jit_checked(MUTUAL_SRC, "return_call ")?;
    let mut rt_mut = RtContext::new(32);
    for n in [SMALL, LARGE] {
        let arg = OwnedWord::int(n as i64);
        let w = mut_jit.call_func_owned(mut_fid, &mut rt_mut, &[&arg])?;
        assert_eq!(w.as_int(), Some(mutual_expected(n)));
    }
    assert_eq!(rt_mut.heap.live_objects(), 0);

    let mut_rep = check_scaling(
        "r2_tail_mutual_return_call_4096_to_32768",
        SMALL,
        5,
        |n| OwnedWord::int(n as i64),
        |n_word| {
            let w = mut_jit.call_func_owned(mut_fid, &mut rt_mut, &[n_word]);
            assert!(w.is_ok(), "mutual JIT failed: {:?}", w.err());
            black_box(w.ok().and_then(|v| v.as_int()))
        },
    )?;
    log_report(&mut_rep);
    mut_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        mut_rep.work_ratio <= PREFERRED_RATIO,
        "mutual work ratio {:.2}x > {:.1}x",
        mut_rep.work_ratio,
        PREFERRED_RATIO
    );
    mut_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert_eq!(rt_mut.heap.live_objects(), 0);

    // 2. Indirect `return_call_indirect` scaling (4,096 -> 32,768): <= 9.0x work, O(1) heap bytes!
    let (ind_jit, ind_fid) = compile_jit_checked(INDIRECT_SRC, "return_call_indirect ")?;
    let mut rt_ind = RtContext::new(32);
    for n in [SMALL, LARGE] {
        let arg = OwnedWord::int(n as i64);
        let w = ind_jit.call_func_owned(ind_fid, &mut rt_ind, &[&arg])?;
        assert_eq!(w.as_int(), Some(indirect_expected(n)));
    }
    assert_eq!(rt_ind.heap.live_objects(), 0);

    let ind_rep = check_scaling(
        "r2_tail_indirect_return_call_4096_to_32768",
        SMALL,
        5,
        |n| OwnedWord::int(n as i64),
        |n_word| {
            let w = ind_jit.call_func_owned(ind_fid, &mut rt_ind, &[n_word]);
            assert!(w.is_ok(), "indirect JIT failed: {:?}", w.err());
            black_box(w.ok().and_then(|v| v.as_int()))
        },
    )?;
    log_report(&ind_rep);
    ind_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        ind_rep.work_ratio <= PREFERRED_RATIO,
        "indirect work ratio {:.2}x > {:.1}x",
        ind_rep.work_ratio,
        PREFERRED_RATIO
    );
    assert_eq!(
        ind_rep.bytes_small, ind_rep.bytes_large,
        "indirect return_call_indirect must allocate 0 bytes/step (got {} -> {})",
        ind_rep.bytes_small, ind_rep.bytes_large
    );
    assert_eq!(rt_ind.heap.live_objects(), 0);

    // 3. Compile-time O(N) scaling of TailBorrowPlan + return_call lowering across 16 -> 128 funcs.
    let comp_rep = check_scaling_allocating(
        "r2_tail_compile_cycle_16_to_128",
        16,
        3,
        |n| {
            build_mutual_cycle_zir(n)
                .unwrap_or_else(|e| unreachable!("build_mutual_cycle_zir({n}): {e}"))
        },
        |(module, rc, atoms)| {
            let compiled = JitModule::compile(
                module,
                rc,
                JitConfig {
                    opt_level: OptLevel::Fast,
                    enable_proof_opts: true,
                    atoms: *atoms,
                },
            );
            assert!(compiled.is_ok(), "compile failed: {:?}", compiled.err());
            black_box(compiled.is_ok())
        },
    )?;
    log_report(&comp_rep);
    comp_rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    assert!(
        comp_rep.work_ratio <= PREFERRED_RATIO,
        "compile work ratio {:.2}x > {:.1}x",
        comp_rep.work_ratio,
        PREFERRED_RATIO
    );
    if let Some(br) = comp_rep.bytes_ratio {
        assert!(
            br <= PREFERRED_RATIO,
            "compile bytes ratio {:.2}x > {:.1}x",
            br,
            PREFERRED_RATIO
        );
    }

    // 4. Negative controls: quadratic work, unexpected allocation, and sublinear expectation.
    assert!(
        mut_rep
            .assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 })
            .is_err(),
        "linear mutual tail loop must fail sublinear 2.0x bound"
    );
    let quad = check_scaling(
        "r2_tail_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(n^2) control, got {quad:?}"
    );
    let alloc = check_scaling(
        "r2_tail_neg_expect_zero",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    log_report(&alloc);
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
