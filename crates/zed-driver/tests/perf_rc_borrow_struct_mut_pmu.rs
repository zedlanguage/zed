//! Physika Gap 4 verification: Perceus `Owned` borrow inference for
//! struct/record/tuple-projected mutated containers, 4-way `< 1 MB` stripped
//! AOT ELF parity under `ZED_RT_ASSERT_UNIQUE=1`, and Core-0 hardware-PMU
//! `1x -> 8x` scaling with `0 B` loop allocation and fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkMetric, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, build_aot, compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{FuncId, OwnershipMode, RcOp, infer_borrows, plan_module_rc};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const BORROW_MODES_SOURCE: &str = r#"
struct BoxArr { n: int, xs: [f64] }
struct OuterBox { tag: int, inner: BoxArr }

bump_bor(b: BoxArr) -> BoxArr {
  xs = loop i {
    initial .arr = b.xs;
    while i < b.n;
    v = arr[i] else #outOfBounds -> 0.0;
    arr' = arr.set(i, v + 1.0) else #outOfBounds -> arr;
  }.arr;
  BoxArr(n: b.n, xs: xs)
}

sum_box(b: BoxArr) -> f64 {
  loop i {
    initial .acc = 0.0;
    while i < b.n;
    v = b.xs[i] else #outOfBounds -> 0.0;
    acc' = acc + v;
  }.acc
}

bump_outer(o: OuterBox) -> OuterBox {
  b = o.inner;
  xs = b.xs.set(0, 9.0) else #outOfBounds -> b.xs;
  OuterBox(tag: o.tag, inner: BoxArr(n: b.n, xs: xs))
}

read_outer(o: OuterBox) -> f64 {
  o.inner.xs[0] else #outOfBounds -> 0.0
}

bump_tuple(t: (int, [f64])) -> (int, [f64]) {
  (n, xs) = t;
  xs2 = xs.set(0, 7.0) else #outOfBounds -> xs;
  (n, xs2)
}

read_tuple(t: (int, [f64])) -> f64 {
  (_, xs) = t;
  xs[0] else #outOfBounds -> 0.0
}

bump_arr_helper(xs: [f64]) -> [f64] {
  xs.set(0, 5.0) else #outOfBounds -> xs
}

call_bump_field(b: BoxArr) -> BoxArr {
  xs2 = bump_arr_helper(b.xs);
  BoxArr(n: b.n, xs: xs2)
}

read_arr_helper(xs: [f64]) -> f64 {
  xs[0] else #outOfBounds -> 0.0
}

call_read_field(b: BoxArr) -> f64 {
  read_arr_helper(b.xs)
}

bump_gamma(b: BoxArr, flag: bool) -> BoxArr {
  xs = if flag { b.xs.set(0, 3.0) else #outOfBounds -> b.xs } else { b.xs };
  BoxArr(n: b.n, xs: xs)
}

main() -> int {
  b0 = BoxArr(n: 4, xs: [1.0, 2.0, 3.0, 4.0]);
  b1 = bump_bor(b0);
  s1 = sum_box(b1);
  b2 = call_bump_field(b1);
  s2 = call_read_field(b2);
  b3 = bump_gamma(b2, true);
  o1 = bump_outer(OuterBox(tag: 1, inner: b3));
  s3 = read_outer(o1);
  t1 = bump_tuple((4, [1.0, 2.0, 3.0, 4.0]));
  s4 = read_tuple(t1);
  int(s1 + s2 + s3 + s4) else #notFinite -> 0
}
"#;

const PMU_BUMP_LOOP_SOURCE: &str = r#"
struct BoxArr { n: int, xs: [f64] }

make_box(n: int) -> BoxArr {
  xs = loop i {
    initial .arr: [f64] = [];
    while i < n;
    arr' = arr.push(f64(i) * 0.25);
  }.arr;
  BoxArr(n: n, xs: xs)
}

bump_bor(b: BoxArr) -> BoxArr {
  xs = loop i {
    initial .arr = b.xs;
    while i < b.n;
    v = arr[i] else #outOfBounds -> 0.0;
    arr' = arr.set(i, v + 1.0) else #outOfBounds -> arr;
  }.arr;
  BoxArr(n: b.n, xs: xs)
}

sum_box(b: BoxArr) -> f64 {
  loop i {
    initial .acc = 0.0;
    while i < b.n;
    v = b.xs[i] else #outOfBounds -> 0.0;
    acc' = acc + v;
  }.acc
}

run_bump_reps(b0: BoxArr, reps: int) -> BoxArr {
  loop r {
    initial .cur = b0;
    while r < reps;
    cur' = bump_bor(cur);
  }.cur
}

main() -> int {
  b = make_box(16);
  b2 = run_bump_reps(b, 4);
  int(sum_box(b2)) else #notFinite -> 0
}
"#;

fn compile_unit(name: &str, src: &str, me: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: me,
        ..CompileConfig::default()
    };
    Ok(compile_source_with_mode(name, src, cfg, DotAssign)?)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    for (fid, f) in res.residual_module.funcs.iter_enumerated() {
        if unit.interner.resolve(f.name) == Some(name) {
            return Ok(fid);
        }
    }
    Err(format!("function `{name}` not found").into())
}

fn find_residual_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    find_func(unit, name)
}

fn compile_jit(unit: &CompiledUnit, opt: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let cfg = JitConfig {
        opt_level: opt,
        atoms: unit.atoms,
        ..JitConfig::default()
    };
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        cfg,
    )?)
}

#[test]
fn t01_rc_borrow_infers_owned_for_mutated_projections_and_borrowed_for_readonly() -> TestRes {
    let unit = compile_unit("borrow_modes", BORROW_MODES_SOURCE, MiddleEndLevel::Off)?;
    let zir = &unit.residual().ok_or("missing residual")?.residual_module;
    let borrows = infer_borrows(zir)?;

    let check_mode = |name: &str, slot: usize, expected: OwnershipMode| -> TestRes {
        let fid = find_func(&unit, name)?;
        let actual = borrows
            .func_params(fid)
            .get(slot)
            .copied()
            .ok_or("missing param mode")?;
        assert_eq!(actual, expected, "{name} param[{slot}] mode mismatch");
        Ok(())
    };

    check_mode("bump_bor", 0, OwnershipMode::Owned)?;
    check_mode("sum_box", 0, OwnershipMode::Borrowed)?;
    check_mode("bump_outer", 0, OwnershipMode::Owned)?;
    check_mode("read_outer", 0, OwnershipMode::Borrowed)?;
    check_mode("bump_tuple", 0, OwnershipMode::Owned)?;
    check_mode("read_tuple", 0, OwnershipMode::Borrowed)?;
    check_mode("bump_arr_helper", 0, OwnershipMode::Owned)?;
    check_mode("call_bump_field", 0, OwnershipMode::Owned)?;
    check_mode("read_arr_helper", 0, OwnershipMode::Borrowed)?;
    check_mode("call_read_field", 0, OwnershipMode::Borrowed)?;
    check_mode("bump_gamma", 0, OwnershipMode::Owned)?;

    // Read-only `sum_box` must emit zero `Dup` ops in its entry region.
    let sum_fid = find_func(&unit, "sum_box")?;
    let sum_body = zir.funcs.get(sum_fid).ok_or("sum_box")?.body;
    let rc_plan = plan_module_rc(zir)?;
    let sum_rplan = rc_plan.region(sum_body).ok_or("missing sum region plan")?;
    let dup_count = sum_rplan
        .entry_ops
        .iter()
        .filter(|op| matches!(op, RcOp::Dup(_)))
        .count();
    assert_eq!(dup_count, 0, "read-only sum_box emitted unexpected Dup ops");
    Ok(())
}

#[test]
fn t02_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_rc_borrow_struct_mut_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src) in [
        ("borrow_modes_4way", BORROW_MODES_SOURCE),
        ("pmu_bump_loop_4way", PMU_BUMP_LOOP_SOURCE),
    ] {
        let rep = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.kernel_canonical, rep.aot_canonical);

        for (me, cg) in [
            (MiddleEndLevel::Off, OptLevel::Fast),
            (MiddleEndLevel::Release, OptLevel::Speed),
        ] {
            let cu = compile_unit(name, src, me)?;
            let fid = find_residual_func(&cu, "main")?;
            let jit = compile_jit(&cu, cg)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects != 0");
            assert_eq!(format!("int:{val}"), rep.kernel_canonical);
        }

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let mut build_cfg = BuildConfig::new(exe_path.clone());
        build_cfg.strip = true;
        let _ = build_aot(&cu, &build_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        let audit = check_standalone_elf(
            &elf_bytes,
            COMPILER_SYMBOL_DENYLIST,
            Some(MAX_STANDALONE_AOT_BYTES),
        )?;
        assert!(
            audit.total_bytes < MAX_STANDALONE_AOT_BYTES,
            "{name}: stripped ELF {} B >= 1 MB",
            audit.total_bytes
        );
        assert_eq!(audit.debug_bytes, 0, "{name}: debug bytes leaked");
        assert!(extract_elf_rpaths(&elf_bytes)?.is_empty(), "{name}: RPATH");
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let stdout = String::from_utf8(run_out.stdout)?.trim().to_string();
        assert_eq!(stdout, rep.kernel_canonical);
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

struct BumpFixture {
    reps: i64,
    ctx: RefCell<RtContext>,
    box_val: RefCell<Option<OwnedWord>>,
}

impl BumpFixture {
    fn new(jit: &JitModule, make_fid: FuncId, arr_len: i64, reps: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(arr_len);
        let res = jit.call_func_owned(make_fid, &mut ctx, &[&arg]);
        assert!(res.is_ok(), "make_box failed");
        Self {
            reps: reps as i64,
            ctx: RefCell::new(ctx),
            box_val: RefCell::new(res.ok()),
        }
    }
}

impl Drop for BumpFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.box_val.get_mut().take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "BumpFixture leaked objects");
    }
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[rc_borrow_struct_mut_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(r.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        r.work_ratio <= work_cap,
        "{} work_ratio {:.2}x > {:.2}x",
        r.name,
        r.work_ratio,
        work_cap
    );
    r.assert_bytes(bytes)?;
    Ok(())
}

#[test]
fn t03_pmu_bump_bor_repeated_loop_zero_heap_alloc_and_linear_scaling_1x_to_8x() -> TestRes {
    let cu = compile_unit("pmu_bump_loop", PMU_BUMP_LOOP_SOURCE, MiddleEndLevel::Off)?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let make_fid = find_residual_func(&cu, "make_box")?;
    let run_fid = find_residual_func(&cu, "run_bump_reps")?;

    let report = check_scaling(
        "bump_bor_struct_mut_1x_to_8x",
        64,
        5,
        |reps| BumpFixture::new(&jit, make_fid, 256, reps),
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let box_ref = fx.box_val.borrow();
            assert!(box_ref.is_some(), "missing box_val");
            if let Some(b0) = box_ref.as_ref() {
                let reps_w = OwnedWord::int(fx.reps);
                let res = jit.call_func_owned(run_fid, &mut ctx, &[b0, &reps_w]);
                assert!(res.is_ok(), "run_bump_reps failed");
                if let Ok(b1) = res {
                    let _ = ctx.heap.release(b1);
                }
            }
        },
    )?;
    assert_pmu_report(&report, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn t04_pmu_negative_controls_fail_closed() -> TestRes {
    let quad_err = check_scaling(
        "neg_ctrl_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_err:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation under ExpectZero"
    );
    Ok(())
}
