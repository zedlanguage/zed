//! Perceus liveness precision & early-drop / dismantle reuse verification:
//! - Pure borrow-read hoisting across `Gamma`, `ElseHandle`, and `Theta` latches
//! - Barrier-based `DismantleTake` across multiple `ElseHandle`s & prior borrowed calls
//! - 4-way `< 1 MB` stripped AOT ELF parity under `ZED_RT_ASSERT_UNIQUE=1`
//! - Core-0 hardware-PMU `1x -> 8x` scaling (`ExpectZero` + `MustAllocate`) & fail-closed controls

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
use zed_zir::{FuncId, RcOp, RegionId, ZirModule, plan_module_rc, verify_rc_balance};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const LIVENESS_PRECISION_SOURCE: &str = r#"
struct State { n: int, xs: [f64] }
sum_state(s: State) -> f64 {
  loop i {
    initial .acc = 0.0;
    while i < s.n;
    v = s.xs[i] else #outOfBounds -> 0.0;
    acc' = acc + v;
  }.acc
}
step_with_len(xs: [f64], i: int, v: f64) -> ([f64], int) {
  xs2 = xs.set(i, v) else #outOfBounds -> xs;
  n = xs.len();
  (xs2, n)
}
branch_bump_and_len(xs: [f64], flag: bool) -> ([f64], int) {
  xs2 = if flag {
    xs.set(0, 42.0) else #outOfBounds -> xs
  } else {
    xs
  };
  n = xs.len();
  (xs2, n)
}
update_slot_two_else(s: State, i: int) -> State {
  v = s.xs[i] else #outOfBounds -> 0.0;
  xs2 = s.xs.set(i, v + 1.0) else #outOfBounds -> s.xs;
  s with { xs = xs2 }
}
read_then_update_state(s: State, i: int) -> (State, f64) {
  total = sum_state(s);
  xs2 = s.xs.set(i, total * 0.01) else #outOfBounds -> s.xs;
  (s with { xs = xs2 }, total)
}
main() -> int {
  (a1, n1) = step_with_len([1.0, 2.0, 3.0, 4.0], 1, 10.0);
  (a2, n2) = branch_bump_and_len(a1, true);
  s0 = State(n: n1, xs: a2);
  s1 = update_slot_two_else(s0, 2);
  (s2, tot) = read_then_update_state(s1, 3);
  final_sum = sum_state(s2);
  int(final_sum + tot + f64(n2)) else #notFinite -> 0
}
"#;

const PMU_LIVENESS_LOOP_SOURCE: &str = r#"
struct State { n: int, xs: [f64] }
make_state(n: int) -> State {
  xs = loop i {
    initial .arr: [f64] = [];
    while i < n;
    arr' = arr.push(f64(i) * 0.25);
  }.arr;
  State(n: n, xs: xs)
}
sum_first4(s: State) -> f64 {
  v0 = s.xs[0] else #outOfBounds -> 0.0;
  v1 = s.xs[1] else #outOfBounds -> 0.0;
  v2 = s.xs[2] else #outOfBounds -> 0.0;
  v3 = s.xs[3] else #outOfBounds -> 0.0;
  v0 + v1 + v2 + v3
}
update_slot_two_else(s: State, i: int) -> State {
  v = s.xs[i] else #outOfBounds -> 0.0;
  xs2 = s.xs.set(i, v + 1.0) else #outOfBounds -> s.xs;
  s with { xs = xs2 }
}
read_then_update_state(s: State, i: int) -> State {
  head = sum_first4(s);
  xs2 = s.xs.set(i, head * 0.125) else #outOfBounds -> s.xs;
  s with { xs = xs2 }
}
branch_step(xs: [f64], i: int, flag: bool) -> ([f64], int) {
  xs2 = if flag {
    xs.set(i, 3.5) else #outOfBounds -> xs
  } else {
    xs.set(i, 2.5) else #outOfBounds -> xs
  };
  n = xs.len();
  (xs2, n)
}
run_in_place_reps(s0: State, reps: int) -> State {
  loop r {
    initial .cur = s0; initial .idx = 0; initial .flag = true;
    while r < reps;
    s1 = update_slot_two_else(cur, idx);
    s2 = read_then_update_state(s1, idx);
    (xs3, n3) = branch_step(s2.xs, idx, flag);
    cur' = State(n: n3, xs: xs3);
    idx' = if idx + 1 < n3 { idx + 1 } else { 0 };
    flag' = !flag;
  }.cur
}
main() -> int {
  s = make_state(32);
  s2 = run_in_place_reps(s, 16);
  int(sum_first4(s2) * 100.0) else #notFinite -> 0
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

fn collect_func_regions(zir: &ZirModule, root: RegionId, out: &mut Vec<RegionId>) {
    out.push(root);
    let Some(reg) = zir.regions.get(root) else {
        return;
    };
    for &nid in &reg.nodes {
        let Some(node) = zir.nodes.get(nid) else {
            continue;
        };
        match node.kind {
            zed_zir::NodeKind::Gamma { branches } => {
                for &b in zir.gamma_branches(branches).unwrap_or(&[]) {
                    collect_func_regions(zir, b, out);
                }
            }
            zed_zir::NodeKind::Theta { body, .. } => collect_func_regions(zir, body, out),
            zed_zir::NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => {
                collect_func_regions(zir, body, out);
                for arm in zir.else_arms(arms).unwrap_or(&[]) {
                    collect_func_regions(zir, arm.handler, out);
                }
                if let Some(d) = default_arm {
                    collect_func_regions(zir, d, out);
                }
            }
            _ => {}
        }
    }
}

fn count_func_rc_ops(
    zir: &ZirModule,
    plan: &zed_zir::ModuleRcPlan,
    fid: FuncId,
) -> Result<(usize, usize), Box<dyn Error>> {
    let body = zir.funcs.get(fid).ok_or("missing func")?.body;
    let mut rids = Vec::new();
    collect_func_regions(zir, body, &mut rids);
    let mut dups = 0usize;
    let mut takes = 0usize;
    for rid in rids {
        let Some(rp) = plan.region(rid) else {
            continue;
        };
        let mut visit = |op: &RcOp| match op {
            RcOp::Dup(_) => dups += 1,
            RcOp::DismantleTake { .. } => takes += 1,
            _ => {}
        };
        rp.entry_ops.iter().chain(&rp.exit_ops).for_each(&mut visit);
        for &nid in &rp.node_order {
            if let Some(nops) = plan.node(nid) {
                nops.pre.iter().chain(&nops.post).for_each(&mut visit);
            }
        }
    }
    Ok((dups, takes))
}

#[test]
fn t01_liveness_tightening_eliminates_dups_and_enables_dismantle_across_control_flow() -> TestRes {
    let unit = compile_unit(
        "liveness_precision",
        LIVENESS_PRECISION_SOURCE,
        MiddleEndLevel::Off,
    )?;
    let zir = &unit.residual().ok_or("missing residual")?.residual_module;
    let rc_plan = plan_module_rc(zir)?;
    verify_rc_balance(zir, &rc_plan)?;

    for (fname, require_take) in [
        ("step_with_len", false),
        ("branch_bump_and_len", false),
        ("update_slot_two_else", true),
        ("read_then_update_state", true),
    ] {
        let fid = find_func(&unit, fname)?;
        let (dups, takes) = count_func_rc_ops(zir, &rc_plan, fid)?;
        assert_eq!(dups, 0, "{fname}: expected 0 Dup ops, got {dups}");
        if require_take {
            assert!(
                takes >= 1,
                "{fname}: expected >= 1 DismantleTake op, got {takes}"
            );
        }
    }
    Ok(())
}

#[test]
fn t02_four_way_differential_parity_and_stripped_aot_elf_under_1mb() -> TestRes {
    let out_dir = std::env::temp_dir().join("zed_perf_rc_liveness_precision_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src) in [
        ("liveness_precision_4way", LIVENESS_PRECISION_SOURCE),
        ("pmu_liveness_loop_4way", PMU_LIVENESS_LOOP_SOURCE),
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
            let fid = find_func(&cu, "main")?;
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

struct StateFixture {
    reps: i64,
    ctx: RefCell<RtContext>,
    state_val: RefCell<Option<OwnedWord>>,
}

impl StateFixture {
    fn new(jit: &JitModule, make_fid: FuncId, arr_len: i64, reps: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let arg = OwnedWord::int(arr_len);
        let res = jit.call_func_owned(make_fid, &mut ctx, &[&arg]);
        assert!(res.is_ok(), "make_state failed");
        Self {
            reps: reps as i64,
            ctx: RefCell::new(ctx),
            state_val: RefCell::new(res.ok()),
        }
    }
}

impl Drop for StateFixture {
    fn drop(&mut self) {
        let ctx = self.ctx.get_mut();
        if let Some(w) = self.state_val.get_mut().take() {
            let _ = ctx.heap.release(w);
        }
        assert_eq!(ctx.heap.live_objects(), 0, "StateFixture leaked objects");
    }
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[rc_liveness_precision_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{} B)",
        r.name,
        r.metric,
        r.work_ratio,
        r.work_small,
        r.work_large,
        r.bytes_ratio,
        r.bytes_small,
        r.bytes_large,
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
fn t03_pmu_liveness_tightening_zero_heap_alloc_and_linear_scaling_1x_to_8x() -> TestRes {
    let cu = compile_unit(
        "pmu_liveness_loop",
        PMU_LIVENESS_LOOP_SOURCE,
        MiddleEndLevel::Off,
    )?;
    let jit = compile_jit(&cu, OptLevel::Speed)?;
    let make_fid = find_func(&cu, "make_state")?;
    let run_fid = find_func(&cu, "run_in_place_reps")?;

    let zero_rep = check_scaling(
        "liveness_early_drop_in_place_1x_to_8x",
        64,
        5,
        |reps| StateFixture::new(&jit, make_fid, 256, reps),
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let st_ref = fx.state_val.borrow();
            assert!(st_ref.is_some(), "missing state_val");
            if let Some(s0) = st_ref.as_ref() {
                let reps_w = OwnedWord::int(fx.reps);
                let res = jit.call_func_owned(run_fid, &mut ctx, &[s0, &reps_w]);
                assert!(res.is_ok(), "run_in_place_reps failed");
                if let Ok(s1) = res {
                    let _ = ctx.heap.release(s1);
                }
            }
        },
    )?;
    assert_pmu_report(&zero_rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let alloc_rep = check_scaling(
        "make_state_linear_alloc_1x_to_8x",
        512,
        5,
        |n| (n as i64, RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT))),
        |(n, ctx_cell)| {
            let mut ctx = ctx_cell.borrow_mut();
            let n_w = OwnedWord::int(*n);
            let res = jit.call_func_owned(make_fid, &mut ctx, &[&n_w]);
            assert!(res.is_ok(), "make_state failed");
            if let Ok(st) = res {
                let _ = ctx.heap.release(st);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(&alloc_rep, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn t04_negative_controls_fail_closed() -> TestRes {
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

    let unit = compile_unit(
        "neg_ctrl_rc_verify",
        LIVENESS_PRECISION_SOURCE,
        MiddleEndLevel::Off,
    )?;
    let zir = &unit.residual().ok_or("missing residual")?.residual_module;
    let mut bad_plan = plan_module_rc(zir)?;
    let fid = find_func(&unit, "update_slot_two_else")?;
    let body = zir.funcs.get(fid).ok_or("missing body")?.body;
    if let Some(rp) = bad_plan.regions.get_mut(body) {
        rp.node_order.reverse();
    }
    assert!(
        verify_rc_balance(zir, &bad_plan).is_err(),
        "verify_rc_balance must fail closed on corrupted node_order"
    );
    Ok(())
}
