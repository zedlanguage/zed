//! Per-field `RecordMake`/`RecordWith`/`RecordGet` atom-taint precision,
//! `RecordGet` prefix fusion in `ssa_flat_else`, and chained/branched `.set`
//! loop SSA fix: 4-way differential parity (`< 1 MB` stripped AOT ELF, `0`
//! debug bytes, `0` RPATHs, `0` compiler symbols, `live_objects() == 0`),
//! `0` boxed `f64` hot-loop fallback, Release vs `--opt off` Core-0 Hardware-PMU
//! speedup, `1x -> 8x` scaling (`ExpectZero` + `MustAllocate`), and all 3
//! fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, ValRepr, analyze_module_opts};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, ZirType};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

/// Multi-field SoA physics-style record with 1 atom-tainted `status: int | #idle`
/// field and clean `[f64]` arrays.
const SRC_SOA_WORLD_TAINTED_STATUS: &str = r#"
type World = { status: int | #idle, px: [f64], vx: [f64], mass: [f64] };

make_world(active: int) -> World {
  st: int | #idle = if active > 0 { active } else { #idle };
  px = [1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
  vx = [0.25, -0.5, 0.75, -0.25, 0.5, -0.75, 0.125, -0.125];
  mass = [2.0, 1.5, 3.0, 2.5, 1.0, 4.0, 2.0, 3.5];
  { .status = st; .px = px; .vx = vx; .mass = mass; }
}

step_world_direct(w: World, steps: int) -> int {
  dt = 0.015625;
  acc = loop k {
    initial s: f64 = 0.0;
    while k < steps;
    idx = k mod 8;
    x = w.px[idx] else #outOfBounds -> 0.0;
    v = w.vx[idx] else #outOfBounds -> 0.0;
    m = w.mass[idx] else #outOfBounds -> 1.0;
    f1 = -4.0 * x - 0.125 * v;
    v1 = v + (f1 * 0.25) * dt;
    x1 = x + v1 * dt;
    f2 = -4.0 * x1 - 0.125 * v1;
    v2 = v1 + (f2 * 0.25) * dt;
    x2 = x1 + v2 * dt;
    f3 = -4.0 * x2 - 0.125 * v2;
    v3 = v2 + (f3 * 0.25) * dt;
    x3 = x2 + v3 * dt;
    ke = 0.5 * m * v3 * v3;
    pe = 2.0 * x3 * x3;
    dx = x3 - x;
    s' = s + ke + pe + dx * dx;
    s'
  };
  if acc > 0.0 { 1000 + steps } else { 0 }
}

check_status(w: World) -> int = w.status else #idle -> 777;

main() -> int {
  w1 = make_world(1);
  w0 = make_world(0);
  step_world_direct(w1, 32) + check_status(w1) + check_status(w0)
}
"#;

/// Allocating SoA constructor for `MustAllocate` 1x -> 8x scaling proof.
const SRC_SOA_ALLOC_SCALING: &str = r#"
build_soa_sum(n: int) -> int {
  xs = loop i { initial a: [f64] = []; while i < n; a' = a.push(1.5); a' };
  xs.len
}
main() -> int = build_soa_sum(16);
"#;

/// Chained `.set` AND `if/else` branched `.set` inside a `Theta` loop (P2 regression).
const SRC_CHAINED_AND_BRANCHED_SET: &str = r#"
chained_set_loop(steps: int) -> int {
  init = [10, 20, 30, 40, 50, 60, 70, 80];
  fin = loop i {
    initial lvx: [int] = init;
    while i < steps;
    a = i mod 8; b = (i + 3) mod 8;
    va = lvx[a] else #outOfBounds -> 0;
    vb = lvx[b] else #outOfBounds -> 0;
    imp = (i mod 4) + 1;
    vx1 = lvx.set(a, va + imp) else #outOfBounds -> lvx;
    lvx' = vx1.set(b, vb - imp) else #outOfBounds -> vx1;
    lvx'
  };
  (fin[0] else #outOfBounds -> 0)
    + (fin[3] else #outOfBounds -> 0)
    + (fin[7] else #outOfBounds -> 0)
}

branched_set_loop(steps: int) -> int {
  init = [100, 200, 300, 400, 500, 600, 700, 800];
  fin = loop i {
    initial lvx: [int] = init;
    while i < steps;
    a = i mod 8; b = (i + 5) mod 8;
    va = lvx[a] else #outOfBounds -> 0;
    vb = lvx[b] else #outOfBounds -> 0;
    imp = (i mod 8) + 1;
    vx1 = lvx.set(a, va + imp) else #outOfBounds -> lvx;
    lvx' = if (i mod 2) == 0 {
      vx1.set(b, vb - imp) else #outOfBounds -> vx1
    } else {
      vx1.set(a, va - imp) else #outOfBounds -> vx1
    };
    lvx'
  };
  (fin[0] else #outOfBounds -> 0)
    + (fin[2] else #outOfBounds -> 0)
    + (fin[5] else #outOfBounds -> 0)
}

main() -> int = chained_set_loop(24) + branched_set_loop(24);
"#;

fn compile_jit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    let unit = compile_source_with_mode(&format!("{tag}.zed"), src, cfg, DotAssign)?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: if matches!(level, MiddleEndLevel::Off) {
                OptLevel::Fast
            } else {
                OptLevel::Speed
            },
            enable_proof_opts: !matches!(level, MiddleEndLevel::Off),
            atoms: unit.atoms,
        },
    )?;
    Ok((unit, jit))
}

fn assert_4way_oracle(tag: &str, src: &str, expected: Option<i64>) -> TestRes {
    let ocfg = OracleConfig {
        enable_proof_opts: true,
        strip_aot: true,
        ..OracleConfig::default()
    };
    let rep = verify_differential_with_mode(&format!("{tag}.zed"), src, &ocfg, DotAssign)?;
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] stripped AOT ELF {} B >= {MAX_STANDALONE_AOT_BYTES} B",
        rep.aot_size_bytes
    );
    if let Some(exp) = expected {
        let (unit, jit) = compile_jit(tag, src, MiddleEndLevel::Release)?;
        let main_sym = unit.interner.get("main").ok_or("missing main")?;
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        let val = out.as_ref(&ctx.heap)?.as_word().as_int();
        ctx.heap.release(out)?;
        assert_eq!(ctx.heap.live_objects(), 0, "[{tag}] RC leak in JIT");
        assert_eq!(val, Some(exp), "[{tag}] JIT value mismatch");
    }
    Ok(())
}

fn count_f64_ops_in_func(
    unit: &zed_driver::CompiledUnit,
    func_name: &str,
) -> Result<(usize, usize), Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let (module, interner) = (&res.residual_module, &unit.interner);
    let sym = interner.get(func_name).ok_or("missing func sym")?;
    let (_, func) = module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| f.name == sym)
        .ok_or("missing func")?;
    let plan = analyze_module_opts(module, &res.residual_rc_plan, true);
    let (mut unboxed, mut boxed, mut stack) = (0usize, 0usize, vec![func.body]);
    while let Some(rid) = stack.pop() {
        for &nid in module.regions.get(rid).map_or(&[][..], |r| &r.nodes) {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Prim(PrimOp::Add | PrimOp::Sub | PrimOp::Mul) => {
                    if let Some(&out) = module.node_outputs(nid).and_then(|o| o.first()) {
                        match plan.repr(out) {
                            ValRepr::UnboxedF64 => unboxed += 1,
                            ValRepr::BoxedWord
                                if matches!(
                                    module.edge_fact(out).map(|f| &f.ty),
                                    Some(ZirType::F64)
                                ) =>
                            {
                                boxed += 1
                            }
                            _ => {}
                        }
                    }
                }
                NodeKind::Theta { body } | NodeKind::Lambda { body, .. } => stack.push(body),
                NodeKind::Gamma { branches }
                | NodeKind::ParBool { branches, .. }
                | NodeKind::ParFork { branches, .. }
                | NodeKind::DagSchedule {
                    chunks: branches, ..
                } => stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[])),
                NodeKind::ElseHandle {
                    body,
                    arms,
                    default_arm,
                } => {
                    stack.push(body);
                    for arm in module.else_arms(arms).unwrap_or(&[]) {
                        stack.push(arm.handler);
                    }
                    if let Some(d) = default_arm {
                        stack.push(d);
                    }
                }
                _ => {}
            }
        }
    }
    Ok((unboxed, boxed))
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[record_field_taint_soa_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

struct WorldFixture {
    n: i64,
    ctx: RefCell<RtContext>,
    world: OwnedWord,
}

impl Drop for WorldFixture {
    fn drop(&mut self) {
        let mut ctx = self.ctx.borrow_mut();
        let w = std::mem::replace(&mut self.world, OwnedWord::int(0));
        let _ = ctx.heap.release(w);
        assert_eq!(ctx.heap.live_objects(), 0, "WorldFixture RC leak on drop");
    }
}

struct IntFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl IntFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

fn run_world_pmu(tag: &str, level: MiddleEndLevel) -> Result<ScalingReport, Box<dyn Error>> {
    let (u, j) = compile_jit(tag, SRC_SOA_WORLD_TAINTED_STATUS, level)?;
    let mk_sym = u.interner.get("make_world").ok_or("missing make_world")?;
    let st_sym = u
        .interner
        .get("step_world_direct")
        .ok_or("missing step_world_direct")?;
    Ok(check_scaling(
        tag,
        1_000,
        5,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let one = OwnedWord::int(1);
            let world = j
                .call_by_name_owned(mk_sym, &mut ctx, &[&one])
                .unwrap_or_else(|_| OwnedWord::int(0));
            WorldFixture {
                n: i64::try_from(n).unwrap_or(i64::MAX),
                ctx: RefCell::new(ctx),
                world,
            }
        },
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let steps = OwnedWord::int(fx.n);
            let Ok(out) = j.call_by_name_owned(st_sym, &mut ctx, &[&fx.world, &steps]) else {
                assert_eq!(0usize, 1usize, "{tag}: step_world_direct failed");
                return 0;
            };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            black_box(v.cast_unsigned())
        },
    )?)
}

#[test]
fn p0_p1_p2_4way_differential_parity_and_unboxed_f64_proof() -> TestRes {
    assert_4way_oracle(
        "soa_world_tainted_status",
        SRC_SOA_WORLD_TAINTED_STATUS,
        Some(1810),
    )?;
    assert_4way_oracle("soa_alloc_scaling", SRC_SOA_ALLOC_SCALING, Some(16))?;
    assert_4way_oracle(
        "chained_and_branched_set",
        SRC_CHAINED_AND_BRANCHED_SET,
        None,
    )?;

    let (unit, _) = compile_jit(
        "soa_unbox_check",
        SRC_SOA_WORLD_TAINTED_STATUS,
        MiddleEndLevel::Release,
    )?;
    let (unboxed_f64, boxed_f64) = count_f64_ops_in_func(&unit, "step_world_direct")?;
    eprintln!(
        "[record_field_taint_soa_pmu] step_world_direct f64: unboxed={unboxed_f64}, boxed={boxed_f64}"
    );
    assert!(
        unboxed_f64 >= 4,
        "expected >= 4 unboxed f64 ops in step_world_direct, got {unboxed_f64}"
    );
    assert_eq!(
        boxed_f64, 0,
        "tainted World.status leaked into clean World.px/vx/mass f64 ops!"
    );
    Ok(())
}

#[test]
fn pmu_soa_world_direct_fusion_zero_alloc_1x_to_8x_and_speedup() -> TestRes {
    let rep_rel = run_world_pmu("soa_world_direct_rel_1k_to_8k", MiddleEndLevel::Release)?;
    rep_rel.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
    assert_pmu_report(&rep_rel, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    let rep_off = run_world_pmu("soa_world_direct_off_1k_to_8k", MiddleEndLevel::Off)?;
    let speedup = rep_off.work_large as f64 / rep_rel.work_large.max(1) as f64;
    eprintln!(
        "[record_field_taint_soa_pmu] step_world_direct Release vs Off @8k: {} vs {} ({speedup:.2}x)",
        rep_rel.work_large, rep_off.work_large
    );
    assert!(
        rep_rel.work_large * 3 < rep_off.work_large,
        "expected > 3x retired-instruction speedup, got {speedup:.2}x"
    );

    let (u_alloc, j_alloc) = compile_jit(
        "soa_alloc_rel",
        SRC_SOA_ALLOC_SCALING,
        MiddleEndLevel::Release,
    )?;
    let alloc_sym = u_alloc
        .interner
        .get("build_soa_sum")
        .ok_or("missing build_soa_sum")?;
    let rep_alloc = check_scaling(
        "soa_alloc_must_alloc_512_to_4096",
        512,
        5,
        IntFixture::new,
        |fx| {
            let mut ctx = fx.ctx.borrow_mut();
            let arg = OwnedWord::int(fx.n);
            let Ok(out) = j_alloc.call_by_name_owned(alloc_sym, &mut ctx, &[&arg]) else {
                assert_eq!(0usize, 1usize, "build_soa_sum failed");
                return 0;
            };
            let v = out
                .as_ref(&ctx.heap)
                .ok()
                .and_then(|r| r.as_word().as_int())
                .unwrap_or(-1);
            assert!(ctx.heap.release(out).is_ok());
            assert_eq!(ctx.heap.live_objects(), 0, "RC leak in build_soa_sum");
            black_box(v.cast_unsigned())
        },
    )?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 4.5 })?;
    assert_pmu_report(&rep_alloc, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn pmu_record_field_taint_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic_256_to_2048",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            acc
        },
    );
    match quad {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => assert!(ratio > 20.0),
        other => return Err(format!("expected WorkLimitExceeded, got {other:?}").into()),
    }

    let alloc_rep = check_scaling(
        "neg_ctrl_unexpected_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    match alloc_rep.assert_bytes(BytesExpectation::ExpectZero) {
        Err(BenchError::UnexpectedAllocation { .. }) => {}
        other => return Err(format!("expected UnexpectedAllocation, got {other:?}").into()),
    }

    let sub_rep = check_scaling(
        "neg_sub_lcg_const_work",
        1_000,
        5,
        |n| n,
        |&n| {
            let mut x = (n as u64) | 1;
            for _ in 0..64 {
                x = x.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(x)
        },
    )?;
    if sub_rep
        .assert_work(WorkExpectation::Linear { min_ratio: 5.0 })
        .is_ok()
    {
        return Err("expected Linear min_ratio rejection on O(1) LCG".into());
    }
    Ok(())
}
