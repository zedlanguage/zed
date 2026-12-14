//! Wave O23 end-to-end verification suite: general nested-loop auto-vectorization,
//! auto-parallelization, invariant reduction hoisting, and unit-stride modulo
//! strength reduction (`loops(u)`, dependent `(i + j) mod u`, data-parallel maps,
//! SIMD reductions, 4-way differential parity, `< 1 MB` stripped AOT ELF,
//! `1-core == 2-core == 4-core == 8-core` determinism, negative controls, and
//! `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` hardware-PMU scaling).

#![forbid(unsafe_code)]

#[expect(dead_code, reason = "shared selfhost opt test helper")]
#[path = "r8_selfhost_port_opt/helpers.rs"]
mod opt_helpers;

use std::cell::RefCell;
use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling,
};
use zed_codegen::ssa_loop_vec_par::LoopIntElem::{I32, I64};
use zed_codegen::ssa_loop_vec_par::LoopVecParOp::{
    ArrayAddScalar, ArrayMulAddMap, DotProductReduce, WrapModSum,
};
use zed_codegen::ssa_loop_vec_par::{
    CompiledLoopVecParKernel, LoopDivByZero, LoopVecParOp, compile_loop_vec_par_jit,
    dump_loop_vec_par_clif, exec_array_add_scalar_i64, exec_data_parallel_mul_add_i64,
    exec_dependent_nested_mod_loop_i64, exec_dot_product_i64, exec_wrap_mod_sum,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{
    CompileConfig, CompiledUnit, MiddleEndLevel, OracleConfig, SyntaxMode,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_opt::{
    LoopNestOptConfig, LoopParVecPlan, OptLevel as ZirOptLevel, ParVecRejectReason,
    optimize_loop_nests, optimize_loop_nests_with_config,
};
use zed_rt::{DEFAULT_STACK_LIMIT, HeartbeatConfig, HeartbeatScheduler, OwnedWord, RtContext};
use zed_zir::{NodeKind, PrimOp, RegionKind, ZirModule, alpha_hash_module, validate_module};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TRes<T> = Result<T, Box<dyn Error>>;
type Res = TRes<()>;

const LINEAR_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

fn loops_u_oracle(n: i64, u: i64, r: i64) -> i64 {
    let (q, rem) = (n / u, n % u);
    q * (u * (u - 1) / 2) + rem * (rem - 1) / 2 + r
}

fn dep_ij_slot_oracle(i: i64, m: i64, u: i64, r: i64) -> i64 {
    (0..m).map(|j| (i + j).rem_euclid(u)).sum::<i64>() + r
}

fn compile_dot(name: &str, src: &str, lvl: MiddleEndLevel) -> TRes<CompiledUnit> {
    let cfg = CompileConfig::at(lvl);
    Ok(compile_source_with_mode(
        name,
        src,
        cfg,
        SyntaxMode::DotAssign,
    )?)
}

fn jit_op(op: LoopVecParOp) -> TRes<CompiledLoopVecParKernel> {
    Ok(compile_loop_vec_par_jit(op, OptLevel::Speed)?)
}

fn dump_unit_clif(u: &CompiledUnit) -> TRes<String> {
    let r = u.residual().ok_or("missing residual")?;
    let (m, rc) = (&r.residual_module, &r.residual_rc_plan);
    Ok(dump_module_clif(m, rc, u.atoms, OptLevel::Speed, true)?)
}

fn inner_mod_count(m: &ZirModule) -> usize {
    let is_mod = |&&n: &&zed_zir::NodeId| {
        m.nodes
            .get(n)
            .is_some_and(|nd| nd.kind == NodeKind::Prim(PrimOp::Mod))
    };
    m.regions
        .as_slice()
        .iter()
        .filter(|r| r.kind == RegionKind::ThetaBody)
        .flat_map(|r| r.nodes.iter())
        .filter(is_mod)
        .count()
}

fn assert_zero_clif_div_rem(clif: &str) {
    for tok in ["sdiv", "udiv", "srem", "urem"] {
        assert!(!clif.contains(tok), "unexpected `{tok}` in hot loop CLIF");
    }
}

fn assert_pmu(rep: &ScalingReport, work: WorkExpectation, bytes: BytesExpectation) -> Res {
    if std::env::var("ZED_BENCH_REQUIRE_PMU").as_deref() == Ok("1") {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    rep.assert_bytes(bytes)?;
    rep.assert_work(work)?;
    assert!(rep.work_ratio <= LINEAR_CAP);
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= HARD_LIMIT_RATIO);
    }
    Ok(())
}

const LOOPS_ZED_LIBRARY: &str = r#"
make_zeros(n: int) -> [int] =
  loop i { initial .a: [int] = []; while i < n; a' = a.push(0); }.a;

loops_refined(n: int[1..=4096], u: int[1..=100000], r: int[0..=4095]) -> int {
  outer = loop i {
    initial .a: [int] = make_zeros(n); while i < n;
    cur = a[i] else #outOfBounds -> 0;
    s = loop j { initial .acc: int = cur; while j < n; acc' = acc + (j mod u); }.acc;
    na: [int] = a.set(i, s + r) else #outOfBounds -> a;
    a' = na;
  };
  outer.a[r] else #outOfBounds -> -1
}

loops_prog(n: int, u: int, r: int) -> int | #divByZero =
  if n <= 0 { 0 } else {
    if u <= 0 { #divByZero } else {
      outer = loop i {
        initial .a: [int] = make_zeros(n); while i < n;
        cur = a[i] else #outOfBounds -> 0;
        s = loop j { initial .q: int = cur; while j < n; q' = q + (j mod u); }.q;
        na: [int] = a.set(i, s + r) else #outOfBounds -> a;
        a' = na;
      };
      outer.a[r] else #outOfBounds -> -1
    }
  };

dep_loops_prog(n: int, m: int, u: int, r: int) -> int | #divByZero =
  if n <= 0 { 0 } else {
    if u <= 0 { #divByZero } else {
      outer = loop i {
        initial .a: [int] = make_zeros(n); while i < n;
        cur = a[i] else #outOfBounds -> 0;
        s = loop j { initial .q: int = cur; while j < m; q' = q + ((i + j) mod u); }.q;
        na: [int] = a.set(i, s + r) else #outOfBounds -> a;
        a' = na;
      };
      outer.a[r] else #outOfBounds -> -1
    }
  };

vec_map_dot_prog(n: int) -> int {
  b = loop i { initial .x: [int] = []; while i < n; x' = x.push(i + 2); }.x;
  c = loop i { initial .x: [int] = []; while i < n; x' = x.push(3 * i + 1); }.x;
  d = loop i { initial .x: [int] = []; while i < n; x' = x.push(i - 4); }.x;
  a = loop i {
    initial .out: [int] = make_zeros(n); while i < n;
    v = (b[i] else #outOfBounds -> 0) * (c[i] else #outOfBounds -> 0) + (d[i] else #outOfBounds -> 0);
    no: [int] = out.set(i, v) else #outOfBounds -> out;
    out' = no;
  }.out;
  loop i { initial .s: int = 0; while i < n; s' = s + (a[i] else #outOfBounds -> 0); }.s
}
"#;

#[test]
fn wave_o23_four_way_parity_stripped_aot_and_selfhost_lockstep() -> Res {
    let (us, rs) = ([1i64, 2, 3, 7, 40, 997, 100_000], [0i64, 3, 11, 19]);
    let mut expected = 1i64;
    let mut src = String::from("//! Wave O23 4-way differential parity + selfhost lockstep.\n");
    src.push_str("import opt.loop_nest_opt.{test_loop_nest_opt};\n");
    src.push_str(LOOPS_ZED_LIBRARY);
    src.push_str("\n/// Combined oracle entry point.\nmain() -> int {\n");
    src.push_str("  base = if test_loop_nest_opt() then 1 else 0;\n  v = base");
    for &u in &us {
        for &r in &rs {
            expected += 2 * loops_u_oracle(24, u, r);
            let _ = write!(src, " + loops_refined(24, {u}, {r})");
            let _ = write!(src, " + (loops_prog(24, {u}, {r}) else #divByZero -> -999)");
        }
        expected += dep_ij_slot_oracle(7, 18, u, 7);
        let _ = write!(
            src,
            " + (dep_loops_prog(12, 18, {u}, 7) else #divByZero -> -999)"
        );
    }
    expected += (0..25i64)
        .map(|i| (i + 2) * (3 * i + 1) + (i - 4))
        .sum::<i64>();
    src.push_str(" + vec_map_dot_prog(25);\n  v\n}\n");
    opt_helpers::assert_4way_and_elf("wave_o23_4way", &src, &expected.to_string())
}

#[test]
fn wave_o23_clif_simd_ir_hoisting_and_zero_inner_div_verification() -> Res {
    let src_h = format!("{LOOPS_ZED_LIBRARY}\nmain() -> int = loops_refined(32, 7, 5);\n");
    let u_off = compile_dot("o23_off.zed", &src_h, MiddleEndLevel::Off)?;
    let u_rel = compile_dot("o23_rel.zed", &src_h, MiddleEndLevel::Release)?;
    let me = u_rel.middle_end.ok_or("missing middle_end")?;
    assert!(me.nested_reductions_hoisted >= 1 && me.iv_mod_strength_reduced >= 1);
    let rel_m = &u_rel.residual().ok_or("rel")?.residual_module;
    assert_eq!(inner_mod_count(rel_m), 0);
    assert_ne!(dump_unit_clif(&u_off)?, dump_unit_clif(&u_rel)?);

    let src_d = r#"
make_zeros(n: int) -> [int] = loop i { initial .a: [int] = []; while i < n; a' = a.push(0); }.a;
dep_only(n: int, m: int, u: int[1..=100000], r: int) -> int {
  outer = loop i {
    initial .a: [int] = make_zeros(n); while i < n;
    cur = a[i] else #outOfBounds -> 0;
    s = loop j { initial .q: int = cur; while j < m; q' = q + ((i + j) mod u); }.q;
    na: [int] = a.set(i, s + r) else #outOfBounds -> a;
    a' = na;
  };
  outer.a[r] else #outOfBounds -> -1
}
main() -> int = dep_only(16, 16, 7, 3);
"#;
    let u_dep = compile_dot("o23_dep.zed", src_d, MiddleEndLevel::Release)?;
    let d_me = u_dep.middle_end.ok_or("missing dep middle_end")?;
    assert!(d_me.nested_reductions_hoisted == 0 && d_me.iv_mod_strength_reduced >= 1);
    let dep_m = &u_dep.residual().ok_or("dep")?.residual_module;
    assert_eq!(inner_mod_count(dep_m), 0);

    for (elem, vt) in [(I64, "i64x2"), (I32, "i32x4")] {
        let cm = dump_loop_vec_par_clif(WrapModSum { elem }, OptLevel::Speed)?;
        assert_zero_clif_div_rem(&cm);
        for req in [vt, "splat", "iadd", "icmp", "bitselect"] {
            assert!(cm.contains(req), "missing `{req}` in WrapModSum CLIF");
        }
        for op in [
            ArrayMulAddMap { elem },
            ArrayAddScalar { elem },
            DotProductReduce { elem },
        ] {
            let clif = dump_loop_vec_par_clif(op, OptLevel::Speed)?;
            assert_zero_clif_div_rem(&clif);
            assert!(clif.contains(vt) && clif.contains("iadd"));
        }
    }
    Ok(())
}

#[test]
fn wave_o23_multicore_1_2_4_8_determinism_and_simd_kernels() -> Res {
    let (k_m64, k_m32) = (
        jit_op(WrapModSum { elem: I64 })?,
        jit_op(WrapModSum { elem: I32 })?,
    );
    let k_fma = jit_op(ArrayMulAddMap { elem: I64 })?;
    let (k_add, k_dot) = (
        jit_op(ArrayAddScalar { elem: I64 })?,
        jit_op(DotProductReduce { elem: I64 })?,
    );
    assert_eq!(k_m64.op(), WrapModSum { elem: I64 });

    for u in [1i64, 2, 3, 7, 40, 997, 100_000] {
        for (base, n) in [(0i64, 0i64), (0, 1), (0, 37), (13, 259)] {
            let exp = dep_ij_slot_oracle(base, n, u, 0);
            assert_eq!(exec_wrap_mod_sum(&k_m64, base, n, u)?, exp);
            assert_eq!(exec_wrap_mod_sum(&k_m32, base, n, u)?, exp);
        }
    }
    let n_map = 70_003usize;
    let b: Vec<i64> = (0..n_map).map(|i| (i as i64 % 97) - 41).collect();
    let c: Vec<i64> = (0..n_map).map(|i| (i as i64 % 89) + 3).collect();
    let d: Vec<i64> = (0..n_map).map(|i| (i as i64 % 53) - 17).collect();
    let exp_dot: i64 = b.iter().zip(&c).map(|(&x, &y)| x * y).sum();
    assert_eq!(exec_dot_product_i64(&k_dot, &b, &c), exp_dot);

    let (mut ref_dep, mut ref_map) = (Vec::new(), Vec::new());
    for workers in [1usize, 2, 4, 8] {
        let sched = HeartbeatScheduler::new(HeartbeatConfig::with_workers(workers))?;
        let (mut a_dep, mut a_map) = (vec![0i64; 1024], vec![0i64; n_map]);
        exec_dependent_nested_mod_loop_i64(&k_m64, &sched, &mut a_dep, 96, 37, 19, false)?;
        exec_data_parallel_mul_add_i64(&k_fma, &sched, (&b, &c, &d), &mut a_map, false);
        exec_array_add_scalar_i64(&k_add, &sched, &mut a_map, 101, false);
        sched.shutdown();
        if workers == 1 {
            assert_eq!(a_dep[513], dep_ij_slot_oracle(513, 96, 37, 19));
            assert_eq!(a_map[70_002], b[70_002] * c[70_002] + d[70_002] + 101);
            (ref_dep, ref_map) = (a_dep, a_map);
        } else {
            assert_eq!((&a_dep, &a_map), (&ref_dep, &ref_map));
        }
    }
    Ok(())
}

#[test]
fn wave_o23_negative_controls_traps_deps_crypto_and_float() -> Res {
    let k_mod = jit_op(WrapModSum { elem: I64 })?;
    assert_eq!(exec_wrap_mod_sum(&k_mod, 0, 16, 0), Err(LoopDivByZero));
    assert_eq!(exec_wrap_mod_sum(&k_mod, 0, 0, 0), Ok(0));
    let trap_src = format!(
        "{LOOPS_ZED_LIBRARY}\n\
         main() -> (int, int) = (\
           loops_prog(4, 0, 0) else #divByZero -> -77, \
           loops_prog(0, 0, 0) else #divByZero -> -88\
         );\n"
    );
    let oc = OracleConfig::default();
    let rep = verify_differential_with_mode("o23_trap", &trap_src, &oc, SyntaxMode::DotAssign)?;
    assert_eq!(rep.kernel_canonical, "tuple:(int:-77,int:0)");
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let neg_zed = r#"
@cryptosafe
crypto_nested(n: int, u: int) -> int = loop i {
  initial .tot: int = 0; while i < n;
  tot' = loop j { initial .s: int = tot; while j < n; s' = s + j + u; }.s;
}.tot;

dep_recurrence(a0: [int], n: int) -> [int] = loop i {
  initial .a: [int] = a0; while i < n;
  prev = if i == 0 then 0 else (a[i - 1] else #outOfBounds -> 0);
  na: [int] = a.set(i, prev + 1) else #outOfBounds -> a;
  a' = na;
}.a;

ieee_float_nested(n: int) -> f64 = loop i {
  initial .acc: f64 = 0.0; while i < n;
  acc' = loop j { initial .s: f64 = acc; while j < n; s' = s + 0.25; }.s;
}.acc;

main() -> int =
  crypto_nested(6, 3) + dep_recurrence([1, 2, 3, 4], 4).len
    + (if ieee_float_nested(4) > 0.0 then 1 else 0);
"#;
    let neg_u = compile_dot("o23_neg.zed", neg_zed, MiddleEndLevel::Off)?;
    let neg_m = &neg_u.elaborated().ok_or("neg")?.module;
    let opt = optimize_loop_nests(neg_m, ZirOptLevel::Release);
    validate_module(&opt.module)?;
    assert!(opt.report.cryptosafe_skipped >= 1 && opt.report.nested_reductions_hoisted == 0);
    for reason in [
        ParVecRejectReason::CryptosafeRegion,
        ParVecRejectReason::CrossIterationDependence,
        ParVecRejectReason::StrictIeeeFloatReduction,
    ] {
        let rej = LoopParVecPlan::Rejected { reason };
        assert!(opt.plans.iter().any(|e| e.plan == rej));
    }
    Ok(())
}

#[test]
fn wave_o23_negative_controls_cryptosafe_hash_and_nothreads_pe() -> Res {
    let cs_only = "@cryptosafe\nmain() -> int =\n  \
                   loop j { initial .s: int = 0; while j < 8; s' = s + j; }.s;\n";
    let cs_u = compile_dot("o23_cs.zed", cs_only, MiddleEndLevel::Off)?;
    let cs_m = &cs_u.elaborated().ok_or("cs")?.module;
    let cs_opt = optimize_loop_nests(cs_m, ZirOptLevel::Release);
    let (h1, h0) = (
        alpha_hash_module(&cs_opt.module, &cs_u.interner)?,
        alpha_hash_module(cs_m, &cs_u.interner)?,
    );
    assert_eq!(h1, h0);

    let dp_src = format!("{LOOPS_ZED_LIBRARY}\nmain() -> int = vec_map_dot_prog(8);\n");
    let dp_u = compile_dot("o23_nt.zed", &dp_src, MiddleEndLevel::Off)?;
    let dp_m = &dp_u.elaborated().ok_or("nt")?.module;
    let nt = LoopNestOptConfig {
        no_threads: true,
        parallel_workers: 8,
        ..LoopNestOptConfig::default()
    };
    for e in optimize_loop_nests_with_config(dp_m, &nt).plans {
        assert!(!matches!(
            e.plan,
            LoopParVecPlan::DataParallel { parallel_chunks, .. }
            | LoopParVecPlan::SimdReduction { parallel_chunks, .. } if parallel_chunks > 1
        ));
    }
    let k_mod = jit_op(WrapModSum { elem: I64 })?;
    let sched4 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(4))?;
    let mut a_ser = vec![0i64; 1024];
    exec_dependent_nested_mod_loop_i64(&k_mod, &sched4, &mut a_ser, 96, 17, 5, true)?;
    let st = sched4.stats();
    sched4.shutdown();
    assert_eq!((st.total_joins, st.promoted_tasks), (0, 0));
    assert_eq!(a_ser[7], dep_ij_slot_oracle(7, 96, 17, 5));
    Ok(())
}

#[test]
fn wave_o23_hardware_pmu_1x_to_8x_scaling_and_negative_controls() -> Res {
    let loops_src = format!("{LOOPS_ZED_LIBRARY}\nmain() -> int = loops_refined(16, 40, 3);\n");
    let unit = compile_dot("o23_pmu.zed", &loops_src, MiddleEndLevel::Release)?;
    let me = unit.middle_end.ok_or("pmu me")?;
    assert!(me.nested_reductions_hoisted >= 1 && me.iv_mod_strength_reduced >= 1);
    let res = unit.residual().ok_or("pmu res")?;
    let jcfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, jcfg)?;
    let sym = unit.interner.get("loops_refined").ok_or("loops_refined")?;
    let mk_fx = |n: usize| {
        let args = [
            OwnedWord::int(n as i64),
            OwnedWord::int(40),
            OwnedWord::int(17),
        ];
        (RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)), args)
    };
    let run_loops = |(c, a): &(RefCell<RtContext>, [OwnedWord; 3])| {
        let mut ctx = c.borrow_mut();
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&a[0], &a[1], &a[2]]) else {
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        let _ = ctx.heap.release(out);
        assert_eq!(ctx.heap.live_objects(), 0);
        black_box(v as u64)
    };
    let rep_l = check_scaling("o23_loops_250_to_2000_o_n", 250, 5, mk_fx, run_loops)?;
    assert_pmu(
        &rep_l,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::MustAllocate,
    )?;

    let k_mod = jit_op(WrapModSum { elem: I64 })?;
    let sched1 = HeartbeatScheduler::new(HeartbeatConfig::with_workers(1))?;
    let run_dep = |c: &RefCell<Vec<i64>>| {
        let mut b = c.borrow_mut();
        let _ = exec_dependent_nested_mod_loop_i64(
            &k_mod,
            &sched1,
            black_box(&mut b),
            64,
            37,
            11,
            true,
        );
        black_box(b[0] as u64)
    };
    let rep_d = check_scaling(
        "o23_dep_m64_n128_to_1024",
        128,
        5,
        |n| RefCell::new(vec![0i64; n]),
        run_dep,
    )?;
    sched1.shutdown();
    assert_pmu(
        &rep_d,
        WorkExpectation::Linear { min_ratio: 4.5 },
        BytesExpectation::ExpectZero,
    )
}

#[test]
fn wave_o23_pmu_negative_controls() -> Res {
    let run_q = |&n: &i64| {
        let mut s = 0i64;
        for i in 0..n {
            for j in 0..n {
                s = s.wrapping_add(black_box((i + j) % 37));
            }
        }
        black_box(s)
    };
    let res_q = check_scaling("o23_neg_q", 64, 3, |n| n as i64, run_q);
    assert!(matches!(res_q, Err(BenchError::WorkLimitExceeded { .. })));
    let run_a = |&n: &usize| black_box((0..n as i64).collect::<Vec<_>>().len());
    let rep_a = check_scaling("o23_neg_a", 64, 3, |n| n, run_a)?;
    let res_a = rep_a.assert_bytes(BytesExpectation::ExpectZero);
    assert!(matches!(
        res_a,
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
