//! High-arity (`9..=32`) scalar `Theta` loop unboxing:
//! zero boxed `zed_jit_int_*` / `zed_jit_f64_*` indirect calls in native CLIF
//! on 10-, 14-, and 20-variable decoder/physics loops, `>= 3x` Core-0 PMU
//! retired-instruction speedup on the 14-var decoder loop, `ExpectZero` heap
//! scaling (`1x -> 8x`), 4-way `< 1 MB` stripped ELF parity (`live_objects() == 0`),
//! and all 3 fail-closed negative controls (`neg_super`, `neg_sub`, `neg_alloc`).

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_intern::Interner;
use zed_num::Int;
use zed_opt::{MAX_UNPACK_ARITY, unpack_theta_aggregate_state};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::Span;
use zed_zir::{
    ConstVal, EdgeFact, ModuleBuilder, ParamSpec, PrimOp, RegionKind, ValueId, ZirModule, ZirType,
};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtFixture {
    n: i64,
    ctx: RefCell<RtContext>,
}

impl RtFixture {
    fn new(n: usize) -> Self {
        Self {
            n: i64::try_from(n).unwrap_or(i64::MAX),
            ctx: RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        }
    }
}

const SRC_DECODER_10VAR: &str = r#"
bench_dec_10var(n: int[0..=200000]) -> int {
  loop step {
    initial pos: int[0..=200000] = 0;
    initial doc_id: int[0..=2147483646] = 0;
    initial map_cnt: int[0..=200000] = 0;
    initial map_sum: int[0..=2147483646] = 0;
    initial title_h: int[0..=2147483646] = 17;
    initial sum_h: int[0..=2147483646] = 31;
    initial blob_h: int[0..=2147483646] = 53;
    initial tag_cnt: int[0..=200000] = 0;
    initial tag_first: int[-1..=200000] = -1;
    initial tag_last: int[0..=200000] = 0;
    while pos < n;
    tag = bitAnd(pos * 13 + 7, 7);
    if tag == 0 {
      doc_id' = bitAnd(doc_id + pos + 1, 2147483646);
    } else if tag == 1 {
      map_cnt' = min(map_cnt + 1, 200000);
      map_sum' = bitAnd(map_sum + pos * 3 + 5, 2147483646);
    } else if tag == 2 {
      title_h' = bitAnd(title_h * 31 + pos, 2147483646);
    } else if tag == 3 {
      sum_h' = bitAnd(sum_h * 31 + pos + 2, 2147483646);
    } else if tag == 4 {
      tag_first' = if tag_first < 0 { pos } else { tag_first };
      tag_last' = pos;
      tag_cnt' = min(tag_cnt + 1, 200000);
    } else {
      blob_h' = bitAnd(blob_h * 17 + pos + 9, 2147483646);
    };
    pos' = min(pos + 1, 200000);
    if pos' < n { 0 } else {
      a = doc_id' + map_cnt' + map_sum' + title_h' + sum_h';
      b = blob_h' + tag_cnt' + max(tag_first', 0) + tag_last';
      bitAnd(a + b, 2147483646)
    }
  }
}
main() -> int = bench_dec_10var(64);
"#;

const SRC_DECODER_14VAR: &str = r#"
bench_dec_14var(n: int[0..=200000]) -> int {
  loop step {
    initial pos: int[0..=200000] = 0;
    initial mask_lo: int[0..=2147483646] = 0;
    initial mask_hi: int[0..=2147483646] = 0;
    initial spd_lo: int[0..=2147483646] = 0;
    initial spd_hi: int[0..=2147483646] = 0;
    initial hdg_lo: int[0..=2147483646] = 0;
    initial hdg_hi: int[0..=2147483646] = 0;
    initial ax_lo: int[0..=2147483646] = 0;
    initial ax_hi: int[0..=2147483646] = 0;
    initial ay_lo: int[0..=2147483646] = 0;
    initial ay_hi: int[0..=2147483646] = 0;
    initial gnss: int[0..=1] = 0;
    initial ebrk: int[0..=1] = 0;
    initial frame_h: int[0..=2147483646] = 19;
    while pos < n;
    fnum = bitAnd(pos, 7);
    lo = bitAnd(pos * 17 + 3, 65535);
    hi = bitAnd(pos * 29 + 11, 65535);
    if fnum == 0 {
      mask_lo' = lo;
      mask_hi' = hi;
    } else if fnum == 1 {
      spd_lo' = lo;
      spd_hi' = hi;
    } else if fnum == 2 {
      hdg_lo' = lo;
      hdg_hi' = hi;
    } else if fnum == 3 {
      ax_lo' = lo;
      ax_hi' = hi;
    } else if fnum == 4 {
      ay_lo' = lo;
      ay_hi' = hi;
    } else if fnum == 5 {
      gnss' = bitAnd(lo, 1);
    } else if fnum == 6 {
      ebrk' = bitAnd(hi, 1);
    } else {
      frame_h' = bitAnd(frame_h * 31 + lo + hi, 2147483646);
    };
    pos' = min(pos + 1, 200000);
    if pos' < n { 0 } else {
      s0 = mask_lo' + mask_hi' + spd_lo' + spd_hi' + hdg_lo' + hdg_hi';
      s1 = ax_lo' + ax_hi' + ay_lo' + ay_hi' + gnss' + ebrk' + frame_h';
      bitAnd(s0 + s1, 2147483646)
    }
  }
}
main() -> int = bench_dec_14var(64);
"#;

const SRC_PHYSICS_20VAR: &str = r#"
bench_phys_20var(n: int[0..=200000]) -> int {
  loop step {
    initial i: int[0..=200000] = 0;
    initial x0: f64 = 1.0;
    initial y0: f64 = 2.0;
    initial z0: f64 = 3.0;
    initial vx0: f64 = 0.01;
    initial vy0: f64 = -0.02;
    initial vz0: f64 = 0.03;
    initial x1: f64 = -1.5;
    initial y1: f64 = 0.5;
    initial z1: f64 = 1.25;
    initial vx1: f64 = -0.01;
    initial vy1: f64 = 0.02;
    initial vz1: f64 = -0.015;
    initial x2: f64 = 0.75;
    initial y2: f64 = -1.25;
    initial z2: f64 = 0.5;
    initial vx2: f64 = 0.005;
    initial vy2: f64 = -0.005;
    initial vz2: f64 = 0.01;
    initial energy_acc: int[0..=2147483646] = 0;
    while i < n;
    x0' = x0 + vx0 * 0.01;
    y0' = y0 + vy0 * 0.01;
    z0' = z0 + vz0 * 0.01;
    vx0' = vx0 * 0.9999 + 0.0001 * (x1 - x0);
    vy0' = vy0 * 0.9999 + 0.0001 * (y1 - y0);
    vz0' = vz0 * 0.9999 + 0.0001 * (z1 - z0);
    x1' = x1 + vx1 * 0.01;
    y1' = y1 + vy1 * 0.01;
    z1' = z1 + vz1 * 0.01;
    vx1' = vx1 * 0.9999 + 0.0001 * (x2 - x1);
    vy1' = vy1 * 0.9999 + 0.0001 * (y2 - y1);
    vz1' = vz1 * 0.9999 + 0.0001 * (z2 - z1);
    x2' = x2 + vx2 * 0.01;
    y2' = y2 + vy2 * 0.01;
    z2' = z2 + vz2 * 0.01;
    vx2' = vx2 * 0.9999 + 0.0001 * (x0 - x2);
    vy2' = vy2 * 0.9999 + 0.0001 * (y0 - y2);
    vz2' = vz2 * 0.9999 + 0.0001 * (z0 - z2);
    energy_acc' = bitAnd(energy_acc + bitAnd(i * 7 + 1, 255), 2147483646);
    i' = min(i + 1, 200000);
    if i' < n { 0 } else {
      sum_p = (x0' + y0' + z0' + x1' + y1' + z1' + x2' + y2' + z2') * 1000.0;
      tot = int(sum_p) else #notFinite -> 0;
      bitAnd(abs(tot) + energy_acc', 2147483646)
    }
  }
}
main() -> int = bench_phys_20var(64);
"#;

fn compile_unit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(level), DotAssign)?;
    assert!(
        !unit.has_errors() && unit.diagnostics.warning_count() == 0,
        "[{tag}] diagnostics:\n{}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn compile_jit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_unit(tag, src, level)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let opt_level = if matches!(level, MiddleEndLevel::Off) {
        OptLevel::Fast
    } else {
        OptLevel::Speed
    };
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level,
            enable_proof_opts: !matches!(level, MiddleEndLevel::Off),
        },
    )?;
    Ok((unit, jit))
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[theta_high_arity_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn run_jit_pmu_scaling(
    tag: &str,
    src: &str,
    fn_name: &str,
    level: MiddleEndLevel,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (unit, jit) = compile_jit(tag, src, level)?;
    let sym = unit.interner.get(fn_name).ok_or("missing target symbol")?;
    Ok(check_scaling(tag, 1_000, 5, RtFixture::new, |fx| {
        let mut ctx = fx.ctx.borrow_mut();
        let arg = OwnedWord::int(fx.n);
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) else {
            assert_eq!(0usize, 1usize, "{tag}: JIT call failed");
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0, "{tag}: RC leak");
        black_box(v.cast_unsigned())
    })?)
}

fn build_tuple_theta(arity: usize) -> Result<ZirModule, Box<dyn Error>> {
    let sp = Span::synthetic();
    let f_int = EdgeFact::typed(ZirType::Int);
    let f_bool = EdgeFact::typed(ZirType::Bool);
    let f_tup = EdgeFact::typed(ZirType::Tuple(vec![ZirType::Int; arity]));
    let ps = |fact: EdgeFact| ParamSpec { name: None, fact };

    let mut interner = Interner::new();
    let fn_sym = interner.intern("f");
    let mut b = ModuleBuilder::new();
    let (_, entry, _) = b.begin_function(fn_sym, &[], false, sp)?;
    let z = b
        .emit_const(entry, ConstVal::Int(Int::from(0)), f_int.clone(), sp)?
        .1;
    let inits = vec![z; arity];
    let init_tup = b
        .emit_prim(entry, PrimOp::TupleMake, &inits, f_tup.clone(), sp)?
        .1;

    let (body, bp) = b.create_region(RegionKind::ThetaBody, &[ps(f_tup.clone())])?;
    let p_st = bp[0];
    let mut nexts: Vec<ValueId> = Vec::with_capacity(arity);
    for i in 0..arity {
        let idx = u32::try_from(i).unwrap_or(u32::MAX);
        let field = b
            .emit_prim(body, PrimOp::TupleGet(idx), &[p_st], f_int.clone(), sp)?
            .1;
        nexts.push(field);
    }
    let next_tup = b
        .emit_prim(body, PrimOp::TupleMake, &nexts, f_tup.clone(), sp)?
        .1;
    let cond = b.emit_const(body, ConstVal::Bool(false), f_bool, sp)?.1;
    b.set_region_results(body, &[cond, next_tup])?;

    let (_, outs) = b.emit_theta(entry, body, &[init_tup], &[f_tup], sp)?;
    let ret = b
        .emit_prim(entry, PrimOp::TupleGet(0), &[outs[0]], f_int, sp)?
        .1;
    b.emit_return(entry, &[ret], sp)?;
    b.set_region_results(entry, &[ret])?;
    Ok(b.finish())
}

#[test]
fn clif_high_arity_10_14_20_var_theta_zero_boxed_scalar_calls() -> TestRes {
    for (tag, src) in [
        ("dec_10var", SRC_DECODER_10VAR),
        ("dec_14var", SRC_DECODER_14VAR),
        ("phys_20var", SRC_PHYSICS_20VAR),
    ] {
        let unit = compile_unit(tag, src, MiddleEndLevel::Release)?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let clif = dump_module_clif(
            &res.residual_module,
            &res.residual_rc_plan,
            unit.atoms,
            OptLevel::Speed,
            true,
        )?;
        assert!(
            !clif.contains("zed_jit_int_"),
            "{tag}: unexpected boxed zed_jit_int_* call in CLIF"
        );
        assert!(
            !clif.contains("zed_jit_f64_"),
            "{tag}: unexpected boxed zed_jit_f64_* call in CLIF"
        );
    }
    Ok(())
}

#[test]
fn theta_unpack_state_supports_20_fields_and_rejects_33() -> TestRes {
    assert_eq!(MAX_UNPACK_ARITY, 32);
    let mut m20 = build_tuple_theta(20)?;
    let r20 = unpack_theta_aggregate_state(&mut m20)?;
    assert_eq!(r20.slots_unpacked, 1);
    assert_eq!(r20.fields_unpacked, 20);

    let mut m33 = build_tuple_theta(33)?;
    let r33 = unpack_theta_aggregate_state(&mut m33)?;
    assert_eq!(r33.slots_unpacked, 0);
    Ok(())
}

#[test]
fn four_way_parity_under_1mb_elf_high_arity_theta() -> TestRes {
    for (tag, src) in [
        ("dec_10var", SRC_DECODER_10VAR),
        ("dec_14var", SRC_DECODER_14VAR),
        ("phys_20var", SRC_PHYSICS_20VAR),
    ] {
        let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
        assert_eq!(rep.max_check_executions, 1);
        assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
        assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
        assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
        assert!(
            rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
            "[{tag}] stripped AOT ELF {} B >= 1 MB",
            rep.aot_size_bytes
        );
        eprintln!(
            "[theta_high_arity_pmu] 4-way {tag}: {} ({} B stripped AOT ELF)",
            rep.aot_canonical, rep.aot_size_bytes
        );
    }
    Ok(())
}

#[test]
fn pmu_high_arity_theta_1x_to_8x_scaling_and_speedup() -> TestRes {
    for (tag, src, fn_name) in [
        ("theta_10var_dec", SRC_DECODER_10VAR, "bench_dec_10var"),
        ("theta_14var_dec", SRC_DECODER_14VAR, "bench_dec_14var"),
        ("theta_20var_phys", SRC_PHYSICS_20VAR, "bench_phys_20var"),
    ] {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, MiddleEndLevel::Release)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }

    let r_rel = run_jit_pmu_scaling(
        "theta_14var_dec_rel",
        SRC_DECODER_14VAR,
        "bench_dec_14var",
        MiddleEndLevel::Release,
    )?;
    let r_off = run_jit_pmu_scaling(
        "theta_14var_dec_off",
        SRC_DECODER_14VAR,
        "bench_dec_14var",
        MiddleEndLevel::Off,
    )?;
    let speedup = r_off.work_large as f64 / r_rel.work_large.max(1) as f64;
    eprintln!(
        "[theta_high_arity_pmu] 14-var Release vs Off @8k: {} vs {} ({speedup:.2}x)",
        r_rel.work_large, r_off.work_large
    );
    assert!(
        r_rel.work_large * 3 <= r_off.work_large,
        "expected >= 3x retired-instruction speedup on 14-var decoder loop, got {speedup:.2}x"
    );
    Ok(())
}

#[test]
fn pmu_high_arity_theta_fail_closed_negative_controls() -> TestRes {
    let neg_super = check_scaling(
        "neg_super_quadratic",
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
    assert!(matches!(
        neg_super,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    let neg_sub = check_scaling(
        "neg_sub_lcg_const",
        1_024,
        3,
        |n| n,
        |&_n| {
            let mut s = 0x9E37_79B9_7F4A_7C15u64;
            for _ in 0..64 {
                s = s.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));

    let neg_alloc = check_scaling(
        "neg_alloc_unexpected",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        neg_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
