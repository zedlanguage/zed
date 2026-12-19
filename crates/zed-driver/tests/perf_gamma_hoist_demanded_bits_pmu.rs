//! `gamma_hoist_sink` + `demanded_bits` (§6.1): direct pass & coverage tests,
//! 4-way differential parity (`< 1 MB` stripped AOT ELF), `@cryptosafe`/`@fuel`/`else`
//! barriers, Core-0 Hardware-PMU `1x -> 8x` scaling (`ExpectZero` & `MustAllocate`),
//! before/after speedup, and all 3 fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_opt::{
    hoist_and_sink_gamma, hoist_and_sink_gamma_validated, narrow_demanded_bits,
    narrow_demanded_bits_validated,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ConstId, ConstVal, NodeId, NodeKind, PrimOp};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct RtFixture(i64, RefCell<RtContext>);

impl RtFixture {
    fn new(n: usize) -> Self {
        Self(
            i64::try_from(n).unwrap_or(i64::MAX),
            RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)),
        )
    }
}

const SRC_GAMMA_HS: &str = r#"
bench_gamma_hs(n: int) -> int {
  loop i { initial .acc: int = 0; while i < n;
    x = i + 3;
    c1 = x * 17 + 3;
    c2 = c1 * 19 + 5;
    c3 = c2 * 23 + 7;
    c4 = c3 * 29 + 11;
    step = if bitAnd(i, 63) == 0 { (x * 7 + 13) + c4 } else { (13 + 7 * x) + 1 };
    acc' = acc + step;
  }.acc
}
main() -> int = bench_gamma_hs(200);
"#;

const SRC_DEMANDED: &str = r#"
bench_demanded(n: int[0..=1000000]) -> int {
  loop i { initial .acc: int = 0; while i < n;
    x = bitAnd(i, 65535);
    a = bitAnd(bitAnd(bitXor(bitOr(x, 65280), 61440), 65535), 255);
    b = bitAnd(bitAnd(x, 255), 15) + shl(shl(bitAnd(x, 7), 1), 2);
    c = bitAnd(bitXor(bitOr(x, 0), 0), -1);
    acc' = acc + a + b + bitAnd(c, 31);
  }.acc
}
main() -> int = bench_demanded(200);
"#;

const SRC_ALLOC: &str = r#"
bench_alloc_gamma(n: int) -> int {
  xs = for i in 0..<n { i * 3 + 1 };
  loop i { initial .acc: int = 0; while i < n;
    v = xs[i] else #outOfBounds -> 0;
    step = if bitAnd(i, 1) == 0 { (v * 5 + 2) + 1 } else { (2 + 5 * v) + 3 };
    acc' = acc + step;
  }.acc
}
main() -> int = bench_alloc_gamma(64);
"#;

const SRC_CRYPTO: &str = r#"
@cryptosafe
crypto_branch_bits(x: int[0..=1024], flag: bool) -> int {
  a = bitAnd(bitXor(bitOr(x, 65280), 61440), 255);
  c1 = x * 17 + 3;
  if flag { (x * 7 + 13) + c1 + a } else { (13 + 7 * x) + a }
}
main() -> int = crypto_branch_bits(42, true) + crypto_branch_bits(42, false);
"#;

const SRC_FUEL: &str = r#"
@fuel(8)
fuel_gamma_loop(n: int) -> int | #fuelExhausted {
  loop i { initial .acc: int = 0; while i < n;
    c = i * 17 + 3;
    s = if bitAnd(i, 3) == 0 { (i * 5 + 1) + c } else { (1 + 5 * i) };
    acc' = acc + s;
  }.acc
}
main() -> int = fuel_gamma_loop(100) else #fuelExhausted -> 999;
"#;

const SRC_TRAP: &str = r#"
trap_order_gamma(n: int) -> int {
  loop i { initial .acc: int = 0; while i < n;
    q = if i == 4 { (100 div (i - 4)) else #divByZero -> 777 } else { 100 div (i + 1) };
    acc' = acc + q;
  }.acc
}
main() -> int = trap_order_gamma(10);
"#;

const SRC_GAMMA_COV: &str = r#"
gamma_cov(flag: bool, x: int[1..=100], y: int[2..=16], yn: int[-4..=-1], z: int[0..=64], f: f64) -> int {
  s1 = x * 7;
  s2 = s1 + y;
  sh = x - y;
  tr = shl(x, z);
  q = if flag {
    t = (x + 3) + (x div y) + (x div yn) + (x mod y) + shl(x, y) + shr(x, y) + s2 + s1 + sh + tr;
    u = if f + 1.5 > 0.0 && f / 2.0 > 0.0 { 1 } else { 2 };
    w = (100 div (x - 40)) else _ -> 5;
    t + u + w + "ab".len()
  } else {
    t = (3 + x) + (x div y) + (x div yn) + (x mod y) + shl(x, y) + shr(x, y) + sh;
    u = if f + 1.5 > 0.0 && f / 2.0 > 0.0 { 3 } else { 4 };
    t + u + "ab".len()
  };
  q2 = if flag { q + 1 } else { q + 2 };
  q2
}
@cryptosafe
gamma_crypto(flag: bool, x: int[1..=100]) -> int =
  if flag { x * 3 + 1 } else { 1 + 3 * x };
main() -> int = gamma_cov(true, 40, 4, -2, 1, 2.0) + gamma_crypto(false, 10);
"#;

const SRC_DEMANDED_COV: &str = r#"
demanded_cov(x: int[0..=1000], big: int) -> int {
  e1 = shr(shl(bitXor(bitOr(bitAnd(x, -1), 0), 0), 0), 0);
  m2 = bitAnd(bitAnd(e1, 65535), 255) + bitAnd(bitAnd(x, 240), 60);
  o3 = bitAnd(bitXor(bitOr(x, 65280), 61440), 255);
  mo = bitOr(bitOr(x, 4), 8);
  mx = bitXor(bitXor(x, 4), 8) + bitAnd(bitXor(bitAnd(x, 65280), x), 255) + bitAnd(x + 1, 255);
  sl = shl(shl(x, 1), 2);
  sr = shr(shr(sl, 1), 1);
  id = bitXor(x, x) + bitAnd(x, x) + bitOr(x, x) + bitAnd(x, 0) + bitOr(x, -1);
  s = ((m2 + o3 - sr) * 2) + mo + mx + id;
  s + bitAnd(big, 255)
}
@cryptosafe
demanded_crypto(x: int[0..=1000]) -> int = bitOr(bitAnd(bitOr(x, 65280), 255), 0);
main() -> int = demanded_cov(42, 7) + demanded_crypto(42);
"#;

fn compile_unit(
    tag: &str,
    src: &str,
    lvl: MiddleEndLevel,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::at(lvl), DotAssign)?;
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
    lvl: MiddleEndLevel,
) -> Result<(zed_driver::CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_unit(tag, src, lvl)?;
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let cfg = JitConfig {
        atoms: unit.atoms,
        opt_level: OptLevel::Speed,
        ..JitConfig::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    Ok((unit, jit))
}

fn assert_4way(tag: &str, src: &str, expected: Option<i64>) -> TestRes {
    let rep = verify_differential_with_mode(tag, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    if let Some(exp) = expected {
        assert_eq!(rep.kernel_canonical, format!("int:{exp}"), "[{tag}]");
    }
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "[{tag}] ELF >= 1 MB"
    );
    eprintln!(
        "[gamma_hs_db_pmu] 4-way {tag}: {} ({} B ELF)",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn run_pmu(
    tag: &str,
    src: &str,
    f: &str,
    l: MiddleEndLevel,
) -> Result<ScalingReport, Box<dyn Error>> {
    let (unit, jit) = compile_jit(tag, src, l)?;
    let sym = unit.interner.get(f).ok_or("missing sym")?;
    Ok(check_scaling(tag, 1_000, 5, RtFixture::new, |fx| {
        let mut ctx = fx.1.borrow_mut();
        let arg = OwnedWord::int(fx.0);
        let Ok(out) = jit.call_by_name_owned(sym, &mut ctx, &[&arg]) else {
            assert_eq!(0usize, 1usize, "{tag}: JIT call failed");
            return 0;
        };
        let v = out
            .as_ref(&ctx.heap)
            .ok()
            .and_then(|r| r.as_word().as_int())
            .unwrap_or(-1);
        assert!(ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0);
        black_box(v.cast_unsigned())
    })?)
}

#[test]
fn unit_gamma_hoist_sink_and_demanded_bits_direct_passes() -> TestRes {
    let u_gh = compile_unit("gamma_cov", SRC_GAMMA_COV, MiddleEndLevel::Off)?;
    let mut m_gh = u_gh
        .residual()
        .ok_or("missing gh residual")?
        .residual_module
        .clone();
    let r_gh = hoist_and_sink_gamma(&mut m_gh)?;
    assert!(
        r_gh.changed()
            && r_gh.nodes_hoisted >= 2
            && r_gh.nodes_sunk >= 1
            && r_gh.cryptosafe_skipped >= 1,
        "unexpected gamma_hoist_sink report: {r_gh:?}"
    );
    assert!(!hoist_and_sink_gamma(&mut m_gh)?.changed());
    assert!(!hoist_and_sink_gamma_validated(&mut m_gh).changed());

    let u_db = compile_unit("demanded_cov", SRC_DEMANDED_COV, MiddleEndLevel::Off)?;
    let mut m_db = u_db
        .residual()
        .ok_or("missing db residual")?
        .residual_module
        .clone();
    let r_db = narrow_demanded_bits(&mut m_db)?;
    assert!(
        r_db.changed() && r_db.identities_folded >= 5 && r_db.cryptosafe_skipped >= 1,
        "unexpected demanded_bits report: {r_db:?}"
    );
    assert!(!narrow_demanded_bits(&mut m_db)?.changed());
    assert!(!narrow_demanded_bits_validated(&mut m_db).changed());

    let bn_src = "f(x: int[0..=1000]) -> int = -(-x) + bitAnd(-x, 255);
main() -> int = f(42);
";
    let u_bn = compile_unit("bitnot_cov", bn_src, MiddleEndLevel::Off)?;
    let mut m_bn = u_bn
        .residual()
        .ok_or("missing bn residual")?
        .residual_module
        .clone();
    for i in 0..m_bn.nodes.len() {
        if let Some(n) = m_bn
            .nodes
            .get_mut(NodeId(u32::try_from(i).unwrap_or(u32::MAX)))
            && n.kind == NodeKind::Prim(PrimOp::Neg)
        {
            n.kind = NodeKind::Prim(PrimOp::BitNot);
        }
    }
    let r_bn = narrow_demanded_bits(&mut m_bn)?;
    assert!(r_bn.changed() && r_bn.identities_folded >= 1);

    let mut m_f32 = u_gh
        .residual()
        .ok_or("missing gh residual")?
        .residual_module
        .clone();
    for i in 0..m_f32.consts.len() {
        if let Some(c) = m_f32
            .consts
            .get_mut(ConstId(u32::try_from(i).unwrap_or(u32::MAX)))
            && matches!(c, ConstVal::F64(_))
        {
            *c = ConstVal::F32(zed_num::CanonF32::new(1.5));
        }
    }
    let _ = hoist_and_sink_gamma_validated(&mut m_f32);

    let mut bad_gh = u_gh
        .residual()
        .ok_or("missing gh residual")?
        .residual_module
        .clone();
    bad_gh.node_spans.pop();
    assert!(hoist_and_sink_gamma(&mut bad_gh).is_err());
    assert!(!hoist_and_sink_gamma_validated(&mut bad_gh).changed());

    let mut bad_db = u_db
        .residual()
        .ok_or("missing db residual")?
        .residual_module
        .clone();
    bad_db.node_spans.pop();
    assert!(narrow_demanded_bits(&mut bad_db).is_err());
    assert!(!narrow_demanded_bits_validated(&mut bad_db).changed());
    Ok(())
}

#[test]
fn gamma_hoist_demanded_bits_4way_parity_and_barriers() -> TestRes {
    for (tag, src, exp) in [
        ("gamma_hoist_sink", SRC_GAMMA_HS, None),
        ("demanded_bits", SRC_DEMANDED, None),
        ("alloc_linear", SRC_ALLOC, None),
        ("cryptosafe_barrier", SRC_CRYPTO, None),
        ("fuel_barrier", SRC_FUEL, Some(999)),
        ("trap_order_else", SRC_TRAP, None),
        ("gamma_cov", SRC_GAMMA_COV, None),
        ("demanded_cov", SRC_DEMANDED_COV, None),
    ] {
        assert_4way(tag, src, exp)?;
    }
    Ok(())
}

#[test]
fn pmu_gamma_hoist_demanded_bits_1x_to_8x_and_speedup() -> TestRes {
    let mut rel = Vec::new();
    for (tag, src, f, bytes) in [
        (
            "gamma_hs_0B_1k_to_8k",
            SRC_GAMMA_HS,
            "bench_gamma_hs",
            BytesExpectation::ExpectZero,
        ),
        (
            "demanded_bits_0B_1k_to_8k",
            SRC_DEMANDED,
            "bench_demanded",
            BytesExpectation::ExpectZero,
        ),
        (
            "gamma_alloc_1k_to_8k",
            SRC_ALLOC,
            "bench_alloc_gamma",
            BytesExpectation::MustAllocate,
        ),
    ] {
        let r = run_pmu(tag, src, f, MiddleEndLevel::Release)?;
        r.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        eprintln!(
            "[gamma_hs_db_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{} B)",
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
            r.work_ratio <= CAP,
            "{} {:.2}x > {:.2}x",
            r.name,
            r.work_ratio,
            CAP
        );
        r.assert_bytes(bytes)?;
        rel.push(r.work_large);
    }
    let off_hs = run_pmu(
        "gamma_hs_opt_off",
        SRC_GAMMA_HS,
        "bench_gamma_hs",
        MiddleEndLevel::Off,
    )?
    .work_large;
    let off_db = run_pmu(
        "demanded_bits_opt_off",
        SRC_DEMANDED,
        "bench_demanded",
        MiddleEndLevel::Off,
    )?
    .work_large;
    let (sp_hs, sp_db) = (
        off_hs as f64 / rel[0].max(1) as f64,
        off_db as f64 / rel[1].max(1) as f64,
    );
    eprintln!(
        "[gamma_hs_db_pmu] @8k: hs={}/{off_hs} ({sp_hs:.2}x), db={}/{off_db} ({sp_db:.2}x)",
        rel[0], rel[1]
    );
    assert!(rel[0] < off_hs && rel[1] < off_db);
    Ok(())
}

#[test]
fn pmu_gamma_hoist_demanded_bits_fail_closed_negative_controls() -> TestRes {
    let quad = check_scaling(
        "neg_ctrl_quadratic",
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
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 20.0));
    let neg_sub = check_scaling(
        "neg_ctrl_sublinear",
        1_000,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..(n.ilog2() as usize + 1) {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Linear { min_ratio: 5.0 }),
        Err(BenchError::WorkBelowMinimum { .. })
    ));
    let alloc = check_scaling(
        "neg_ctrl_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    assert!(matches!(
        neg_sub.assert_bytes(BytesExpectation::MustAllocate),
        Err(BenchError::UnexpectedZeroBytes { .. })
    ));
    Ok(())
}
