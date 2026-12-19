//! DOCS/TODO §10.5 — Associative-Accumulator TRE + 1-Level Base-Case Specialization:
//! verifies ZIR `Theta` lowering for `+`, `*`, `&`, `|`, `^` (and rejection of
//! non-associative `f64`), `0 B` stack growth under a 64-frame stack cap at
//! `n = 50_000`, 4-way `< 1 MB` stripped ELF parity (`live_objects() == 0`),
//! Core-0 `ZED_BENCH_REQUIRE_PMU=1` `1x -> 8x` linear scaling (`ExpectZero` heap),
//! and all 3 fail-closed negative controls (`neg_super`, `neg_sub`, `neg_alloc`).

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
    CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig,
    compile_source_with_mode, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::{ApplyTarget, FuncId, NodeKind, ZirModule};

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

const SRC_SUM_REC: &str = r#"
sum_rec(n: int) -> int {
  if n <= 0 { 0 } else { n + sum_rec(n - 1) }
}
main() -> int = sum_rec(100);
"#;

const SRC_PROD_NONID: &str = r#"
prod_rec(n: int) -> int {
  if n <= 1 { 3 } else { n * prod_rec(n - 1) }
}
main() -> int = prod_rec(10);
"#;

const SRC_XOR_COMM: &str = r#"
xor_rec(n: int) -> int {
  if n <= 0 { 0 } else { bitXor(xor_rec(n - 1), n * 3 + 1) }
}
main() -> int = xor_rec(100);
"#;

const SRC_BITOR_REC: &str = r#"
bitor_rec(n: int) -> int {
  if n <= 0 { 0 } else { bitOr(n, bitor_rec(n - 1)) }
}
main() -> int = bitor_rec(100);
"#;

const SRC_BITAND_REC: &str = r#"
bitand_rec(n: int) -> int {
  if n <= 0 { -1 } else { bitAnd(n * 2 + 1, bitand_rec(n - 1)) }
}
main() -> int = bitand_rec(32);
"#;

const SRC_F64_NONASSOC: &str = r#"
sum_f64(n: int) -> f64 {
  if n <= 0 { 0.0 } else { 1.0 + sum_f64(n - 1) }
}
main() -> f64 = sum_f64(32);
"#;

fn compile_unit(
    tag: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<zed_driver::CompiledUnit, Box<dyn Error>> {
    let cfg = CompileConfig {
        middle_end: level,
        ..CompileConfig::default()
    };
    Ok(compile_source_with_mode(tag, src, cfg, DotAssign)?)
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

fn find_func_by_name(unit: &zed_driver::CompiledUnit, name: &str) -> Option<FuncId> {
    let sym = unit.interner.get(name)?;
    let res = unit.residual()?;
    for (fid, fdef) in res.residual_module.funcs.iter_enumerated() {
        if fdef.name == sym {
            return Some(fid);
        }
    }
    None
}

fn func_has_theta_and_self_calls(module: &ZirModule, fid: FuncId) -> (bool, usize) {
    let Some(fdef) = module.funcs.get(fid) else {
        return (false, 0);
    };
    let mut has_theta = false;
    let mut self_calls = 0usize;
    let mut stack = vec![fdef.body];
    while let Some(rid) = stack.pop() {
        let Some(reg) = module.regions.get(rid) else {
            continue;
        };
        for &nid in &reg.nodes {
            let Some(node) = module.nodes.get(nid) else {
                continue;
            };
            match node.kind {
                NodeKind::Theta { body } => {
                    has_theta = true;
                    stack.push(body);
                }
                NodeKind::Gamma { branches } => {
                    stack.extend_from_slice(module.gamma_branches(branches).unwrap_or(&[]));
                }
                NodeKind::Apply {
                    target: ApplyTarget::Direct(t),
                } if t == fid => {
                    self_calls += 1;
                }
                _ => {}
            }
        }
    }
    (has_theta, self_calls)
}

fn assert_pmu_report(r: &ScalingReport, bytes: BytesExpectation, work_cap: f64) -> TestRes {
    eprintln!(
        "[assoc_tre_pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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

fn call_jit_i64(
    jit: &JitModule,
    sym: zed_intern::SymId,
    arg_val: i64,
    stack_limit: u32,
) -> Result<i64, Box<dyn Error>> {
    let mut ctx = RtContext::new(stack_limit);
    let arg = OwnedWord::int(arg_val);
    let out = jit.call_by_name_owned(sym, &mut ctx, &[&arg])?;
    let val = out
        .as_ref(&ctx.heap)?
        .as_word()
        .as_int()
        .ok_or("expected int result")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak detected");
    Ok(val)
}

#[test]
fn assoc_tre_lowers_all_exact_monoids_and_rejects_f64() -> TestRes {
    for (tag, src, fname) in [
        ("sum_rec", SRC_SUM_REC, "sum_rec"),
        ("prod_rec", SRC_PROD_NONID, "prod_rec"),
        ("xor_rec", SRC_XOR_COMM, "xor_rec"),
        ("bitor_rec", SRC_BITOR_REC, "bitor_rec"),
        ("bitand_rec", SRC_BITAND_REC, "bitand_rec"),
    ] {
        let unit = compile_unit(tag, src, MiddleEndLevel::Release)?;
        let fid = find_func_by_name(&unit, fname).ok_or("missing function")?;
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let (has_theta, self_calls) = func_has_theta_and_self_calls(&res.residual_module, fid);
        assert!(has_theta, "{tag}: expected Theta loop after assoc_tre");
        assert_eq!(
            self_calls, 0,
            "{tag}: expected 0 self-calls after assoc_tre"
        );
    }

    let unit_f64 = compile_unit("sum_f64", SRC_F64_NONASSOC, MiddleEndLevel::Release)?;
    let fid_f64 = find_func_by_name(&unit_f64, "sum_f64").ok_or("missing sum_f64")?;
    let res_f64 = unit_f64.residual().ok_or("missing residual ZIR")?;
    let (has_theta, self_calls) = func_has_theta_and_self_calls(&res_f64.residual_module, fid_f64);
    assert!(!has_theta, "sum_f64 must NOT lower non-associative f64 add");
    assert_eq!(self_calls, 1, "sum_f64 must remain recursive");
    Ok(())
}

#[test]
fn deep_recursion_zero_stack_growth_and_base_short_circuit() -> TestRes {
    let (unit_sum, jit_sum) = compile_jit("sum_deep", SRC_SUM_REC, MiddleEndLevel::Release)?;
    let sym_sum = unit_sum.interner.get("sum_rec").ok_or("missing sum_rec")?;
    assert_eq!(call_jit_i64(&jit_sum, sym_sum, 0, 16)?, 0);
    assert_eq!(call_jit_i64(&jit_sum, sym_sum, 1, 16)?, 1);
    assert_eq!(
        call_jit_i64(&jit_sum, sym_sum, 50_000, 64)?,
        50_000_i64 * 50_001_i64 / 2
    );

    let (unit_prod, jit_prod) = compile_jit("prod_base", SRC_PROD_NONID, MiddleEndLevel::Release)?;
    let sym_prod = unit_prod
        .interner
        .get("prod_rec")
        .ok_or("missing prod_rec")?;
    assert_eq!(call_jit_i64(&jit_prod, sym_prod, 1, 16)?, 3);
    assert_eq!(call_jit_i64(&jit_prod, sym_prod, 5, 16)?, 360);

    let (unit_xor, jit_xor) = compile_jit("xor_deep", SRC_XOR_COMM, MiddleEndLevel::Release)?;
    let sym_xor = unit_xor.interner.get("xor_rec").ok_or("missing xor_rec")?;
    let mut expected_xor = 0i64;
    for i in 1..=50_000_i64 {
        expected_xor ^= i * 3 + 1;
    }
    assert_eq!(call_jit_i64(&jit_xor, sym_xor, 50_000, 64)?, expected_xor);

    let (unit_and, jit_and) = compile_jit("and_base", SRC_BITAND_REC, MiddleEndLevel::Release)?;
    let sym_and = unit_and
        .interner
        .get("bitand_rec")
        .ok_or("missing bitand_rec")?;
    assert_eq!(call_jit_i64(&jit_and, sym_and, 0, 16)?, -1);
    assert_eq!(call_jit_i64(&jit_and, sym_and, 10_000, 64)?, 1);
    Ok(())
}

#[test]
fn four_way_parity_under_1mb_elf_assoc_tre() -> TestRes {
    for (tag, src) in [
        ("sum_rec", SRC_SUM_REC),
        ("prod_rec", SRC_PROD_NONID),
        ("xor_rec", SRC_XOR_COMM),
        ("bitor_rec", SRC_BITOR_REC),
        ("bitand_rec", SRC_BITAND_REC),
        ("sum_f64", SRC_F64_NONASSOC),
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
            "[assoc_tre_pmu] 4-way {tag}: {} ({} B stripped AOT ELF)",
            rep.aot_canonical, rep.aot_size_bytes
        );
    }
    Ok(())
}

#[test]
fn pmu_assoc_tre_1x_to_8x_scaling() -> TestRes {
    for (tag, src, fn_name) in [
        ("assoc_tre_sum", SRC_SUM_REC, "sum_rec"),
        ("assoc_tre_xor", SRC_XOR_COMM, "xor_rec"),
    ] {
        let rep = run_jit_pmu_scaling(tag, src, fn_name, MiddleEndLevel::Release)?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 5.0 })?;
        assert_pmu_report(&rep, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;
    }
    Ok(())
}

#[test]
fn pmu_assoc_tre_fail_closed_negative_controls() -> TestRes {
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
