//! Wave 3 Adversarial 4-Way SMT Differential Fuzzer attacking `#72`–`#84`
//! simultaneously (160+ seeded programs), Tarjan depth `15/16/17` matrix,
//! IEEE-754 HW math edge matrix, Core-0 Hardware-PMU `1x -> 8x` scaling, and
//! fail-closed negative controls.

#![forbid(unsafe_code)]

mod audit_wave3_ump_sroa_bce_smt_fuzz;

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::error::Error;
use std::hint::black_box;

use audit_wave3_ump_sroa_bce_smt_fuzz::gen_parfork_tarjan::build_acyclic_chain;
use audit_wave3_ump_sroa_bce_smt_fuzz::oracle::{
    TestRes, check_elf_hygiene_invariants, check_four_way_canonical, check_heap_invariants,
    verify_fuzz_case_4way,
};
use audit_wave3_ump_sroa_bce_smt_fuzz::{FuzzCase, generate_full_corpus};
use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, compile_source_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

const BASE_SEED: u64 = 0x5741_5645_335F_534D;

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

const PMU_WAVE3_ZERO_ALLOC_SRC: &str = r#"
type State = { x: int, y: int, z: f64, flag: bool };

local leaf_step(x: int, y: int) -> int {
  a = x * 3 + y;
  b = y * 5 + x;
  if a > b { a - b + 7 } else { b - a + 11 }
}

local step_state(s: State, i: int) -> State {
  d = leaf_step(s.x mod 97, i mod 89);
  zf = s.z + sqrt(f64(i * i + 1)) - f64(floor(f64(i) * 0.5));
  {
    .x = s.x + d;
    .y = s.y + (if s.flag { 3 } else { -2 });
    .z = zf;
    .flag = !s.flag;
  }
}

bench_wave3_zero_alloc(n: int) -> int {
  st = loop i {
    initial .s: State = { .x = 1; .y = 2; .z = 0.5; .flag = true; };
    while i < n;
    s' = step_state(s, i);
  }.s;
  st.x + st.y + trunc(st.z)
}

main() -> int = bench_wave3_zero_alloc(32);
"#;

const PMU_WAVE3_ALLOC_SOA_SRC: &str = r#"
local mk_arr(n: int) -> [f64] = loop i {
  initial .a: [f64] = [];
  while i < n;
  a' = a.push(f64(i) * 0.25 + 1.0);
}.a;

bench_wave3_alloc_soa(n: int) -> int {
  xs = mk_arr(n);
  res = loop i {
    initial .a = xs;
    initial .acc = 0.0;
    while i < a.len;
    v = a[i] else #outOfBounds -> 0.0;
    nxt = a[i + 1] else #outOfBounds -> 0.5;
    m = sqrt(v * v + 1.0) + f64(floor(nxt));
    a' = a.set(i, m) else #outOfBounds -> a;
    acc' = acc + m;
  };
  trunc(res.acc)
}

main() -> int = bench_wave3_alloc_soa(32);
"#;

const PMU_NEG_QUADRATIC_SRC: &str = r#"
bench_quadratic(n: int) -> int = loop i {
  initial .tot = 0;
  while i < n;
  inner = loop j {
    initial .s = 0;
    while j < n;
    s' = s + ((i * 7 + j) mod 13);
  }.s;
  tot' = tot + inner;
}.tot;

main() -> int = bench_quadratic(16);
"#;

fn compile_jit_entry(
    tag: &str,
    src: &str,
    entry: &str,
) -> Result<(JitModule, zed_intern::SymId), Box<dyn Error>> {
    let unit = compile_source_with_mode(
        tag,
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if unit.has_errors() {
        return Err(unit.render_diagnostics(DiagFormat::Plain).into());
    }
    let res = unit.residual().ok_or("missing residual ZIR")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
            atoms: unit.atoms,
        },
    )?;
    let sym = unit
        .interner
        .get(entry)
        .ok_or_else(|| format!("missing entry `{entry}`"))?;
    Ok((jit, sym))
}

fn invoke_i64(jit: &JitModule, sym: zed_intern::SymId, fix: &RtFixture) -> i64 {
    let mut ctx = fix.ctx.borrow_mut();
    let arg = OwnedWord::int(fix.n);
    let res = jit.call_by_name_owned(sym, &mut ctx, &[&arg]);
    assert!(res.is_ok(), "JIT call failed: {:?}", res.err());
    let Ok(out) = res else {
        return i64::MIN;
    };
    let val = out.as_raw_word().as_int().unwrap_or(0);
    assert!(ctx.heap.release(out).is_ok(), "heap release failed");
    assert_eq!(ctx.heap.live_objects(), 0, "live_objects() != 0");
    val
}

fn assert_pmu_linear(
    rep: &ScalingReport,
    expect_bytes: BytesExpectation,
    max_work: f64,
) -> TestRes {
    eprintln!(
        "[wave3-fuzz-pmu] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large
    );
    if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
        assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    }
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {:.2}x",
        rep.name,
        rep.work_ratio,
        max_work
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
    rep.assert_bytes(expect_bytes)?;
    Ok(())
}

#[test]
fn wave3_adversarial_160_programs_4way_smt_differential_parity() -> TestRes {
    let corpus = generate_full_corpus(BASE_SEED);
    assert!(
        corpus.len() >= 150,
        "expected >= 150 adversarial fuzz programs, got {}",
        corpus.len()
    );
    let mut per_family: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut max_elf_bytes = 0u64;
    for (idx, case) in corpus.iter().enumerate() {
        // Explicit RPATH + check_standalone_elf audit on every 20th case
        // (1 per family) in addition to verify_unit_differential's built-in
        // check_standalone_elf on all 160 AOT ELFs.
        let explicit_rpath = idx % 20 == 0;
        let out = verify_fuzz_case_4way(case, explicit_rpath)?;
        assert_eq!(out.poison_trips, 0);
        max_elf_bytes = max_elf_bytes.max(out.aot_bytes);
        *per_family.entry(case.family).or_insert(0) += 1;
        if (idx + 1) % 20 == 0 {
            eprintln!(
                "[wave3-fuzz-4way] progress {}/{} (last={}, elf={} B)",
                idx + 1,
                corpus.len(),
                case.name,
                out.aot_bytes
            );
        }
    }
    eprintln!(
        "[wave3-fuzz-4way] PASSED {}/{} programs | families={} | max_elf={} B (< {} B) | live=0 | poison=0",
        corpus.len(),
        corpus.len(),
        per_family.len(),
        max_elf_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    for (fam, cnt) in &per_family {
        eprintln!("  - {fam}: {cnt} programs verified 4-way");
    }
    assert_eq!(per_family.len(), 8);
    Ok(())
}

#[test]
fn wave3_adversarial_tarjan_depth_15_16_17_boundary_matrix() -> TestRes {
    for depth in [14usize, 15, 16, 17, 18] {
        let chain = build_acyclic_chain(depth, 5);
        let source = format!(
            r#"type Rec = {{ a: int, b: f64 }};
{chain}
local self_rec(d: int) -> int = if d <= 0 {{ 1 }} else {{ self_rec(d - 1) + 1 }};
local mut_a(d: int) -> int = if d <= 0 {{ 0 }} else {{ mut_b(d - 1) + 1 }};
local mut_b(d: int) -> int = if d <= 0 {{ 0 }} else {{ mut_a(d - 1) + 2 }};
main() -> int {{
  st = loop i {{
    initial .r: Rec = {{ .a = 0; .b = 0.0; }};
    while i < 6;
    r' = r with {{ a = r.a + c{depth}(i), b = r.b + sqrt(f64(i + 1)) }};
  }}.r;
  st.a + self_rec({depth}) + mut_a({depth}) + trunc(st.b)
}}
"#
        );
        let case = FuzzCase {
            seed: BASE_SEED ^ (depth as u64),
            family: "tarjan_boundary_matrix",
            name: format!("tarjan_boundary_d{depth}"),
            source,
        };
        let out = verify_fuzz_case_4way(&case, depth == 16)?;
        eprintln!(
            "[wave3-tarjan-matrix] depth={depth}: canonical={} elf={} B",
            out.canonical, out.aot_bytes
        );
    }
    Ok(())
}

#[test]
fn wave3_adversarial_ieee754_hw_math_edge_matrix() -> TestRes {
    let source = r#"
local check_zero_sign(z: f64, want_neg: bool) -> int {
  if z != 0.0 { 0 }
  else if want_neg { if (1.0 / z) < 0.0 { 1 } else { 0 } }
  else { if (1.0 / z) > 0.0 { 1 } else { 0 } }
}

main() -> int {
  z_p = sqrt(0.0);
  z_n = sqrt(-0.0);
  nan1 = sqrt(-1.0);
  nan2 = sqrt(0.0 / 0.0);
  inf_p = sqrt(1.0 / 0.0);
  inf_n = sqrt(-1.0 / 0.0);
  sub = sqrt(1.0e-310);
  big = sqrt(1.0e300);
  fl_neg = floor(-2.5);
  ce_neg = ceil(-2.5);
  tr_neg = trunc(-2.5);
  fl_z = floor(-0.0);
  ce_z = ceil(-0.0);
  tr_z = trunc(-0.0);
  ok1 = check_zero_sign(z_p, false) + check_zero_sign(z_n, true);
  ok2 = if nan1 != nan1 && nan2 != nan2 && inf_n != inf_n { 1 } else { 0 };
  ok3 = if inf_p == (1.0 / 0.0) && sub > 9.9e-156 && big > 0.9e150 { 1 } else { 0 };
  ok4 = if fl_neg == -3 && ce_neg == -2 && tr_neg == -2 { 1 } else { 0 };
  ok5 = if fl_z == 0 && ce_z == 0 && tr_z == 0 { 3 } else { 0 };
  ok1 + ok2 + ok3 + ok4 + ok5
}
"#;
    let case = FuzzCase {
        seed: BASE_SEED ^ 0xF754,
        family: "ieee754_edge_matrix",
        name: "ieee754_hw_math_edges".to_owned(),
        source: source.to_owned(),
    };
    let out = verify_fuzz_case_4way(&case, true)?;
    assert_eq!(out.canonical, "int:8");
    eprintln!(
        "[wave3-ieee754-matrix] canonical={} elf={} B",
        out.canonical, out.aot_bytes
    );
    Ok(())
}

#[test]
fn wave3_adversarial_pmu_1x_to_8x_scaling() -> TestRes {
    // 1. ExpectZero: SROA + HW sqrt/floor/trunc + acyclic Tarjan helper loop.
    let (jit_zero, sym_zero) = compile_jit_entry(
        "pmu_wave3_zero_alloc",
        PMU_WAVE3_ZERO_ALLOC_SRC,
        "bench_wave3_zero_alloc",
    )?;
    let rep_zero = check_scaling(
        "wave3_sroa_math_tarjan_expect_zero",
        256,
        2048,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_zero, sym_zero, fix));
        },
    )?;
    assert_pmu_linear(&rep_zero, BytesExpectation::ExpectZero, LINEAR_WORK_CAP)?;

    // 2. MustAllocate: SoA array build + ElseHandle +1 offset + HW math flat-mut.
    let (jit_alloc, sym_alloc) = compile_jit_entry(
        "pmu_wave3_alloc_soa",
        PMU_WAVE3_ALLOC_SOA_SRC,
        "bench_wave3_alloc_soa",
    )?;
    let rep_alloc = check_scaling_allocating(
        "wave3_soa_bce_else_must_alloc",
        256,
        2048,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_alloc, sym_alloc, fix));
        },
    )?;
    assert_pmu_linear(&rep_alloc, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;

    // 3. Fuzzer generator itself scales linearly O(N) in corpus size (8 -> 64).
    let rep_gen = check_scaling_allocating(
        "wave3_fuzzer_gen_linear",
        8,
        64,
        |n| n,
        |&n| {
            let cases = audit_wave3_ump_sroa_bce_smt_fuzz::gen_bce_sroa::generate_soa_bce_sroa_math(
                BASE_SEED, n,
            );
            black_box(cases.len());
        },
    )?;
    assert_pmu_linear(&rep_gen, BytesExpectation::MustAllocate, LINEAR_WORK_CAP)?;
    Ok(())
}

#[test]
fn wave3_adversarial_fail_closed_negative_controls() -> TestRes {
    // 1. Fail-closed 4-way canonical divergence controls.
    assert!(check_four_way_canonical("neg_k_pre", "int:1", "int:2", "int:2", "int:2").is_err());
    assert!(check_four_way_canonical("neg_pre_post", "int:1", "int:1", "int:9", "int:9").is_err());
    assert!(check_four_way_canonical("neg_post_aot", "int:1", "int:1", "int:1", "int:0").is_err());

    // 2. Fail-closed ELF hygiene controls (>= 1 MB, debug bytes > 0, RPATH > 0).
    assert!(check_elf_hygiene_invariants("neg_size", MAX_STANDALONE_AOT_BYTES, 0, 0).is_err());
    assert!(check_elf_hygiene_invariants("neg_dbg", 40_000, 128, 0).is_err());
    assert!(check_elf_hygiene_invariants("neg_rpath", 40_000, 0, 1).is_err());

    // 3. Fail-closed heap leak & uniqueness poison controls.
    assert!(check_heap_invariants("neg_leak", 1, 0).is_err());
    assert!(check_heap_invariants("neg_poison", 0, 1).is_err());

    // 4. Fail-closed PMU quadratic complexity regression control.
    let (jit_quad, sym_quad) =
        compile_jit_entry("pmu_neg_quad", PMU_NEG_QUADRATIC_SRC, "bench_quadratic")?;
    let quad_res = check_scaling(
        "wave3_neg_quadratic_regression",
        64,
        512,
        RtFixture::new,
        |fix| {
            black_box(invoke_i64(&jit_quad, sym_quad, fix));
        },
    );
    match quad_res {
        Err(BenchError::WorkLimitExceeded { ratio, .. }) => {
            eprintln!(
                "[wave3-neg-pmu] quadratic work={ratio:.2}x (fail-closed > {HARD_LIMIT_RATIO:.1}x)"
            );
            assert!(ratio > HARD_LIMIT_RATIO);
        }
        other => {
            return Err(
                format!("expected WorkLimitExceeded for quadratic control, got {other:?}").into(),
            );
        }
    }

    // 5. Fail-closed BytesExpectation controls (ExpectZero vs MustAllocate).
    let rep_unexpected_alloc = check_scaling_allocating(
        "wave3_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )?;
    assert!(
        rep_unexpected_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    let rep_missing_alloc = check_scaling(
        "wave3_neg_missing_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let mut s = 0usize;
            for i in 0..n {
                s = s.wrapping_add(i);
            }
            black_box(s);
        },
    )?;
    assert!(
        rep_missing_alloc
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );
    Ok(())
}
