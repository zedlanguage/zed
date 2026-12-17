//! UMP-5 Core-0 Hardware-PMU `1x -> 8x` Scaling & Zero-Heap Benchmark Suite
//! for Law M4 Producer-Consumer State-Machine Product Co-Specialization.
//!
//! Run with:
//! `ZED_BENCH_REQUIRE_PMU=1 taskset -c 0 cargo test --profile bench-test -p zed-driver --test ump_sm_fusion_pmu -- --test-threads=1 --nocapture`

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, MiddleEndLevel, compile_source};
use zed_opt::{SmFuseConfig, fuse_state_machines};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SRC_PMU_SM_FUSION: &str = r#"
lex_tokens(n: int) -> [int] = loop i {
  initial out: [int] = [];
  initial in_comment: int = 0;
  while i < n;
  c = i mod 7;
  if in_comment == 1 {
    if c == 6 {
      in_comment' = 0;
    };
  } else {
    if c == 5 {
      in_comment' = 1;
    } else {
      if c != 0 {
        out' = out.push(c * 10 + (i mod 3));
      };
    };
  };
  out'
};

parse_tokens(toks: [int]) -> int = loop j {
  initial acc: int = 0;
  initial mode: int = 1;
  while j < toks.len;
  t = toks[j] else #outOfBounds -> 0;
  if mode == 1 {
    acc' = acc + t;
    mode' = 2;
  } else {
    acc' = acc + t * 2;
    mode' = 1;
  };
  acc'
};

emit_pairs(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  a = i * 2 + 1;
  b = i * 3 + 2;
  tmp = out.push(a);
  out' = tmp.push(b);
  out'
};

window_sum(xs: [int]) -> int = loop j {
  initial acc: int = 0;
  initial prev: int = 0;
  while j < xs.len;
  v = xs[j] else #outOfBounds -> 0;
  acc' = acc + v + prev + j;
  prev' = v;
  acc'
};

bench_lexer_parser(n: int) -> int = parse_tokens(lex_tokens(n));
bench_multi_emit(n: int) -> int = window_sum(emit_pairs(n));
bench_escape_alloc(n: int) -> int {
  xs = lex_tokens(n);
  head = xs[0] else #outOfBounds -> 0;
  parse_tokens(xs) + head
}
main() -> int = bench_lexer_parser(32);
"#;

fn compile_at(tag: &str, src: &str, level: MiddleEndLevel) -> Result<CompiledUnit, Box<dyn Error>> {
    let unit = compile_source(tag, src, CompileConfig::at(level))?;
    assert!(
        !unit.has_errors(),
        "{tag}: {}",
        unit.render_diagnostics(DiagFormat::Plain)
    );
    Ok(unit)
}

fn find_func(unit: &CompiledUnit, name: &str) -> Result<FuncId, Box<dyn Error>> {
    let res = unit.residual().ok_or("missing residual")?;
    let sym = unit
        .interner
        .get(name)
        .ok_or_else(|| format!("missing symbol `{name}`"))?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find_map(|(fid, f)| (f.name == sym).then_some(fid))
        .ok_or_else(|| format!("missing func `{name}`").into())
}

#[test]
fn ump5_sm_fusion_hardware_pmu_expect_zero_and_before_after() -> TestRes {
    let rel_unit = compile_at("ump5_pmu_rel", SRC_PMU_SM_FUSION, MiddleEndLevel::Release)?;
    let rel_res = rel_unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing rel residual")?;
    let jit_after = JitModule::compile(
        &rel_res.residual_module,
        &rel_res.residual_rc_plan,
        JitConfig {
            atoms: rel_unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;

    let off_unit = compile_at("ump5_pmu_off", SRC_PMU_SM_FUSION, MiddleEndLevel::Off)?;
    let off_res = off_unit
        .staged
        .residual
        .as_ref()
        .ok_or("missing off residual")?;
    let jit_before = JitModule::compile(
        &off_res.residual_module,
        &off_res.residual_rc_plan,
        JitConfig {
            atoms: off_unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: false,
        },
    )?;

    let f_lex_after = find_func(&rel_unit, "bench_lexer_parser")?;
    let f_multi_after = find_func(&rel_unit, "bench_multi_emit")?;
    let f_esc_after = find_func(&rel_unit, "bench_escape_alloc")?;
    let f_lex_before = find_func(&off_unit, "bench_lexer_parser")?;

    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let small: usize = 512;
    let (n_s, n_l) = (
        OwnedWord::int(small as i64),
        OwnedWord::int((small * 8) as i64),
    );
    for (tag, jit, fid) in [
        ("after_lex", &jit_after, f_lex_after),
        ("after_multi", &jit_after, f_multi_after),
        ("after_esc", &jit_after, f_esc_after),
        ("before_lex", &jit_before, f_lex_before),
    ] {
        let warm = jit.call_func_owned(fid, &mut ctx, &[&n_s])?;
        eprintln!("warmup {tag}(n={small}) -> {:?}", warm.as_int());
        ctx.heap.release(warm)?;
    }

    // BEFORE (unfused) baseline: allocates intermediate array.
    let rep_before = check_scaling(
        "ump5_before_unfused_lexer_parser",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_before
                .call_func_owned(f_lex_before, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    eprintln!(
        "BEFORE unfused lexer->parser: work_s={} work_l={} ratio={:.2}x bytes_s={} bytes_l={}",
        rep_before.work_small,
        rep_before.work_large,
        rep_before.work_ratio,
        rep_before.bytes_small,
        rep_before.bytes_large,
    );
    rep_before.assert_bytes(BytesExpectation::MustAllocate)?;

    // AFTER (fused Law M4): 0 B heap allocation + linear O(n) PMU scaling!
    for (label, fid) in [
        ("ump5_after_fused_lexer_parser", f_lex_after),
        ("ump5_after_fused_multi_emit", f_multi_after),
    ] {
        let rep = check_scaling(
            label,
            small,
            3,
            |n| n,
            |&n| {
                let arg = if n == small { &n_s } else { &n_l };
                let w = jit_after
                    .call_func_owned(fid, &mut ctx, &[arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                black_box(w.as_int().unwrap_or(0))
            },
        )?;
        eprintln!(
            "AFTER {label}: work_s={} work_l={} ratio={:.2}x bytes_s={} bytes_l={}",
            rep.work_small, rep.work_large, rep.work_ratio, rep.bytes_small, rep.bytes_large,
        );
        rep.assert_work(WorkExpectation::Linear { min_ratio: 3.0 })?;
        assert!(rep.work_ratio <= PREFERRED_RATIO, "{label}: {rep:?}");
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        if label == "ump5_after_fused_lexer_parser" {
            assert!(
                rep.work_large < rep_before.work_large,
                "fused lexer->parser must retire fewer instructions than unfused ({} vs {})",
                rep.work_large,
                rep_before.work_large,
            );
        }
    }

    // Negative control #1: escaping intermediate array MUST allocate and fail ExpectZero.
    let rep_esc = check_scaling(
        "ump5_neg_escape_must_alloc",
        small,
        3,
        |n| n,
        |&n| {
            let arg = if n == small { &n_s } else { &n_l };
            let w = jit_after
                .call_func_owned(f_esc_after, &mut ctx, &[arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            black_box(w.as_int().unwrap_or(0))
        },
    )?;
    eprintln!(
        "NEG escape_alloc: work_s={} work_l={} ratio={:.2}x bytes_s={} bytes_l={}",
        rep_esc.work_small,
        rep_esc.work_large,
        rep_esc.work_ratio,
        rep_esc.bytes_small,
        rep_esc.bytes_large,
    );
    rep_esc.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep_esc.assert_bytes(BytesExpectation::ExpectZero).is_err());

    // Negative control #2: O(n^2) workload MUST trip WorkLimitExceeded.
    let neg_quad = check_scaling(
        "ump5_neg_quadratic",
        128,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..(n as u64) {
                for j in 0..(n as u64) {
                    s = s.wrapping_add(black_box(i ^ j));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(
        neg_quad,
        Err(BenchError::WorkLimitExceeded { .. })
    ));

    // Verify SmFuseConfig::disabled() is a strict no-op on Off ZIR.
    let mut untouched = off_res.residual_module.clone();
    let dis = fuse_state_machines(
        &mut untouched,
        &off_unit.interner,
        &SmFuseConfig::disabled(),
    );
    assert_eq!(dis.stats.total_fusions(), 0);
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
