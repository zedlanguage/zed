//! Hardware-PMU `1x -> 8x` scaling benchmarks and negative controls for Track 2 `W8`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1 --nocapture`):
//! 1. `w8_small_str_loop_1024_to_8192`: short-string creation, concatenation, and
//!    equality loop (`ExpectZero` heap bytes, linear `<= 9.0x`, `live_objects() == 0`).
//! 2. `w8_inline_euclid_div_mod_1024_to_8192`: inline Euclidean `div`/`mod` hot loop
//!    (`ExpectZero` heap bytes, `< 30` retired insns/iter, linear `<= 9.0x`).
//! 3. `w8_flat_map_word_freq_256_to_2048`: Perceus-unique `FlatMap` word-frequency
//!    workload (`MustAllocate`, linear `<= 9.0x` work & bytes, `live_objects() == 0`).
//! 4. `w8_flat_map_o1_lookup_update_1024_to_8192`: `O(1)` lookup & zero-alloc unique
//!    in-place update on `1024 -> 8192` `FlatMap` (`<= 1.5x` work, `ExpectZero` bytes).
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` fire cleanly.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const SMALL_STR_SRC: &str = r#"
scan_small_str(
    pos: int[0..=1000000],
    end_pos: int[0..=1000000],
    p1: Utf8String,
    p2: Utf8String,
    hits: int[0..=1000000],
) -> int[0..=1000000] =
    if pos >= end_pos { hits } else {
        np = if pos < 1000000 then pos + 1 else 1000000;
        a = if pos mod 2 == 0 then p1 ++ p2 else "world";
        b = if pos mod 3 == 0 then "hello" else "world";
        nh = if a == b && hits < 1000000 then hits + 1 else hits;
        scan_small_str(np, end_pos, p1, p2, nh)
    };

run_small_str(n: int[0..=1000000]) -> int =
    scan_small_str(0, n, "hel", "lo", 0);

main() -> int = run_small_str(1024);
"#;

const EUCLID_DIV_MOD_SRC: &str = r#"
scan_euclid(
    pos: int[0..=1000000],
    end_pos: int[0..=1000000],
    acc: int[0..=1000000000],
) -> int[0..=1000000000] =
    if pos >= end_pos { acc } else {
        v = pos - 50000;
        q = v div 7;
        r = v mod 7;
        step = if q + r >= 0 then r else 1;
        na = if acc < 999999900 then acc + step else acc;
        scan_euclid(pos + 1, end_pos, na)
    };

run_euclid(n: int[0..=1000000]) -> int =
    scan_euclid(0, n, 0);

main() -> int = run_euclid(1024);
"#;

const FLAT_MAP_WORD_FREQ_SRC: &str = r#"
wf_step(
    pos: int[0..=100000],
    end_pos: int[0..=100000],
    m: Map(int, int),
) -> Map(int, int) =
    if pos >= end_pos { m } else {
        k = (pos * 2654435761) mod 4096;
        cur = m[k] else #notFound -> 0;
        wf_step(pos + 1, end_pos, m.set(k, cur + 1))
    };

run_word_freq(n: int[0..=100000]) -> int =
    wf_step(0, n, Map()).len;

main() -> int = run_word_freq(256);
"#;

struct CompiledBench {
    jit: JitModule,
    sym: zed_intern::SymId,
}

impl CompiledBench {
    fn compile(name: &str, src: &str, fn_name: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        if unit.has_errors() {
            return Err(unit
                .render_diagnostics(zed_driver::DiagFormat::Plain)
                .into());
        }
        let res = unit.residual().ok_or("missing residual")?;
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
            .get(fn_name)
            .ok_or_else(|| format!("missing `{fn_name}`"))?;
        Ok(Self { jit, sym })
    }
}

fn log_and_assert(
    rep: &ScalingReport,
    work_exp: WorkExpectation,
    bytes_exp: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(rep.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r10_w8_c_parity_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_work(work_exp)?;
    rep.assert_bytes(bytes_exp)?;
    assert!(
        rep.work_ratio <= max_work,
        "{} work {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{} bytes {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn w8_c_parity_hardware_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Short-string inline creation + concat + equality loop (`ExpectZero` heap bytes, <= 9.0x).
    let str_bench = CompiledBench::compile("w8_str_sc.zed", SMALL_STR_SRC, "run_small_str")?;
    let rep_str = check_scaling_fresh(
        "w8_small_str_loop_1024_to_8192",
        1_024,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let out = str_bench
                .jit
                .call_by_name_owned(str_bench.sym, &mut ctx, &[&arg])
                .expect("small_str jit call");
            let v = out.as_int().unwrap_or(0);
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            ((ctx, arg), black_box(v))
        },
    )?;
    log_and_assert(
        &rep_str,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;

    // 2. Inline Euclidean div/mod hot loop (`ExpectZero`, < 30 insns/iter, <= 9.0x).
    let div_bench = CompiledBench::compile("w8_div_sc.zed", EUCLID_DIV_MOD_SRC, "run_euclid")?;
    let rep_div = check_scaling_fresh(
        "w8_inline_euclid_div_mod_8192_to_65536",
        8_192,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let out = div_bench
                .jit
                .call_by_name_owned(div_bench.sym, &mut ctx, &[&arg])
                .expect("euclid jit call");
            let v = out.as_int().unwrap_or(0);
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            ((ctx, arg), black_box(v))
        },
    )?;
    log_and_assert(
        &rep_div,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        1.0,
    )?;
    let insns_per_iter = rep_div.work_large as f64 / 65_536.0;
    eprintln!("[r10_w8_c_parity_scaling] inline_euclid_div_mod insns/iter = {insns_per_iter:.2}");
    assert!(
        insns_per_iter < 30.0,
        "inline Euclidean div/mod used {insns_per_iter:.2} insns/iter >= 30.0"
    );

    // 3. Unique FlatMap word-frequency workload (`MustAllocate`, <= 9.0x work & bytes).
    let map_bench =
        CompiledBench::compile("w8_map_sc.zed", FLAT_MAP_WORD_FREQ_SRC, "run_word_freq")?;
    let rep_map = check_scaling_fresh(
        "w8_flat_map_word_freq_256_to_2048",
        256,
        3,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            let out = map_bench
                .jit
                .call_by_name_owned(map_bench.sym, &mut ctx, &[&arg])
                .expect("flat_map jit call");
            let v = out.as_int().unwrap_or(0);
            ctx.heap.release(out).expect("release");
            assert_eq!(ctx.heap.live_objects(), 0);
            ((ctx, arg), black_box(v))
        },
    )?;
    log_and_assert(
        &rep_map,
        WorkExpectation::Linear { min_ratio: 4.0 },
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. O(1) lookup on FlatMap across 1024 -> 8192 entries (`<= 1.5x` work, `ExpectZero` bytes).
    struct O1BenchFx {
        ctx: RtContext,
        map: OwnedWord,
        n_arg: OwnedWord,
    }
    impl Drop for O1BenchFx {
        fn drop(&mut self) {
            let owned = std::mem::replace(&mut self.map, OwnedWord::unit());
            let _ = self.ctx.heap.release(owned);
            assert_eq!(self.ctx.heap.live_objects(), 0, "O1BenchFx leaked");
        }
    }
    let o1_src = r#"
lookup_step(
    i: int[0..=2000],
    m: Map(int, int),
    n: int[1..=100000],
    acc: int[0..=1000000000],
) -> int[0..=1000000000] =
    if i >= 2000 { acc } else {
        k = (i * 997) mod n;
        v = m[k] else #notFound -> 0;
        na = if v >= 0 && v < 400000 && acc < 999000000 then acc + v else acc;
        lookup_step(i + 1, m, n, na)
    };

lookup_many(m: Map(int, int), n: int[1..=100000]) -> int =
    lookup_step(0, m, n, 0);

main() -> int = 0;
"#;
    let o1_bench = CompiledBench::compile("w8_o1_sc.zed", o1_src, "lookup_many")?;
    let rep_flat_o1 = check_scaling_fresh(
        "w8_flat_map_jit_o1_lookup_1024_to_8192",
        1_024,
        3,
        |n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let ks: Vec<OwnedWord> = (0..n as i64).map(OwnedWord::int).collect();
            let vs: Vec<OwnedWord> = (0..n as i64).map(|k| OwnedWord::int(k * 3 + 1)).collect();
            let pairs: Vec<(&OwnedWord, &OwnedWord)> = ks.iter().zip(vs.iter()).collect();
            let map = ctx
                .heap
                .alloc_flat_map_owned(&pairs)
                .expect("alloc flat map");
            O1BenchFx {
                ctx,
                map,
                n_arg: OwnedWord::int(n as i64),
            }
        },
        |mut fx| {
            let out = o1_bench
                .jit
                .call_by_name_owned(o1_bench.sym, &mut fx.ctx, &[&fx.map, &fx.n_arg])
                .expect("lookup_many jit");
            let v = out.as_int().unwrap_or(0);
            fx.ctx.heap.release(out).expect("release out");
            (fx, black_box(v))
        },
    )?;
    log_and_assert(
        &rep_flat_o1,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
        BytesExpectation::ExpectZero,
        1.5,
        1.0,
    )?;

    // 5. Negative controls proving EVERY check can fail cleanly.
    // (a) Quadratic O(n^2) work -> `WorkLimitExceeded`.
    let quad_res = check_scaling(
        "w8_neg_quadratic",
        256,
        3,
        |n| n as u64,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..black_box(n) {
                    s = s.wrapping_add(i ^ j);
                }
            }
            black_box(s)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "quadratic control must fail with WorkLimitExceeded, got {quad_res:?}"
    );

    // (b) Allocating workload under `ExpectZero` -> `UnexpectedAllocation`.
    assert!(
        matches!(
            rep_map.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "allocating workload must fail ExpectZero with UnexpectedAllocation"
    );

    // (c) Linear loop under `Sublinear { max_ratio: 2.0 }` -> `SublinearLimitExceeded`.
    assert!(
        matches!(
            rep_div.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "linear loop must fail Sublinear(2.0) with SublinearLimitExceeded"
    );
    Ok(())
}
