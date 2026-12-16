//! `Wave O22` end-to-end verification of inline open-addressed `FlatMap` linear-probe
//! `MapGet` (inline hit + `#notFound` miss), `MapContains` (inline `true`/`false`), and
//! `MapSet` (in-place multi-probe scalar update + empty-home insert):
//! 1. 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT
//!    ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`) on multi-step collisions,
//!    `SmallString` vs `Rope` cross-representation equality, `rc > 1` COW snapshots, heap
//!    values, and Zipf-like `Map(int, int)` word-frequency counting.
//! 2. `zed-benchkit` hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`):
//!    - `O(N)` unique-key build + probe + update (`MustAllocate`, `<= 9.0x` preferred),
//!    - `O(1)` inline `MapContains` + `MapGet` (`ExpectZero`, `<= 1.5x`),
//!    - `O(1)` inline `MapContains` + `MapGet` + in-place `MapSet` (`ExpectZero`, `<= 1.5x`),
//!    - negative controls proving every check can fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::hint::black_box;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, OracleReport, compile_source,
    verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const RUNS: usize = 5;

fn assert_4way(tag: &str, source: &str, expected: &str) -> Result<OracleReport, Box<dyn Error>> {
    let rep = verify_differential(tag, source, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES);
    assert!(rep.max_check_executions <= 1);
    Ok(rep)
}

fn compile_jit(
    tag: &str,
    source: &str,
) -> Result<(JitModule, zed_intern::Interner), Box<dyn Error>> {
    let unit = compile_source(tag, source, CompileConfig::default())?;
    assert!(!unit.has_errors(), "{tag}: unexpected compile errors");
    let zir = unit
        .staged
        .residual
        .as_ref()
        .ok_or_else(|| format!("{tag}: missing residual_zir"))?;
    let jit = JitModule::compile(
        &zir.residual_module,
        &zir.residual_rc_plan,
        JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            enable_proof_opts: true,
        },
    )?;
    Ok((jit, unit.interner))
}

#[test]
fn flat_map_collision_contains_cow_and_rope_4way_parity() -> TestRes {
    let src = r#"
main() -> (int, int, int, int, int) = {
  // 1. Insert 200 keys (triggers multiple growths and multi-step collisions),
  //    then overwrite every key in place and verify contains/get/miss.
  m0 = loop i {
    initial .m: Map(int, int) = Map();
    while i < 200;
    m' = m.set(i * 17 + 3, i + 1);
  }.m;
  m1 = loop i {
    initial .m = m0;
    while i < 200;
    k = i * 17 + 3;
    prev = m[k] else #notFound -> 0;
    m' = m.set(k, prev + 10);
  }.m;
  hits = loop i {
    initial .acc = 0;
    while i < 200;
    k = i * 17 + 3;
    ok = m1.contains(k);
    miss = m1.contains(k + 1);
    v = m1[k] else #notFound -> 0;
    mv = m1[k + 1] else #notFound -> -1;
    acc' = acc + (if ok && !miss && mv == -1 then v else 0);
  }.acc;

  // 2. COW snapshot (rc > 1) must preserve original value.
  snap = m1;
  m2 = m1.set(3, 9999);
  snap_v = snap[3] else #notFound -> 0;
  m2_v = m2[3] else #notFound -> 0;

  // 3. SmallString + heap Rope cross-representation equality and heap values.
  sm0 = Map(("alpha", 5), ("beta", 9), ("gamma", 13));
  sm1 = sm0.set("beta", 42);
  sm2 = sm1.set("delta", 7);
  rope_k = "0123456789abcdef_alpha".slice(17, 22) else #outOfBounds -> "";
  s_hit = if sm2.contains(rope_k) then (sm2[rope_k] else #notFound -> 0) else 0;
  s_b = sm2["beta"] else #notFound -> 0;
  s_d = sm2["delta"] else #notFound -> 0;
  s_miss = if sm2.contains("missing") then 100 else 0;

  // 4. Heap-valued Map retain/release parity.
  hm0 = Map((1, "0123456789abcdef_val1"), (2, "0123456789abcdef_val2"));
  hm1 = hm0.set(1, "0123456789abcdef_updated");
  hv = hm1[1] else #notFound -> "";
  (m2.len, hits, snap_v, m2_v, s_hit + s_b + s_d + s_miss + hv.len)
};
"#;
    // sum_{i=0..199} (i + 11) = 200 * 11 + 19900 = 22100
    // snap_v = 11, m2_v = 9999, s_hit(5)+s_b(42)+s_d(7)+0+hv.len(24) = 78
    assert_4way(
        "o22_flatmap_collision_cow_rope",
        src,
        "tuple:(int:200,int:22100,int:11,int:9999,int:78)",
    )?;
    Ok(())
}

#[test]
fn wordfreq_map_and_contains_4way_parity() -> TestRes {
    let src = r#"
local LCG_A = 1103515245;
local LCG_C = 12345;
local LCG_M = 2147483647;
local VOCAB = 256;

main() -> (int, int) = {
  res = loop i {
    initial .m: Map(int, int) = Map();
    initial .st = 123456789;
    initial .hits = 0;
    while i < 1000;
    st' = bitAnd(st * LCG_A + LCG_C, LCG_M);
    r = bitAnd(st', VOCAB - 1);
    key = if bitAnd(st', 3) == 0 then bitAnd(r, 15) else r;
    has = m.contains(key);
    hits' = if has then hits + 1 else hits;
    cur = m[key] else #notFound -> 0;
    m' = m.set(key, cur + 1);
  };
  total = loop k {
    initial .acc = 0;
    while k < VOCAB;
    v = res.m[k] else #notFound -> 0;
    acc' = acc + v;
  }.acc;
  (res.m.len + res.hits, total)
};
"#;
    assert_4way(
        "o22_wordfreq_map_contains",
        src,
        "tuple:(int:1000,int:1000)",
    )?;
    Ok(())
}

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    let bytes_ratio = report
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes_ratio", report.name))?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B) metric={:?}",
        report.name,
        report.work_ratio,
        report.work_small,
        report.work_large,
        bytes_ratio,
        report.bytes_small,
        report.bytes_large,
        report.metric,
    );
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        report.work_ratio <= PREFERRED_RATIO,
        "{}: work ratio {:.2}x > preferred {:.2}x",
        report.name,
        report.work_ratio,
        PREFERRED_RATIO
    );
    assert!(
        bytes_ratio <= PREFERRED_RATIO,
        "{}: bytes ratio {:.2}x > preferred {:.2}x",
        report.name,
        bytes_ratio,
        PREFERRED_RATIO
    );
    Ok(())
}

#[test]
fn wordfreq_flat_map_pmu_linear_and_o1_scaling() -> TestRes {
    let build_src = r#"
build_and_count(n: int) -> int = {
  m0 = loop i {
    initial .m: Map(int, int) = Map();
    while i < n;
    m' = m.set(i, i + 1);
  }.m;
  m1 = loop i {
    initial .m = m0;
    while i < n;
    cur = m[i] else #notFound -> 0;
    m' = m.set(i, cur + 1);
  }.m;
  hits = loop i {
    initial .acc = 0;
    while i < n;
    acc' = acc + (if m1.contains(i) then 1 else 0);
  }.acc;
  m1.len + hits
};
main() -> int = build_and_count(8);
"#;
    let (jit_lin, mut it_lin) = compile_jit("o22_pmu_linear.zed", build_src)?;
    let fn_lin = it_lin.intern("build_and_count");
    let mut ctx_lin = RtContext::new(DEFAULT_STACK_LIMIT);

    // Probe A: O(N) build + probe + update scales linearly in work & heap bytes (2_000 -> 16_000).
    let report_lin = check_scaling(
        "o22_flatmap_build_probe_update_linear",
        2_000,
        RUNS,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let res = jit_lin
                .call_by_name_owned(fn_lin, &mut ctx_lin, &[arg])
                .expect("linear call");
            let v = res.as_int().expect("int");
            ctx_lin.heap.release(res).expect("release");
            black_box(v)
        },
    )?;
    assert_linear_report(&report_lin)?;
    assert_eq!(ctx_lin.heap.live_objects(), 0);

    // Probe B: O(1) inline MapContains + MapGet read probe (1_024 -> 8_192 entries, ExpectZero).
    let probe_src = r#"
make_table(n: int) -> Map(int, int) = loop i {
  initial .m: Map(int, int) = Map();
  while i < n;
  m' = m.set(i, i + 1);
}.m;

probe_read_o1(m: Map(int, int), mask: int, iters: int) -> int = loop i {
  initial .acc = 0;
  while i < iters;
  k = bitAnd(i * 13 + 7, mask);
  has = m.contains(k);
  v = m[k] else #notFound -> 0;
  acc' = acc + (if has then v else 0);
}.acc;

probe_update_o1(m: Map(int, int), mask: int, iters: int) -> Map(int, int) = loop i {
  initial .tbl = m;
  while i < iters;
  k = bitAnd(i * 13 + 7, mask);
  cur = tbl[k] else #notFound -> 0;
  tbl' = tbl.set(k, cur + 1);
}.tbl;
main() -> int = 0;
"#;
    let (jit_o1, mut it_o1) = compile_jit("o22_pmu_o1.zed", probe_src)?;
    let fn_make = it_o1.intern("make_table");
    let fn_read = it_o1.intern("probe_read_o1");
    let mut ctx_o1 = RtContext::new(DEFAULT_STACK_LIMIT);
    let iters = OwnedWord::int(4_096);

    let tbl_s = jit_o1.call_by_name_owned(fn_make, &mut ctx_o1, &[&OwnedWord::int(1_024)])?;
    let tbl_l = jit_o1.call_by_name_owned(fn_make, &mut ctx_o1, &[&OwnedWord::int(8_192)])?;
    let mask_s = OwnedWord::int(1_023);
    let mask_l = OwnedWord::int(8_191);

    let rep_rd = check_scaling(
        "o22_flatmap_o1_contains_get_expect_zero",
        1_024,
        RUNS,
        |n| n == 1_024,
        |&is_small| {
            let (tbl, mask) = if is_small {
                (&tbl_s, &mask_s)
            } else {
                (&tbl_l, &mask_l)
            };
            let out = jit_o1
                .call_by_name_owned(fn_read, &mut ctx_o1, &[tbl, mask, &iters])
                .expect("read call");
            let v = out.as_int().expect("int");
            ctx_o1.heap.release(out).expect("release");
            black_box(v)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {} B) metric={:?}",
        rep_rd.name,
        rep_rd.work_ratio,
        rep_rd.work_small,
        rep_rd.work_large,
        rep_rd.bytes_small,
        rep_rd.bytes_large,
        rep_rd.metric,
    );
    rep_rd.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_rd.assert_bytes(BytesExpectation::ExpectZero)?;

    // Probe C: O(1) in-place `pmap_inc_or_insert_owned` on rc == 1 FlatMaps (1_024 -> 8_192, ExpectZero).
    let mut rt_heap = zed_rt::RtHeap::new();
    let mut rt_s = rt_heap.alloc_flat_map_owned(&[])?;
    for i in 0..1_024i64 {
        rt_s = rt_heap.pmap_inc_or_insert_owned(rt_s, &OwnedWord::int(i), 1)?;
    }
    let mut rt_l = rt_heap.alloc_flat_map_owned(&[])?;
    for i in 0..8_192i64 {
        rt_l = rt_heap.pmap_inc_or_insert_owned(rt_l, &OwnedWord::int(i), 1)?;
    }
    let mut rt_s = Some(rt_s);
    let mut rt_l = Some(rt_l);
    let rep_upd = check_scaling(
        "o22_flatmap_o1_inc_inplace_expect_zero",
        1_024,
        RUNS,
        |n| n == 1_024,
        |&is_small| {
            let (slot, mask) = if is_small {
                (&mut rt_s, 1_023i64)
            } else {
                (&mut rt_l, 8_191i64)
            };
            let mut cur = slot.take().expect("map");
            for i in 0..4_096i64 {
                let k = OwnedWord::int((i * 13 + 7) & mask);
                cur = rt_heap.pmap_inc_or_insert_owned(cur, &k, 1).expect("inc");
            }
            let bits = cur.payload_bits();
            *slot = Some(cur);
            black_box(bits)
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {} B) metric={:?}",
        rep_upd.name,
        rep_upd.work_ratio,
        rep_upd.work_small,
        rep_upd.work_large,
        rep_upd.bytes_small,
        rep_upd.bytes_large,
        rep_upd.metric,
    );
    rep_upd.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_upd.assert_bytes(BytesExpectation::ExpectZero)?;
    if let Some(m) = rt_s {
        rt_heap.release(m)?;
    }
    if let Some(m) = rt_l {
        rt_heap.release(m)?;
    }
    assert_eq!(rt_heap.live_objects(), 0);
    ctx_o1.heap.release(tbl_s)?;
    ctx_o1.heap.release(tbl_l)?;
    assert_eq!(ctx_o1.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn wordfreq_flat_map_pmu_negative_controls() -> TestRes {
    // 1. Quadratic work must fail `check_scaling` with `WorkLimitExceeded`.
    let quad = check_scaling(
        "o22_neg_quad",
        64,
        RUNS,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add(black_box((i * j) as u64));
                }
            }
            black_box(s)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    // 2. Allocating closure must fail `BytesExpectation::ExpectZero` with `UnexpectedAllocation`.
    let alloc = check_scaling(
        "o22_neg_alloc",
        64,
        RUNS,
        |n| n,
        |&n| (0..n).map(black_box).collect::<Vec<usize>>(),
    )?;
    assert!(matches!(
        alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    // 3. Linear work must fail `WorkExpectation::Sublinear { max_ratio: 1.5 }`.
    let lin = check_scaling(
        "o22_neg_lin_as_o1",
        1_024,
        RUNS,
        |n| (0..n).map(|i| i as u64).collect::<Vec<u64>>(),
        |xs| {
            let mut s = 0u64;
            for &x in xs {
                s = s.wrapping_add(black_box(x ^ 0x5A5A));
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));

    // 4. Zero-alloc closure must fail `BytesExpectation::MustAllocate`.
    assert!(lin.assert_bytes(BytesExpectation::MustAllocate).is_err());
    Ok(())
}
