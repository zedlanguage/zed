//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for distributed execution:
//! 1. 2-phase missing-hash diff + BLAKE3-256 + `codec_bin` + 5-check verify batch (`MustAllocate`, `<= 9.0x`).
//! 2. Naiad pointstamp & hyperplane cross-device wave scheduling (`MustAllocate`, `<= 9.0x`).
//! 3. `UnitImage` warm-worker `O(1)` open-addressed table probe (`ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 4. Real aligned-block `dist_verify_partition_invariance`, warm session, and `ship_want_missing_ids`.
//! 5. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and `SublinearLimitExceeded`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, DiagFormat, compile_source};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const O1_CAP: f64 = 1.5;
const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

const MODULE_PATHS: [&str; 6] = [
    "zed/backend/dist_exec/unit_cache.zed",
    "zed/backend/dist_exec/closure_ship.zed",
    "zed/backend/dist_exec/verify_pipe.zed",
    "zed/backend/dist_exec/frontier_sched.zed",
    "zed/backend/dist_exec.zed",
    "zed/backend/dist_exec/session_verify.zed",
];

const EXTRA_BENCH_DRIVER: &str = r#"
dist_bench_ship_and_verify(n: int) -> int = {
    local built = loop {
        initial i = 0; initial hashes: [int] = []; initial offs: [int] = [0];
        initial tgts: [int] = []; initial roots: [int] = []; initial have: [int] = [];
        while i < n;
        hashes' = hashes.push(100000 + i);
        roots' = if (i mod 4) == 0 { roots.push(i) } else { roots };
        have' = if (i mod 4) == 3 { have.push(100000 + i) } else { have };
        local hc = (i mod 4) < 3 && (i + 1) < n;
        tgts' = if hc { tgts.push(i + 1) } else { tgts };
        offs' = offs.push(if hc { tgts.len + 1 } else { tgts.len });
        i' = i + 1;
    };
    local empty_m: [int] = [];
    local missing = match ship_want_missing_ids(built.roots, built.hashes, built.offs, built.tgts, built.have) {
        #malformedClosureGraph -> empty_m, ms -> ms,
    };
    local st = loop {
        initial k = 0; initial ok = missing.len > 0; initial total_bytes = 0; initial cache = unit_cache_new();
        while k < missing.len && ok;
        local cid = missing[k] else #outOfBounds -> 0;
        local use_t1 = (cid mod 2) == 0;
        local frame = ship_encode_closure_frame(
            16, false, false, 10, 9001, 4, [3, 5, 8, 5, 9], [1, 0, 1, 0, 1],
            [-1, 0, 0, 2, 2], [-1, -1, -1, -1, -1], if use_t1 { 1 } else { 2 },
            if use_t1 { [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2] } else { [2, 2, 2, 1, 1, 0, 1, -1] },
        );
        local vres = match ship_verify_frame_hash(frame) {
            #ok -> match ship_decode_closure_frame(frame) {
                #corruptClosure -> -1,
                dec -> if dec.target_hint != 10 || dec.abi_hash != 9001 { -10 } else {
                    match verify_decoded_closure(
                        dist_blake3_u8(dec.payload_bytes), dec.claimed_hash, dec.payload_bytes.len,
                        dec.grant_mask, 48, dec.is_cryptosafe, dec.has_secret, 10, dec.result_node,
                        dec.node_ops, dec.node_reprs, dec.node_in0, dec.node_in1, dec.cert_kind, dec.cert_words,
                    ) {
                        #hashMismatch -> -2, #corruptClosure -> -3, #invalidZirOrRc -> -4,
                        #invalidTraceOrder -> -5, #grantEscalationDenied -> -6, #secretExportDenied -> -7,
                        vc -> vc.hash_w0,
                    }
                },
            },
            _ -> -8,
        };
        local next_cache = if vres >= 0 {
            match unit_cache_insert(cache, UnitCacheKey(closure_hash: 100000 + cid, target_profile_id: 10, rt_abi_hash: 9001), frame.len, 0, 16) {
                #invalidUnitImage -> cache, pair -> pair[0],
            }
        } else { cache };
        ok' = vres >= 0; total_bytes' = total_bytes + frame.len; cache' = next_cache; k' = k + 1;
    };
    if st.ok && st.cache.entries.len == missing.len && st.total_bytes > 0 { st.cache.entries.len + st.total_bytes } else { -1 }
};
bench_mk_part_fx(n: int) -> ([int], [int]) = (
    loop { initial i = 0; initial out: [int] = []; while i < n; out' = out.push(i * 7 + 3); i' = i + 1; }.out,
    loop { initial i = 0; initial out: [int] = [0]; while i < n; local nxt = i + 8; out' = out.push(if nxt < n { nxt } else { n }); i' = nxt; }.out,
);
bench_run_part_fx(fx: ([int], [int])) -> int = match dist_verify_partition_invariance(fx[0], fx[1]) { #partitionDivergence -> -1, d -> d };
bench_mk_warm_fx(n: int) -> (DistWorkerState, [int], [int], [int], [bool], [bool]) = {
    local st = loop {
        initial i = 0; initial m: int ->? int = Map(); initial hs: [int] = []; initial sz: [int] = [];
        initial gm: [int] = []; initial cs: [bool] = []; initial sc: [bool] = [];
        while i < n;
        local h = 1000 + i;
        m' = m.set(h, 64); hs' = hs.push(h); sz' = sz.push(64); gm' = gm.push(16); cs' = cs.push(false); sc' = sc.push(false); i' = i + 1;
    };
    (DistWorkerState(worker_id: 7, target_profile_id: 10, rt_abi_hash: 4242, allowed_caps: 16, cached_sizes: st.m, cached_count: n, total_bytes_received: n * 64, warm_hits: 0, cold_misses: 0, gc_evictions: 0), st.hs, st.sz, st.gm, st.cs, st.sc)
};
bench_run_warm_fx(fx: (DistWorkerState, [int], [int], [int], [bool], [bool])) -> int =
    match dist_worker_dispatch_session(fx[0], fx[1], fx[2], fx[3], fx[4], fx[5], 4242) { (_, s) -> if s.warm_hit && s.bytes_shipped == 0 { 1 } else { -1 }, _ -> -2 };
bench_mk_csr_fx(n: int) -> ([int], [int], [int], [int], [int]) = {
    local st = loop {
        initial i = 0; initial hs: [int] = []; initial offs: [int] = [0]; initial tgts: [int] = [];
        while i < n;
        hs' = hs.push(5000 + i); local hc = i + 1 < n;
        tgts' = if hc { tgts.push(i + 1) } else { tgts }; offs' = offs.push(if hc { tgts.len + 1 } else { tgts.len }); i' = i + 1;
    };
    local empty_have: [int] = [];
    ([0], st.hs, st.offs, st.tgts, empty_have)
};
bench_run_csr_fx(fx: ([int], [int], [int], [int], [int])) -> int =
    match ship_want_missing_ids(fx[0], fx[1], fx[2], fx[3], fx[4]) { #malformedClosureGraph -> -1, ms -> ms.len };
"#;

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile errors in `{name}`:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let jit = JitModule::compile(
            &elab.module,
            &elab.rc_plan,
            JitConfig {
                atoms: unit.atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn compile_file(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        Self::compile_src(rel, &fs::read_to_string(path)?)
    }

    fn sym(&self, fn_name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`").into())
    }
}

fn load_combined_with_driver() -> Result<String, Box<dyn Error>> {
    let mut out = String::new();
    for rel in MODULE_PATHS {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        out.push_str(&fs::read_to_string(path)?);
        out.push('\n');
    }
    out.push_str(EXTRA_BENCH_DRIVER);
    Ok(out)
}

struct ScalarBenchFixture {
    ctx: RtContext,
    arg: OwnedWord,
}

impl ScalarBenchFixture {
    fn new(n: usize) -> Self {
        Self {
            ctx: RtContext::new(DEFAULT_STACK_LIMIT),
            arg: OwnedWord::int(n as i64),
        }
    }
}

impl Drop for ScalarBenchFixture {
    fn drop(&mut self) {
        assert_eq!(self.ctx.heap.live_objects(), 0, "scalar fixture heap leak");
    }
}

fn run_i64_entry(
    jit: &JitModule,
    sym: SymId,
    mut fx: ScalarBenchFixture,
) -> (i64, ScalarBenchFixture) {
    let res = jit.call_by_name_owned(sym, &mut fx.ctx, &[&fx.arg]);
    assert!(res.is_ok(), "JIT scaling call failed");
    let val = if let Ok(out) = res {
        let v = out
            .as_ref(&fx.ctx.heap)
            .ok()
            .and_then(|w| w.as_int())
            .unwrap_or(-1);
        assert!(fx.ctx.heap.release(out).is_ok(), "heap release failed");
        assert_eq!(fx.ctx.heap.live_objects(), 0, "heap leak during scaling");
        v
    } else {
        -1
    };
    assert!(val > 0, "scaling driver returned `{val}`");
    (black_box(val), fx)
}

struct PrebuiltHandleFixture {
    ctx: RtContext,
    handle: Option<OwnedWord>,
    extra_arg: Option<OwnedWord>,
    live_before: u64,
}

impl PrebuiltHandleFixture {
    fn build(
        jit: &JitModule,
        build_sym: SymId,
        args: &[OwnedWord],
        extra_arg: Option<OwnedWord>,
    ) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let refs: Vec<&OwnedWord> = args.iter().collect();
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &refs);
        assert!(built.is_ok(), "prebuilt fixture builder failed");
        let live_before = ctx.heap.live_objects();
        assert!(live_before > 0, "prebuilt fixture must hold heap state");
        Self {
            ctx,
            handle: built.ok(),
            extra_arg,
            live_before,
        }
    }
}

impl Drop for PrebuiltHandleFixture {
    fn drop(&mut self) {
        if let Some(h) = self.handle.take() {
            assert!(self.ctx.heap.release(h).is_ok(), "fixture release failed");
        }
        assert_eq!(self.ctx.heap.live_objects(), 0, "fixture heap leak");
    }
}

fn run_prebuilt_entry(
    jit: &JitModule,
    sym: SymId,
    mut fx: PrebuiltHandleFixture,
) -> (i64, PrebuiltHandleFixture) {
    let Some(ref h) = fx.handle else {
        assert!(fx.handle.is_some(), "missing fixture handle");
        return (-1, fx);
    };
    let res = if let Some(ref extra) = fx.extra_arg {
        jit.call_by_name_owned(sym, &mut fx.ctx, &[h, extra])
    } else {
        jit.call_by_name_owned(sym, &mut fx.ctx, &[h])
    };
    assert!(res.is_ok(), "prebuilt JIT call failed");
    let val = if let Ok(out) = res {
        let v = out
            .as_ref(&fx.ctx.heap)
            .ok()
            .and_then(|w| w.as_int())
            .unwrap_or(-1);
        assert!(fx.ctx.heap.release(out).is_ok(), "scalar release failed");
        assert_eq!(fx.ctx.heap.live_objects(), fx.live_before);
        v
    } else {
        -1
    };
    assert!(val > 0, "prebuilt fixture returned `{val}`");
    (black_box(val), fx)
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_dist_exec_scaling] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{} B)",
        report.name,
        report.metric,
        report.work_ratio,
        report.work_small,
        report.work_large,
        report.bytes_ratio,
        report.bytes_small,
        report.bytes_large,
    );
    report.assert_bytes(bytes)?;
    assert!(
        report.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

fn assert_linear_report(report: &ScalingReport) -> TestRes {
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        report,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )
}

fn run_dist_prebuilt_benches(combined: &CompiledUnitJit) -> TestRes {
    for (name, mk, run) in [
        (
            "r9_dist_partition_invariance_128_to_1024",
            "bench_mk_part_fx",
            "bench_run_part_fx",
        ),
        (
            "r9_dist_warm_session_128_to_1024",
            "bench_mk_warm_fx",
            "bench_run_warm_fx",
        ),
        (
            "r9_dist_ship_want_missing_128_to_1024",
            "bench_mk_csr_fx",
            "bench_run_csr_fx",
        ),
    ] {
        let (mk_s, run_s) = (combined.sym(mk)?, combined.sym(run)?);
        assert_linear_report(&check_scaling_fresh(
            name,
            128,
            5,
            |n| {
                PrebuiltHandleFixture::build(&combined.jit, mk_s, &[OwnedWord::int(n as i64)], None)
            },
            |fx| run_prebuilt_entry(&combined.jit, run_s, fx),
        )?)?;
    }
    Ok(())
}

fn run_dist_negative_controls() -> TestRes {
    let quad = check_scaling(
        "r9_dist_neg_quadratic_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling(
        "r9_dist_neg_alloc_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.iter().sum::<u64>())
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let lin_scan = check_scaling(
        "r9_dist_neg_sublinear_1024_to_8192",
        1024,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 1;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(matches!(
        lin_scan.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_dist_exec_pmu_scaling_and_negative_controls() -> TestRes {
    let combined =
        CompiledUnitJit::compile_src("dist_exec_combined.zed", &load_combined_with_driver()?)?;
    let sched = CompiledUnitJit::compile_file("zed/backend/dist_exec/frontier_sched.zed")?;
    let ucache = CompiledUnitJit::compile_file("zed/backend/dist_exec/unit_cache.zed")?;

    let sym_ship = combined.sym("dist_bench_ship_and_verify")?;
    assert_linear_report(&check_scaling_fresh(
        "r9_dist_ship_verify_batch_16_to_128",
        16,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&combined.jit, sym_ship, fx),
    )?)?;

    let sym_sched = sched.sym("sched_bench_frontier_waves")?;
    assert_linear_report(&check_scaling_fresh(
        "r9_dist_frontier_wave_sched_128_to_1024",
        128,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&sched.jit, sym_sched, fx),
    )?)?;

    let sym_build = ucache.sym("unit_flat_table_build")?;
    let sym_probe = ucache.sym("unit_cache_bench_o1_probe_tbl")?;
    let r_o1 = check_scaling_fresh(
        "r9_dist_unit_cache_o1_1024_to_8192",
        1024,
        5,
        |n| {
            PrebuiltHandleFixture::build(
                &ucache.jit,
                sym_build,
                &[OwnedWord::int((n * 2) as i64), OwnedWord::int(n as i64)],
                Some(OwnedWord::int(n as i64)),
            )
        },
        |fx| run_prebuilt_entry(&ucache.jit, sym_probe, fx),
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    run_dist_prebuilt_benches(&combined)?;
    run_dist_negative_controls()
}
