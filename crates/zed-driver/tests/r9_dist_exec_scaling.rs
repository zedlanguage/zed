//! Hardware-PMU `1x -> 8x` dual-metric scaling benchmarks (`RetiredInstructions`
//! and `CountingAllocator`) and negative controls for `R9-02b/dist-exec`:
//! 1. 2-phase missing-hash diff + BLAKE3-256 + `codec_bin` + 5-check verify batch (`MustAllocate`, `<= 9.0x`).
//! 2. Naiad pointstamp & hyperplane cross-device wave scheduling (`MustAllocate`, `<= 9.0x`).
//! 3. `UnitImage` warm-worker `O(1)` open-addressed table probe (`ExpectZero`, `0 -> 0 B`, `<= 1.5x`).
//! 4. Negative controls proving `WorkLimitExceeded` and `UnexpectedAllocation`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{CompileConfig, CompiledUnit, compile_source};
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

const MODULE_PATHS: [&str; 5] = [
    "zed/backend/dist_exec/unit_cache.zed",
    "zed/backend/dist_exec/closure_ship.zed",
    "zed/backend/dist_exec/verify_pipe.zed",
    "zed/backend/dist_exec/frontier_sched.zed",
    "zed/backend/dist_exec.zed",
];

const SHIP_VERIFY_BENCH_DRIVER: &str = r#"
dist_bench_ship_and_verify(n: int) -> int = {
    local built = loop {
        initial i = 0;
        initial hashes: [int] = [];
        initial offs: [int] = [0];
        initial tgts: [int] = [];
        initial roots: [int] = [];
        initial have: [int] = [];
        while i < n;
        hashes' = hashes.push(100000 + i);
        local is_root = (i mod 4) == 0;
        roots' = if is_root { roots.push(i) } else { roots };
        have' = if (i mod 4) == 3 { have.push(100000 + i) } else { have };
        local has_child = (i mod 4) < 3 && (i + 1) < n;
        tgts' = if has_child { tgts.push(i + 1) } else { tgts };
        offs' = offs.push(if has_child { tgts.len + 1 } else { tgts.len });
        i' = i + 1;
    };
    local missing = ship_want_missing_ids(
        built.roots,
        built.hashes,
        built.offs,
        built.tgts,
        built.have,
    );
    local st = loop {
        initial k = 0;
        initial ok = true;
        initial total_bytes = 0;
        initial cache = unit_cache_new();
        while k < missing.len && ok;
        local cid = missing[k] else #outOfBounds -> 0;
        local use_tier1 = (cid mod 2) == 0;
        local ckind = if use_tier1 { 1 } else { 2 };
        local cwords = if use_tier1 {
            [3, 2, 0, 0, 0, 1, 1, 0, 0, 1, 1, 2]
        } else {
            [2, 2, 2, 1, 1, 0, 1, -1]
        };
        local frame = ship_encode_closure_frame(
            16,
            false,
            false,
            10,
            4,
            [3, 5, 8, 5, 9],
            [1, 0, 1, 0, 1],
            [-1, 0, 0, 2, 2],
            [-1, -1, -1, -1, -1],
            ckind,
            cwords,
        );
        local vres = match ship_verify_frame_hash(frame) {
            #ok -> match ship_decode_closure_frame(frame) {
                #corruptClosure -> -1,
                dec -> {
                    local actual = dist_blake3_u8(dec.payload_bytes);
                    match verify_decoded_closure(
                        actual,
                        dec.claimed_hash,
                        dec.payload_bytes.len,
                        dec.grant_mask,
                        48,
                        dec.is_cryptosafe,
                        dec.has_secret,
                        dec.target_hint,
                        dec.result_node,
                        dec.node_ops,
                        dec.node_reprs,
                        dec.node_in0,
                        dec.node_in1,
                        dec.cert_kind,
                        dec.cert_words,
                    ) {
                        #hashMismatch -> -2,
                        #corruptClosure -> -3,
                        #invalidZirOrRc -> -4,
                        #invalidTraceOrder -> -5,
                        #grantEscalationDenied -> -6,
                        #secretExportDenied -> -7,
                        vc -> vc.hash_w0,
                    }
                },
            },
            #corruptClosure -> -8,
            #hashMismatch -> -9,
        };
        local next_cache = if vres >= 0 {
            local key = UnitCacheKey(
                closure_hash: 100000 + cid,
                target_profile_id: 10,
                rt_abi_hash: 9001,
            );
            match unit_cache_insert(cache, key, frame.len, 0, 16) {
                #invalidUnitImage -> cache,
                pair -> pair[0],
            }
        } else {
            cache
        };
        ok' = vres >= 0;
        total_bytes' = total_bytes + frame.len;
        cache' = next_cache;
        k' = k + 1;
    };
    if st.ok && st.cache.entries.len == missing.len && st.total_bytes > 0 {
        st.cache.entries.len + st.total_bytes
    } else {
        -1
    }
};
"#;

struct CompiledUnitJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledUnitJit {
    fn compile_src(name: &str, src: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(name, src, CompileConfig::default())?;
        assert!(!unit.has_errors(), "compile errors in `{name}`");
        let elab = unit.elaborated().ok_or("missing elaborated unit")?;
        let cfg = JitConfig {
            atoms: unit.atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        };
        let jit = JitModule::compile(&elab.module, &elab.rc_plan, cfg)?;
        Ok(Self { unit, jit })
    }

    fn compile_file(rel: &str) -> Result<Self, Box<dyn Error>> {
        let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .join("../..")
            .join(rel);
        let src = fs::read_to_string(path)?;
        Self::compile_src(rel, &src)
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
    out.push_str(SHIP_VERIFY_BENCH_DRIVER);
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
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "heap leak in scalar bench fixture"
        );
    }
}

fn run_i64_entry(
    jit: &JitModule,
    sym: SymId,
    mut fx: ScalarBenchFixture,
) -> (i64, ScalarBenchFixture) {
    let refs = [&fx.arg];
    let res = jit.call_by_name_owned(sym, &mut fx.ctx, &refs);
    assert!(res.is_ok(), "JIT scaling call failed");
    let val = if let Ok(out) = res {
        let v = out
            .as_ref(&fx.ctx.heap)
            .ok()
            .and_then(|w| w.as_int())
            .unwrap_or(-1);
        let rel = fx.ctx.heap.release(out);
        assert!(rel.is_ok(), "heap release failed");
        assert_eq!(
            fx.ctx.heap.live_objects(),
            0,
            "heap leak during PMU scaling"
        );
        v
    } else {
        -1
    };
    assert!(
        val > 0,
        "scaling driver returned non-positive sentinel `{val}`"
    );
    (black_box(val), fx)
}

struct PrebuiltUnitTable {
    ctx: RtContext,
    table: Option<OwnedWord>,
    count: OwnedWord,
    live_before: u64,
}

impl PrebuiltUnitTable {
    fn build(jit: &JitModule, build_sym: SymId, count: usize) -> Self {
        let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
        let cap_word = OwnedWord::int((count * 2) as i64);
        let cnt_word = OwnedWord::int(count as i64);
        let refs = [&cap_word, &cnt_word];
        let built = jit.call_by_name_owned(build_sym, &mut ctx, &refs);
        assert!(built.is_ok(), "unit_flat_table_build failed");
        let tbl = built.ok();
        let live_before = ctx.heap.live_objects();
        assert!(live_before > 0, "prebuilt table must hold heap arrays");
        Self {
            ctx,
            table: tbl,
            count: cnt_word,
            live_before,
        }
    }
}

impl Drop for PrebuiltUnitTable {
    fn drop(&mut self) {
        if let Some(tbl) = self.table.take() {
            let rel = self.ctx.heap.release(tbl);
            assert!(rel.is_ok(), "prebuilt table release failed");
        }
        assert_eq!(
            self.ctx.heap.live_objects(),
            0,
            "heap leak after O(1) unit cache drop"
        );
    }
}

fn assert_report(
    report: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    assert_eq!(report.metric, WorkMetric::RetiredInstructions);
    eprintln!(
        "[r9_dist_exec_scaling] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {} B)",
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
        "work ratio {:.2}x > {max_work:.2}x in `{}`",
        report.work_ratio,
        report.name
    );
    if let Some(br) = report.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x in `{}`",
            br,
            report.name
        );
    }
    Ok(())
}

#[test]
fn r9_dist_exec_pmu_scaling_and_negative_controls() -> TestRes {
    let combined_src = load_combined_with_driver()?;
    let combined = CompiledUnitJit::compile_src("dist_exec_combined.zed", &combined_src)?;
    let sched = CompiledUnitJit::compile_file("zed/backend/dist_exec/frontier_sched.zed")?;
    let ucache = CompiledUnitJit::compile_file("zed/backend/dist_exec/unit_cache.zed")?;

    // 1. O(N) 2-phase missing-hash diff + BLAKE3-256 + codec_bin + 5-check verification batch (16 -> 128).
    let sym_ship = combined.sym("dist_bench_ship_and_verify")?;
    let r_ship = check_scaling_fresh(
        "r9_dist_ship_verify_batch_16_to_128",
        16,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&combined.jit, sym_ship, fx),
    )?;
    r_ship.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_ship,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 2. O(V + E) Naiad pointstamp & hyperplane cross-device wave scheduling (128 -> 1024).
    let sym_sched = sched.sym("sched_bench_frontier_waves")?;
    let r_sched = check_scaling_fresh(
        "r9_dist_frontier_wave_sched_128_to_1024",
        128,
        5,
        ScalarBenchFixture::new,
        |fx| run_i64_entry(&sched.jit, sym_sched, fx),
    )?;
    r_sched.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert_report(
        &r_sched,
        BytesExpectation::MustAllocate,
        LINEAR_WORK_CAP,
        LINEAR_WORK_CAP,
    )?;

    // 3. O(1) zero-allocation UnitImage warm lookup over pre-built 1,024 -> 8,192 tables.
    let sym_build = ucache.sym("unit_flat_table_build")?;
    let sym_probe = ucache.sym("unit_cache_bench_o1_probe_tbl")?;
    let r_o1 = check_scaling_fresh(
        "r9_dist_unit_cache_o1_1024_to_8192",
        1024,
        5,
        |n| PrebuiltUnitTable::build(&ucache.jit, sym_build, n),
        |mut tbl| {
            let val = if let Some(ref handle) = tbl.table {
                let refs = [handle, &tbl.count];
                let res = ucache
                    .jit
                    .call_by_name_owned(sym_probe, &mut tbl.ctx, &refs);
                assert!(res.is_ok(), "O(1) unit cache probe failed");
                if let Ok(out) = res {
                    let v = out
                        .as_ref(&tbl.ctx.heap)
                        .ok()
                        .and_then(|w| w.as_int())
                        .unwrap_or(-1);
                    let rel = tbl.ctx.heap.release(out);
                    assert!(rel.is_ok(), "probe scalar release failed");
                    assert_eq!(tbl.ctx.heap.live_objects(), tbl.live_before);
                    v
                } else {
                    -1
                }
            } else {
                -1
            };
            assert!(val > 0, "O(1) unit cache probe returned `{val}`");
            (black_box(val), tbl)
        },
    )?;
    r_o1.assert_work(WorkExpectation::Sublinear { max_ratio: O1_CAP })?;
    assert_report(&r_o1, BytesExpectation::ExpectZero, O1_CAP, O1_CAP)?;

    // 4. Negative controls: quadratic -> WorkLimitExceeded; allocating -> UnexpectedAllocation.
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
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on O(N^2) control, got {quad:?}"
    );

    let alloc_rep = check_scaling(
        "r9_dist_neg_alloc_control_64_to_512",
        64,
        3,
        |n| n,
        |&n| {
            let buf: Vec<u64> = (0..n as u64).collect();
            black_box(buf.iter().sum::<u64>())
        },
    )?;
    let zero_err = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(zero_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {zero_err:?}"
    );
    Ok(())
}
