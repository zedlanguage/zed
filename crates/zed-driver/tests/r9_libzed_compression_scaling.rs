#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification suite and negative
//! controls for the pure-Zed `libzed::codec` compression and archive suite
//! (`libzed/tests/codec_archive_bench.zed`):
//! 1. `bench_gzip_roundtrip_linear` (`O(N)` DEFLATE + CRC-32 + gzip, `MustAllocate`, `<= 9.0x`).
//! 2. `bench_bzip2_xz_roundtrip_linear` (`O(N)` chunked BWT bzip2 + LZMA2/CRC-64 xz, `MustAllocate`, `<= 9.0x`).
//! 3. `bench_containers_roundtrip_linear` (`O(N)` tar + zip deflate + rar5 lzss, `MustAllocate`, `<= 9.0x`).
//! 4. `bench_detect_and_zip_lookup_o1` (`O(1)` magic sniff + full `zip_lookup_index` probe on `8x` larger archives, `0 -> 0 B` `ExpectZero`, `<= 1.5x`).
//! 5. Negative controls (`WorkLimitExceeded`, `UnexpectedAllocation`, `SublinearLimitExceeded`).

use std::error::Error;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, PackageConfig, compile_source, link_workspace_to_source,
    load_workspace_from_file,
};
use zed_intern::SymId;
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

struct CodecBenchJit {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CodecBenchJit {
    fn build() -> Result<Self, Box<dyn Error>> {
        let libzed = discover_libzed_root()?;
        let ws = load_workspace_from_file(
            &libzed.join("tests/codec_archive_bench.zed"),
            &PackageConfig::default(),
        )?;
        assert!(!ws.has_errors(), "workspace errors: {:?}", ws.diagnostics);
        let mut src = link_workspace_to_source(&ws);
        src.push_str("\nmain() -> int = bench_entry_path_fixture(7).len;\n");
        let unit = compile_source("codec_archive_bench.zed", &src, CompileConfig::default())?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "compile diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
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
        Ok(Self { unit, jit })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing benchmark symbol `{name}`").into())
    }
}

fn discover_libzed_root() -> Result<PathBuf, Box<dyn Error>> {
    if let Some(raw) = std::env::var_os("ZED_LIBZED_DIR") {
        let candidate = PathBuf::from(raw);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
        return Err(format!(
            "ZED_LIBZED_DIR `{}` does not contain `zed.manifest`",
            candidate.display()
        )
        .into());
    }
    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    for rel in ["../../../libzed", "../../libzed"] {
        let candidate = manifest_dir.join(rel);
        if candidate.join("zed.manifest").is_file() {
            return Ok(candidate);
        }
    }
    Err("libzed root not found: set ZED_LIBZED_DIR or place `libzed/` beside workspace".into())
}

fn log_rep(rep: &ScalingReport) {
    println!(
        "[r9_libzed_compression_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
}

fn assert_preferred_linear(rep: &ScalingReport) -> TestRes {
    log_rep(rep);
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    if !cfg!(debug_assertions) {
        assert!(
            rep.work_ratio <= PREFERRED_RATIO,
            "{} work {:.2}x > {PREFERRED_RATIO:.2}x",
            rep.name,
            rep.work_ratio
        );
        if let Some(br) = rep.bytes_ratio {
            assert!(
                br <= PREFERRED_RATIO,
                "{} bytes {:.2}x > {PREFERRED_RATIO:.2}x",
                rep.name,
                br
            );
        }
    }
    Ok(())
}

fn run_linear_fixture(
    bj: &CodecBenchJit,
    name: &str,
    fix_entry: &str,
    bench_entry: &str,
    small_n: usize,
    runs: usize,
) -> TestRes {
    let sym_fix = bj.sym(fix_entry)?;
    let sym_run = bj.sym(bench_entry)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // Pre-build 1x and 8x input fixtures strictly outside the PMU measurement window.
    let n_sm = OwnedWord::from_scalar(Word::int(i64::try_from(small_n)?))?;
    let n_lg = OwnedWord::from_scalar(Word::int(i64::try_from(small_n * 8)?))?;
    let fix_sm = bj.jit.call_by_name_owned(sym_fix, &mut rt, &[&n_sm])?;
    let fix_lg = bj.jit.call_by_name_owned(sym_fix, &mut rt, &[&n_lg])?;

    let rep = check_scaling(
        name,
        small_n,
        runs,
        |n| if n == small_n { &fix_sm } else { &fix_lg },
        |arg| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_run, &mut rt, &[arg])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "{name} returned non-positive sentinel {val}");
            Ok(black_box(val))
        },
    )?;

    for w in [fix_sm, fix_lg, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "{name} leaked objects");
    assert_preferred_linear(&rep)
}

#[test]
fn r9_codec_linear_pmu_scaling_suite() -> TestRes {
    let bj = CodecBenchJit::build()?;
    run_linear_fixture(
        &bj,
        "r9_codec_gzip_rt_512_to_4096",
        "bench_payload_build_fixture",
        "bench_gzip_roundtrip_linear",
        512,
        5,
    )?;
    run_linear_fixture(
        &bj,
        "r9_codec_bzip2_xz_rt_512_to_4096",
        "bench_payload_build_fixture",
        "bench_bzip2_xz_roundtrip_linear",
        512,
        3,
    )?;
    run_linear_fixture(
        &bj,
        "r9_codec_containers_rt_16_to_128",
        "bench_entries_build_fixture",
        "bench_containers_roundtrip_linear",
        16,
        5,
    )?;
    Ok(())
}

#[test]
fn r9_codec_o1_magic_and_zip_lookup_expect_zero_pmu_scaling() -> TestRes {
    let bj = CodecBenchJit::build()?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // Pre-build 1x and 8x archive & path fixtures strictly outside the PMU measurement window.
    let sym_zip_fix = bj.sym("bench_zip_build_fixture")?;
    let sym_gz_fix = bj.sym("bench_gz_build_fixture")?;
    let sym_path = bj.sym("bench_entry_path_fixture")?;
    let sym_o1 = bj.sym("bench_detect_and_zip_lookup_o1")?;

    let zn_sm = OwnedWord::from_scalar(Word::int(64))?;
    let zn_lg = OwnedWord::from_scalar(Word::int(512))?;
    let gn_sm = OwnedWord::from_scalar(Word::int(512))?;
    let gn_lg = OwnedWord::from_scalar(Word::int(4096))?;
    let p_idx = OwnedWord::from_scalar(Word::int(7))?;

    let zi_sm = bj.jit.call_by_name_owned(sym_zip_fix, &mut rt, &[&zn_sm])?;
    let zi_lg = bj.jit.call_by_name_owned(sym_zip_fix, &mut rt, &[&zn_lg])?;
    let gz_sm = bj.jit.call_by_name_owned(sym_gz_fix, &mut rt, &[&gn_sm])?;
    let gz_lg = bj.jit.call_by_name_owned(sym_gz_fix, &mut rt, &[&gn_lg])?;
    let probe_path = bj.jit.call_by_name_owned(sym_path, &mut rt, &[&p_idx])?;

    let rep = check_scaling(
        "r9_codec_detect_and_zip_lookup_o1_64_to_512",
        64,
        7,
        |n| {
            if n == 64 {
                (&zi_sm, &gz_sm)
            } else {
                (&zi_lg, &gz_lg)
            }
        },
        |&(zi, gz)| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_o1, &mut rt, &[zi, gz, &probe_path])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "o1 detect+lookup sentinel {val}");
            Ok(black_box(val))
        },
    )?;

    for w in [
        zi_sm, zi_lg, gz_sm, gz_lg, probe_path, zn_sm, zn_lg, gn_sm, gn_lg, p_idx,
    ] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "o1 detect+lookup leaked objects");
    log_rep(&rep);
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_codec_pmu_negative_controls() -> TestRes {
    let bj = CodecBenchJit::build()?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);

    // 1. Quadratic blowup caught by WorkLimitExceeded.
    let quad_res = check_scaling(
        "r9_codec_neg_quadratic",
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
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded, got {quad_res:?}"
    );

    // 2. Hidden heap allocation caught by UnexpectedAllocation under ExpectZero.
    let alloc_rep = check_scaling(
        "r9_codec_neg_alloc",
        32,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected UnexpectedAllocation"
    );

    // 3. Genuine pure-Zed O(N) scan caught by SublinearLimitExceeded under O(1) bound.
    verify_sublinear_neg_control(&bj, &mut rt)
}

fn verify_sublinear_neg_control(bj: &CodecBenchJit, rt: &mut RtContext) -> TestRes {
    let sym_raw_fix = bj.sym("bench_raw_build_fixture")?;
    let sym_scan = bj.sym("bench_codec_linear_scan_neg")?;
    let n_sm = OwnedWord::from_scalar(Word::int(1024))?;
    let n_lg = OwnedWord::from_scalar(Word::int(8192))?;
    let buf_sm = bj.jit.call_by_name_owned(sym_raw_fix, rt, &[&n_sm])?;
    let buf_lg = bj.jit.call_by_name_owned(sym_raw_fix, rt, &[&n_lg])?;
    let lin_rep = check_scaling(
        "r9_codec_neg_sublinear_scan",
        1024,
        3,
        |n| if n == 1024 { &buf_sm } else { &buf_lg },
        |buf| -> Result<i64, String> {
            let out = bj
                .jit
                .call_by_name_owned(sym_scan, rt, &[buf])
                .map_err(|e| format!("{e:?}"))?;
            let val = out
                .as_ref(&rt.heap)
                .map_err(|e| format!("{e:?}"))?
                .as_int()
                .ok_or_else(|| "expected int".to_owned())?;
            rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
            assert!(val > 0, "linear scan neg sentinel {val}");
            Ok(black_box(val))
        },
    )?;
    for w in [buf_sm, buf_lg, n_sm, n_lg] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0, "linear scan neg leaked objects");
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded, got work={:.2}x",
        lin_rep.work_ratio
    );
    Ok(())
}
