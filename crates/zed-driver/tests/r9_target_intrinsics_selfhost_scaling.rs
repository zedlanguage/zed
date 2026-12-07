#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/target-intrinsics-selfhost`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed self-hosted `@intrinsic` compiler & 3 binary backends
//! and pre-builds all fixtures strictly outside measured closures (`live_objects() == 0`):
//! 1. `O(1)` (`<= 1.5x`, `ExpectZero` `0 -> 0 B`): zero-allocation ISA tier selection
//!    (`ti_probe_tier_select_o1`) AND intrinsic lowering probe (`ti_probe_lowering_o1`).
//! 2. Linear `O(T * (V + E))` (`<= 9.0x`, `MustAllocate`): multi-tier RVSDG
//!    specialization + fallback tree-shaking (`16 -> 128` functions) AND 3-backend
//!    binary intrinsic emission (`x64` + `arm64` + `wasm`, `32 -> 256` ops).
//! 3. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
//!    `SublinearLimitExceeded` all fail loudly.

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, compile_source,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_rt::{OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const PROBE_ITERS: usize = 256;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn build_harness_src() -> Result<String, Box<dyn Error>> {
    let entry = repo_root().join("zed/compiler/intrinsics.zed");
    let ws = load_workspace_from_file(&entry, &PackageConfig::default())?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let x64 = fs::read_to_string(repo_root().join("zed/backend/x64/intrinsics.zed"))?;
    let arm = fs::read_to_string(repo_root().join("zed/backend/arm64/intrinsics.zed"))?;
    let wasm = fs::read_to_string(repo_root().join("zed/backend/wasm/intrinsics.zed"))?;
    let glue = r#"
ti_bench_build_ids(n: int) -> [int] =
    loop i {
        while i < n;
        initial out: [int] = [];
        local m = i mod 8;
        local id = if m == 0 { 0 } else if m == 1 { 1 } else if m == 2 { 2 }
            else if m == 3 { 5 } else if m == 4 { 7 } else if m == 5 { 8 }
            else if m == 6 { 18 } else { 24 };
        out' = out.push(id);
    }.out;

ti_probe_emit_3backends(ids: [int]) -> int =
    x64_ti_emit_batch(ids, 16383)
        + arm64_ti_emit_batch(ids, 1032192)
        + wasm_ti_emit_batch(ids, 1048576);

main() -> int = ti_self_check();
"#;
    Ok(format!("{linked}\n\n{x64}\n\n{arm}\n\n{wasm}\n\n{glue}"))
}

struct CompiledSelfhost {
    unit: CompiledUnit,
    jit: JitModule,
}

impl CompiledSelfhost {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let src = build_harness_src()?;
        let unit = compile_source("r9_ti_selfhost_scaling", &src, CompileConfig::default())?;
        assert!(
            !unit.has_errors(),
            "compile error:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        );
        let res = unit.residual().ok_or("missing residual ZIR")?;
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                opt_level: OptLevel::Speed,
                atoms: unit.atoms,
                ..JitConfig::default()
            },
        )?;
        Ok(Self { unit, jit })
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing symbol `{name}`"))?;
        Ok(self.jit.call_by_name_owned(sym, rt, args)?)
    }

    fn check_o1(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small: &[&OwnedWord],
        large: &[&OwnedWord],
    ) -> BenchRes {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
        let rep = check_scaling(
            label,
            16,
            5,
            |n| if n == 16 { small } else { large },
            |args| {
                let mut acc = 0_i64;
                for _ in 0..PROBE_ITERS {
                    let v = self
                        .jit
                        .call_by_name_owned(sym, rt, args)
                        .ok()
                        .and_then(|out| {
                            let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                            let _ = rt.heap.release(out);
                            iv
                        })
                        .unwrap_or(-1);
                    acc = acc.wrapping_add(v);
                }
                assert!(acc >= PROBE_ITERS as i64);
                black_box(acc)
            },
        )?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        Ok(())
    }

    fn check_linear(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small_n: usize,
        small: &[&OwnedWord],
        large: &[&OwnedWord],
    ) -> BenchRes {
        let sym = self
            .unit
            .interner
            .get(fn_name)
            .ok_or_else(|| format!("missing symbol `{fn_name}`"))?;
        let rep = check_scaling(
            label,
            small_n,
            5,
            |n| if n == small_n { small } else { large },
            |args| {
                let v = self
                    .jit
                    .call_by_name_owned(sym, rt, args)
                    .ok()
                    .and_then(|out| {
                        let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                        let _ = rt.heap.release(out);
                        iv
                    })
                    .unwrap_or(-1);
                assert!(v > 0);
                black_box(v)
            },
        )?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
        assert!(
            !rep.above_preferred && rep.work_ratio <= 9.0,
            "{label} work exceeded 9.0x: {:.2}x",
            rep.work_ratio
        );
        assert!(
            rep.bytes_ratio.is_some_and(|r| r <= 9.0),
            "{label} bytes exceeded 9.0x: {:?}",
            rep.bytes_ratio
        );
        Ok(())
    }
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_target_intrinsics_selfhost_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

#[test]
fn scaling_selfhost_tier_select_and_lowering_o1_expect_zero() -> BenchRes {
    let sh = CompiledSelfhost::compile()?;
    let mut rt = RtContext::default();
    let (h_s, h_l) = (OwnedWord::int(1023), OwnedWord::int(1023 | 16_777_216));
    let (r0, r1, r2) = (
        OwnedWord::int(1),
        OwnedWord::int(1023),
        OwnedWord::int(16383),
    );
    sh.check_o1(
        &mut rt,
        "r9_selfhost_ti_tier_select_o1",
        "ti_probe_tier_select_o1",
        &[&h_s, &r0, &r1, &r2],
        &[&h_l, &r0, &r1, &r2],
    )?;
    let (arch, id_fma, m_v4) = (OwnedWord::int(0), OwnedWord::int(8), OwnedWord::int(16383));
    sh.check_o1(
        &mut rt,
        "r9_selfhost_ti_lowering_o1",
        "ti_probe_lowering_o1",
        &[&arch, &h_s, &id_fma],
        &[&arch, &m_v4, &id_fma],
    )?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_selfhost_multi_tier_stage_and_3backend_emit_linear() -> BenchRes {
    let sh = CompiledSelfhost::compile()?;
    let mut rt = RtContext::default();
    let m_s = sh.call_owned(&mut rt, "ti_bench_build_stage_mod", &[&OwnedWord::int(16)])?;
    let m_l = sh.call_owned(&mut rt, "ti_bench_build_stage_mod", &[&OwnedWord::int(128)])?;
    sh.check_linear(
        &mut rt,
        "r9_selfhost_ti_stage_linear_16_to_128",
        "ti_probe_stage_linear",
        16,
        &[&m_s],
        &[&m_l],
    )?;

    let ids_s = sh.call_owned(&mut rt, "ti_bench_build_ids", &[&OwnedWord::int(32)])?;
    let ids_l = sh.call_owned(&mut rt, "ti_bench_build_ids", &[&OwnedWord::int(256)])?;
    sh.check_linear(
        &mut rt,
        "r9_selfhost_ti_emit_3backends_linear_32_to_256",
        "ti_probe_emit_3backends",
        32,
        &[&ids_s],
        &[&ids_l],
    )?;

    for w in [m_s, m_l, ids_s, ids_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_selfhost_target_intrinsics_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r9_selfhost_ti_neg_quad",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i * 31 + j) as u64);
                }
            }
            black_box(acc)
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let rep_alloc = check_scaling_fresh(
        "r9_selfhost_ti_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling(
        "r9_selfhost_ti_neg_lin_sublin",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..n {
                s = s.wrapping_add((i ^ 0x55) as u64);
            }
            black_box(s)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
