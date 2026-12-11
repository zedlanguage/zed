#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/interval-sets-selfhost`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed self-hosted `IntervalSet` compiler & 3 backends and
//! pre-builds all fixtures strictly outside measured closures (`live_objects() == 0`):
//! 1. `O(1)` (`<= 1.5x`, `ExpectZero`) `.rodata` bitset (`K = 8 -> 64`) & 64-bit
//!    bitmask (`K = 2 -> 16`) membership lookup probes.
//! 2. `O(log K)` (`<= 2.0x`, `ExpectZero`) static `bsearch_flat` AND dynamic
//!    canonical `IntervalSet` (`is_contains_0b`) sparse lookup (`K = 32 -> 256`).
//! 3. Linear `O(K)` (`<= 9.0x`, `MustAllocate`) merge algebra (`.union` +
//!    `.intersect` + `.diff`), `O(V + E)` PE folding, AND 3-backend planning +
//!    emission (`x64` + `arm64` + `wasm`) across `K = 64 -> 512`.
//! 4. Negative controls proving `WorkLimitExceeded`, `UnexpectedAllocation`, and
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
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::Interner;
use zed_rt::{OwnedWord, RtContext};
use zed_span::FileId;
use zed_syntax::parse_module_with_mode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const PROBE_ITERS: usize = 256;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn detect_external_mode(src: &str) -> SyntaxMode {
    let mut i = Interner::new();
    let p = parse_module_with_mode(FileId(0), src, &mut i, SyntaxMode::DotAssign);
    if p.errors.is_empty() && !src.contains("\n    local ") && !src.contains("\n  local ") {
        SyntaxMode::DotAssign
    } else {
        SyntaxMode::Legacy
    }
}

fn compile_pair(
    tag: &str,
    src: &str,
    mode: SyntaxMode,
) -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let unit = compile_source_with_mode(tag, src, CompileConfig::default(), mode)?;
    assert!(
        !unit.has_errors(),
        "[{tag}] compile error:\n{}",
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
    Ok((unit, jit))
}

struct CompiledSelfhost {
    compiler_unit: CompiledUnit,
    compiler_jit: JitModule,
    backend_unit: CompiledUnit,
    backend_jit: JitModule,
}

impl CompiledSelfhost {
    fn compile() -> Result<Self, Box<dyn Error>> {
        let entry = repo_root().join("zed/compiler/interval_set.zed");
        let ext_mode = detect_external_mode(&fs::read_to_string(&entry)?);
        let ws = load_workspace_from_file(
            &entry,
            &PackageConfig {
                syntax_mode: ext_mode,
                ..PackageConfig::default()
            },
        )?;
        if ws.has_errors() {
            return Err(render_diagnostics(
                ws.diagnostics.as_slice(),
                &ws.sources,
                DiagFormat::Plain,
            )
            .into());
        }
        let linked = format!(
            "{}\n\nmain() -> int = is_self_check();\n",
            link_workspace_to_source(&ws)
        );
        let (compiler_unit, compiler_jit) =
            compile_pair("r9_is_selfhost_scaling_compiler", &linked, ws.syntax_mode)?;

        let x64 = fs::read_to_string(repo_root().join("zed/backend/x64/interval_set.zed"))?;
        let arm = fs::read_to_string(repo_root().join("zed/backend/arm64/interval_set.zed"))?;
        let wasm = fs::read_to_string(repo_root().join("zed/backend/wasm/interval_set.zed"))?;
        let glue = r#"
is_probe_emit_3backends(ivs: [int]) -> int = {
    x = x64_emit_is_bsearch_fn(ivs, false, -1);
    a = arm64_emit_is_bsearch_fn(ivs, false, -1);
    w = wasm_emit_is_bsearch_module(ivs, false, -1);
    x.len + a.len + w.len
};
main() -> int = x64_interval_set_self_check();
"#;
        let be_src = format!("{x64}\n\n{arm}\n\n{wasm}\n\n{glue}");
        let (backend_unit, backend_jit) = compile_pair(
            "r9_is_selfhost_scaling_backend",
            &be_src,
            SyntaxMode::DotAssign,
        )?;
        Ok(Self {
            compiler_unit,
            compiler_jit,
            backend_unit,
            backend_jit,
        })
    }

    fn resolve(&self, name: &str) -> Result<(&JitModule, zed_intern::SymId), Box<dyn Error>> {
        if let Some(sym) = self.backend_unit.interner.get(name)
            && self.backend_unit.residual().is_some_and(|r| {
                r.residual_module
                    .funcs
                    .iter_enumerated()
                    .any(|(_, f)| f.name == sym)
            })
        {
            return Ok((&self.backend_jit, sym));
        }
        if let Some(sym) = self.compiler_unit.interner.get(name) {
            return Ok((&self.compiler_jit, sym));
        }
        Err(format!("missing symbol `{name}`").into())
    }

    fn call_owned(
        &self,
        rt: &mut RtContext,
        name: &str,
        args: &[&OwnedWord],
    ) -> Result<OwnedWord, Box<dyn Error>> {
        let (jit, sym) = self.resolve(name)?;
        Ok(jit.call_by_name_owned(sym, rt, args)?)
    }

    fn check_sublin(
        &self,
        rt: &mut RtContext,
        spec: (&str, &str, usize, f64),
        pair_s: (&OwnedWord, &OwnedWord),
        pair_l: (&OwnedWord, &OwnedWord),
    ) -> BenchRes {
        let (label, fn_name, small_n, max_ratio) = spec;
        let (jit, sym) = self.resolve(fn_name)?;
        let rep = check_scaling(
            label,
            small_n,
            5,
            |n| if n == small_n { pair_s } else { pair_l },
            |(obj, key)| {
                let mut acc = 0_i64;
                for _ in 0..PROBE_ITERS {
                    let v = jit
                        .call_by_name_owned(sym, rt, &[obj, key])
                        .ok()
                        .and_then(|out| {
                            let iv = out.as_ref(&rt.heap).ok().and_then(|r| r.as_int());
                            let _ = rt.heap.release(out);
                            iv
                        })
                        .unwrap_or(0);
                    acc = acc.wrapping_add(v);
                }
                assert_eq!(acc, PROBE_ITERS as i64);
                black_box(acc)
            },
        )?;
        log_rep(&rep);
        rep.assert_work(WorkExpectation::Sublinear { max_ratio })?;
        rep.assert_bytes(BytesExpectation::ExpectZero)?;
        Ok(())
    }

    fn check_linear(
        &self,
        rt: &mut RtContext,
        label: &str,
        fn_name: &str,
        small: &[&OwnedWord],
        large: &[&OwnedWord],
    ) -> BenchRes {
        let (jit, sym) = self.resolve(fn_name)?;
        let rep = check_scaling(
            label,
            64,
            5,
            |n| if n == 64 { small } else { large },
            |args| {
                let v = jit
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
        "[r9_interval_sets_selfhost_scaling] {}: metric={:?} work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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
fn scaling_selfhost_rodata_bitset_and_bitmask64_o1_expect_zero() -> BenchRes {
    let sh = CompiledSelfhost::compile()?;
    let mut rt = RtContext::default();
    let rd_s = sh.call_owned(
        &mut rt,
        "is_bench_build_dense_bitset_plan",
        &[&OwnedWord::int(8)],
    )?;
    let rd_l = sh.call_owned(
        &mut rt,
        "is_bench_build_dense_bitset_plan",
        &[&OwnedWord::int(64)],
    )?;
    let (k_rs, k_rl) = (OwnedWord::int(7 * 32 + 5), OwnedWord::int(63 * 32 + 5));
    sh.check_sublin(
        &mut rt,
        (
            "r9_selfhost_rodata_bitset_o1_8_to_64",
            "is_probe_bitset_o1",
            8,
            1.5,
        ),
        (&rd_s, &k_rs),
        (&rd_l, &k_rl),
    )?;

    let bm_s = sh.call_owned(
        &mut rt,
        "is_bench_build_bitmask64_plan",
        &[&OwnedWord::int(2)],
    )?;
    let bm_l = sh.call_owned(
        &mut rt,
        "is_bench_build_bitmask64_plan",
        &[&OwnedWord::int(16)],
    )?;
    let (k_bs, k_bl) = (OwnedWord::int(4), OwnedWord::int(60));
    sh.check_sublin(
        &mut rt,
        (
            "r9_selfhost_bitmask64_o1_2_to_16",
            "is_probe_bitmask64_o1",
            2,
            1.5,
        ),
        (&bm_s, &k_bs),
        (&bm_l, &k_bl),
    )?;

    for w in [rd_s, rd_l, bm_s, bm_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_selfhost_static_and_dynamic_bsearch_ologk_expect_zero() -> BenchRes {
    let sh = CompiledSelfhost::compile()?;
    let mut rt = RtContext::default();
    let sp_s = sh.call_owned(
        &mut rt,
        "is_bench_build_sparse_plan",
        &[&OwnedWord::int(32)],
    )?;
    let sp_l = sh.call_owned(
        &mut rt,
        "is_bench_build_sparse_plan",
        &[&OwnedWord::int(256)],
    )?;
    let iv_s = sh.call_owned(&mut rt, "is_bench_build_sparse_ivs", &[&OwnedWord::int(32)])?;
    let iv_l = sh.call_owned(
        &mut rt,
        "is_bench_build_sparse_ivs",
        &[&OwnedWord::int(256)],
    )?;
    let (k_s, k_l) = (
        OwnedWord::int(31 * 100_000 + 2),
        OwnedWord::int(255 * 100_000 + 2),
    );
    sh.check_sublin(
        &mut rt,
        (
            "r9_selfhost_static_bsearch_ologk_32_to_256",
            "is_probe_static_bsearch_ologk",
            32,
            2.0,
        ),
        (&sp_s, &k_s),
        (&sp_l, &k_l),
    )?;
    sh.check_sublin(
        &mut rt,
        (
            "r9_selfhost_dyn_bsearch_ologk_32_to_256",
            "is_probe_dyn_bsearch_ologk",
            32,
            2.0,
        ),
        (&iv_s, &k_s),
        (&iv_l, &k_l),
    )?;
    for w in [sp_s, sp_l, iv_s, iv_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_selfhost_algebra_pe_fold_and_3backend_emit_linear() -> BenchRes {
    let sh = CompiledSelfhost::compile()?;
    let mut rt = RtContext::default();
    let a_s = sh.call_owned(
        &mut rt,
        "is_bench_build_shifted_ivs",
        &[&OwnedWord::int(64), &OwnedWord::int(0)],
    )?;
    let b_s = sh.call_owned(
        &mut rt,
        "is_bench_build_shifted_ivs",
        &[&OwnedWord::int(64), &OwnedWord::int(15)],
    )?;
    let a_l = sh.call_owned(
        &mut rt,
        "is_bench_build_shifted_ivs",
        &[&OwnedWord::int(512), &OwnedWord::int(0)],
    )?;
    let b_l = sh.call_owned(
        &mut rt,
        "is_bench_build_shifted_ivs",
        &[&OwnedWord::int(512), &OwnedWord::int(15)],
    )?;
    let g_s = sh.call_owned(&mut rt, "is_bench_build_pe_graph", &[&OwnedWord::int(64)])?;
    let g_l = sh.call_owned(&mut rt, "is_bench_build_pe_graph", &[&OwnedWord::int(512)])?;

    sh.check_linear(
        &mut rt,
        "r9_selfhost_algebra_linear_64_to_512",
        "is_probe_algebra_linear",
        &[&a_s, &b_s],
        &[&a_l, &b_l],
    )?;
    sh.check_linear(
        &mut rt,
        "r9_selfhost_pe_fold_linear_64_to_512",
        "is_probe_pe_fold_linear",
        &[&g_s],
        &[&g_l],
    )?;
    sh.check_linear(
        &mut rt,
        "r9_selfhost_emit_3backends_linear_64_to_512",
        "is_probe_emit_3backends",
        &[&a_s],
        &[&a_l],
    )?;
    for w in [a_s, b_s, a_l, b_l, g_s, g_l] {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

#[test]
fn scaling_selfhost_interval_set_negative_controls() -> BenchRes {
    let quad = check_scaling(
        "r9_selfhost_is_neg_quad",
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
        "r9_selfhost_is_neg_alloc",
        32,
        3,
        |n| n,
        |n| {
            let buf: Vec<u64> = (0..n).map(|i| i as u64).collect();
            black_box(buf.len())
        },
    )?;
    assert!(matches!(
        rep_alloc.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));

    let rep_lin = check_scaling_fresh(
        "r9_selfhost_is_neg_sublin",
        256,
        3,
        |n| (0..n).map(|i| (i as i64) * 10).collect::<Vec<_>>(),
        |v| {
            let mut sum = 0_i64;
            for &x in &v {
                sum = sum.wrapping_add(x);
            }
            black_box(sum)
        },
    )?;
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
