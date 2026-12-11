#![forbid(unsafe_code)]
//! Pinned hardware-PMU `1x -> 8x` scaling verification for `zed/backend/wasm_full/`
//! (`ZED_BENCH_REQUIRE_PMU=1 cargo test --profile bench-test --all-features -p zed-driver --test r9_wasm_full_scaling -- --test-threads=1`).
//!
//! Pre-compiles the pure-Zed `wasm_full` `JitModule` once outside all measured closures so
//! hardware PMU retired-instruction and heap-byte ratios measure strictly runtime execution:
//! 1. `r9_wasm_full_lower_zir_linear`: `O(N)` Low-ZIR module lowering (`256 -> 2_048` ops,
//!    `MustAllocate`, `<= 9.0x` preferred / `< 10.5x` hard cap work & bytes, `live_objects == 0`).
//! 2. `r9_wasm_full_wasmgc_emit_linear`: `O(N)` WasmGC struct emission (`256 -> 2_048`,
//!    `MustAllocate`, `<= 9.0x` preferred work & bytes, `live_objects == 0`).
//! 3. `r9_wasm_full_leb128_stream_linear`: `O(N)` signed LEB128 stream encoding (`512 -> 4_096`,
//!    `MustAllocate`, `<= 9.0x` preferred work & bytes, `live_objects == 0`).
//! 4. `r9_wasm_full_opcode_lookup_o1`: `O(1)` opcode/valtype metadata table lookup
//!    (`1_024 -> 8_192`, `<= 1.5x` work, **`0 -> 0 B` `BytesExpectation::ExpectZero`**).
//! 5. Explicit `black_box` negative controls proving quadratic `O(n^2)` work and `ExpectZero`
//!    allocations fail closed loudly.

use std::error::Error;
use std::path::Path;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, PackageConfig, SyntaxMode, compile_source_with_mode,
    link_workspace_to_source, load_workspace_from_file, render_diagnostics,
};
use zed_intern::SymId;
use zed_rt::{OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

fn build_precompiled_wasm_full_jit() -> Result<(CompiledUnit, JitModule), Box<dyn Error>> {
    let entry = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join("zed/backend/wasm_full/facade.zed");
    let cfg = PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    let linked = link_workspace_to_source(&ws);
    let full = format!("{linked}\n\nmain() -> int = wf_all_self_checks();\n");
    let unit = compile_source_with_mode(
        "wasm_full_scaling.zed",
        &full,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    if unit.has_errors() {
        return Err(format!(
            "scaling compile failed:\n{}",
            unit.render_diagnostics(DiagFormat::Plain)
        )
        .into());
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
    Ok((unit, jit))
}

fn assert_linear_alloc(rep: &ScalingReport) -> TestRes {
    let cap = PREFERRED_RATIO;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    if rep.work_ratio > cap {
        return Err(format!(
            "{}: work ratio {:.2}x > {cap:.2}x",
            rep.name, rep.work_ratio
        )
        .into());
    }
    let br = rep
        .bytes_ratio
        .ok_or_else(|| format!("{}: missing bytes ratio", rep.name))?;
    if br > cap {
        return Err(format!("{}: bytes ratio {:.2}x > {cap:.2}x", rep.name, br).into());
    }
    eprintln!(
        "r9_wasm_full_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={:.2}x ({} -> {} B)",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        br,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

fn call_vec_entry(jit: &JitModule, sym: SymId, n: usize, mut ctx: RtContext) -> u64 {
    let n_i64 = i64::try_from(n);
    assert!(n_i64.is_ok(), "n overflow");
    let arg_res = OwnedWord::from_scalar(Word::int(n_i64.unwrap_or(0)));
    assert!(arg_res.is_ok(), "scalar arg creation failed");
    let tag = if let Ok(arg) = arg_res {
        let out_res = jit.call_by_name_owned(sym, &mut ctx, &[&arg]);
        assert!(out_res.is_ok(), "JIT wasm_full scaling call failed");
        let t = if let Ok(out) = out_res {
            let raw = out.as_raw_word();
            assert!(raw.is_heap_ptr(), "expected emitted byte-array heap result");
            let tag = raw.tag();
            assert!(ctx.heap.release(out).is_ok(), "output release failed");
            tag
        } else {
            0
        };
        assert!(ctx.heap.release(arg).is_ok(), "arg release failed");
        t
    } else {
        0
    };
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak during scaling");
    black_box(tag)
}

fn run_linear_benches(unit: &CompiledUnit, jit: &JitModule) -> TestRes {
    let lower_sym = unit
        .interner
        .get("wf_bench_lower_zir")
        .ok_or("missing wf_bench_lower_zir")?;
    let gc_sym = unit
        .interner
        .get("wf_bench_wasmgc_structs")
        .ok_or("missing wf_bench_wasmgc_structs")?;
    let leb_sym = unit
        .interner
        .get("wf_bench_leb128_stream")
        .ok_or("missing wf_bench_leb128_stream")?;

    let rep_lower = check_scaling_fresh(
        "r9_wasm_full_lower_zir_linear",
        256,
        5,
        |n| (n, RtContext::default()),
        |(n, ctx)| call_vec_entry(jit, lower_sym, n, ctx),
    )?;
    assert_linear_alloc(&rep_lower)?;

    let rep_gc = check_scaling_fresh(
        "r9_wasm_full_wasmgc_emit_linear",
        256,
        5,
        |n| (n, RtContext::default()),
        |(n, ctx)| call_vec_entry(jit, gc_sym, n, ctx),
    )?;
    assert_linear_alloc(&rep_gc)?;

    let rep_leb = check_scaling_fresh(
        "r9_wasm_full_leb128_stream_linear",
        512,
        5,
        |n| (n, RtContext::default()),
        |(n, ctx)| call_vec_entry(jit, leb_sym, n, ctx),
    )?;
    assert_linear_alloc(&rep_leb)
}

fn run_o1_lookup_bench(unit: &CompiledUnit, jit: &JitModule) -> TestRes {
    let o1_sym = unit
        .interner
        .get("wf_bench_o1_lookup")
        .ok_or("missing wf_bench_o1_lookup")?;

    let rep = check_scaling_fresh(
        "r9_wasm_full_opcode_lookup_o1",
        1024,
        5,
        |n| (n, RtContext::default()),
        |(n, mut ctx)| {
            let mut acc = 0_u64;
            let base = i64::try_from(n).unwrap_or(0);
            for k in 0..64_i64 {
                let arg_res = OwnedWord::from_scalar(Word::int(base + k));
                assert!(arg_res.is_ok(), "scalar arg failed");
                if let Ok(arg) = arg_res {
                    let out_res = jit.call_by_name_owned(o1_sym, &mut ctx, &[&arg]);
                    assert!(out_res.is_ok(), "O(1) opcode lookup call failed");
                    if let Ok(out) = out_res {
                        acc = acc.wrapping_add(out.as_raw_word().payload());
                        assert!(ctx.heap.release(out).is_ok(), "out release failed");
                    }
                    assert!(ctx.heap.release(arg).is_ok(), "arg release failed");
                }
            }
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(acc)
        },
    )?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "r9_wasm_full_scaling[{}]: metric={:?} work={:.2}x ({} -> {}) bytes={} -> {} B",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_small,
        rep.bytes_large
    );
    Ok(())
}

fn run_negative_controls() -> TestRes {
    let quad_err = check_scaling(
        "r9_wasm_full_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0_u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i as u64).wrapping_mul(j as u64)));
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_err, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic control, got {quad_err:?}"
    );

    let alloc = check_scaling(
        "r9_wasm_full_neg_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u8> = vec![0x61; n];
            black_box(v.len())
        },
    )?;
    let bytes_err = alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(bytes_err, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {bytes_err:?}"
    );

    let lin_rep = check_scaling(
        "r9_wasm_full_neg_sublinear",
        512,
        5,
        |n| n,
        |&n| {
            let mut acc = 1_u64;
            for i in 0..n {
                acc = acc
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add(black_box(i as u64) | 1);
            }
            black_box(acc)
        },
    )?;
    assert!(
        matches!(
            lin_rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
            Err(BenchError::SublinearLimitExceeded { .. })
        ),
        "expected SublinearLimitExceeded on linear control"
    );
    Ok(())
}

#[test]
fn r9_wasm_full_pmu_scaling_and_negative_controls() -> TestRes {
    let (unit, jit) = build_precompiled_wasm_full_jit()?;
    run_linear_benches(&unit, &jit)?;
    run_o1_lookup_bench(&unit, &jit)?;
    run_negative_controls()
}
