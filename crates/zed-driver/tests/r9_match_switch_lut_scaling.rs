//! Pinned hardware-PMU `1x -> 8x` scaling suite for `R9-04b/match-switch-lut-rust`
//! (`ZED_BENCH_REQUIRE_PMU=1 --profile bench-test -- --test-threads=1`).
//!
//! Pre-compiles all JIT modules outside measured closures (`live_objects() == 0`)
//! and proves:
//! 1. Dense constant UTF-8 string `.rodata` LUT (`16 -> 128` arms, last arm): `O(1)` (`<= 1.5x`);
//! 2. Dense constant scalar `.rodata` LUT (`16 -> 128` arms, last arm): `O(1)` (`<= 1.5x`, `0 -> 0 B` `ExpectZero`);
//! 3. Dense non-constant `br_table` jump table (`16 -> 128` arms, last arm): `O(1)` (`<= 1.5x`, `0 -> 0 B` `ExpectZero`);
//! 4. Sparse balanced `O(log K)` binary search (`16 -> 128`, `k = i * 100_000`, last arm): `O(log K)` (`<= 2.0x`, `0 -> 0 B` `ExpectZero`);
//! 5. Negative controls proving linear `O(N)` fails `O(1)`/`O(log K)` (`SublinearLimitExceeded`)
//!    and allocating UTF-8 string LUT fails `ExpectZero` (`UnexpectedAllocation`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fmt::Write as _;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, ScalingReport, WorkExpectation, black_box,
    check_scaling,
};
use zed_codegen::{JitConfig, JitModule, OptLevel, dump_module_clif};
use zed_driver::{CompileConfig, compile_source};
use zed_rt::{OwnedWord, RtContext};
use zed_zir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;
const LUT_LOAD: &str = "load.i64 notrap aligned readonly";
const CALL_ITERS: usize = 256;
const STR_ITERS: usize = 64;

struct CompiledDispatch {
    jit: JitModule,
    fid: FuncId,
    last_key: OwnedWord,
    extra_arg: Option<OwnedWord>,
    expected_i64: i64,
}

fn compile_dispatch(
    src: &str,
    last_key: i64,
    extra_arg: Option<i64>,
    expected_i64: i64,
    expect_lut: bool,
    expect_br_table: bool,
) -> Result<CompiledDispatch, Box<dyn Error>> {
    let compiled = compile_source("lut_bench.zed", src, CompileConfig::default())?;
    assert!(
        !compiled.has_errors(),
        "compile errors: {}",
        compiled.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let res = compiled.residual().ok_or("missing residual ZIR")?;
    let clif = dump_module_clif(
        &res.residual_module,
        &res.residual_rc_plan,
        compiled.atoms,
        OptLevel::Speed,
        true,
    )?;
    assert_eq!(clif.contains(LUT_LOAD), expect_lut, "LUT mismatch:\n{clif}");
    assert_eq!(
        clif.contains("br_table"),
        expect_br_table,
        "br_table mismatch:\n{clif}"
    );
    let cfg = JitConfig {
        atoms: compiled.atoms,
        ..Default::default()
    };
    let jit = JitModule::compile(&res.residual_module, &res.residual_rc_plan, cfg)?;
    let fid = res.residual_module.entry.ok_or("missing entry")?;
    Ok(CompiledDispatch {
        jit,
        fid,
        last_key: OwnedWord::int(last_key),
        extra_arg: extra_arg.map(OwnedWord::int),
        expected_i64,
    })
}

fn log_rep(rep: &ScalingReport) {
    eprintln!(
        "[r9_match_switch_lut_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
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

fn gen_str_lut_src(n: usize) -> String {
    let mut s = String::from("main(k: int) -> Utf8String = match k {\n");
    for i in 0..n {
        let _ = writeln!(s, "    {i} -> \"item_{i:03}\",");
    }
    s.push_str("    _ -> \"miss\",\n};\n");
    s
}

fn gen_scalar_lut_src(n: usize) -> String {
    let mut s = String::from("main(k: int) -> int = match k {\n");
    for i in 0..n {
        let _ = writeln!(s, "    {i} -> {},", i * 7 + 3);
    }
    s.push_str("    _ -> -1,\n};\n");
    s
}

fn gen_br_table_src(n: usize) -> String {
    let mut s = String::from("main(k: int, y: int) -> int = match k {\n");
    for i in 0..n {
        let _ = writeln!(s, "    {i} -> y + {},", i * 3 + 1);
    }
    s.push_str("    _ -> y - 1,\n};\n");
    s
}

fn gen_sparse_bsearch_src(n: usize) -> String {
    let mut s = String::from("main(k: int) -> int = match k {\n");
    for i in 0..n {
        let _ = writeln!(s, "    {} -> {},", (i as i64) * 100_000, i * 5 + 2);
    }
    s.push_str("    _ -> -1,\n};\n");
    s
}

fn gen_linear_neg_ctrl_src(n: usize) -> String {
    format!(
        "main(k: int) -> int = loop {{ initial i = 0; initial .acc = 0; while i < {n}; i' = i + 1; acc' = acc + (if i == k {{ i * 7 + 3 }} else {{ 0 }}); }}.acc;\n"
    )
}

fn run_i64_dispatch_loop(cd: &CompiledDispatch, rt: &mut RtContext) -> i64 {
    let mut acc = 0i64;
    for _ in 0..CALL_ITERS {
        let out = match &cd.extra_arg {
            Some(ex) => cd.jit.call_func_owned(cd.fid, rt, &[&cd.last_key, ex]),
            None => cd.jit.call_func_owned(cd.fid, rt, &[&cd.last_key]),
        };
        let v = out
            .ok()
            .and_then(|w| w.as_ref(&rt.heap).ok().and_then(|r| r.as_int()))
            .unwrap_or(-999);
        acc = acc.wrapping_add(v);
    }
    assert_eq!(acc, cd.expected_i64.wrapping_mul(CALL_ITERS as i64));
    assert_eq!(rt.heap.live_objects(), 0);
    black_box(acc)
}

fn verify_str_dispatch_once(cd: &CompiledDispatch, want: &str) -> BenchRes {
    let mut rt = RtContext::default();
    let w = cd.jit.call_func_owned(cd.fid, &mut rt, &[&cd.last_key])?;
    assert_eq!(rt.heap.inspect_rope_to_string(w.as_ref(&rt.heap)?)?, want);
    rt.heap.release(w)?;
    assert_eq!(rt.heap.live_objects(), 0);
    Ok(())
}

fn bench_utf8_str_lut() -> BenchRes {
    let str_small = compile_dispatch(&gen_str_lut_src(16), 15, None, 8, true, false)?;
    let str_large = compile_dispatch(&gen_str_lut_src(128), 127, None, 8, true, false)?;
    verify_str_dispatch_once(&str_small, "item_015")?;
    verify_str_dispatch_once(&str_large, "item_127")?;
    let mut rt_str = RtContext::default();
    let rep_str = check_scaling(
        "r9_match_utf8_str_rodata_lut_o1_16_to_128",
        16,
        8,
        |n| if n == 16 { &str_small } else { &str_large },
        |cd| {
            let mut ok_calls = 0usize;
            for _ in 0..STR_ITERS {
                if let Ok(w) = cd.jit.call_func_owned(cd.fid, &mut rt_str, &[&cd.last_key]) {
                    ok_calls += 1;
                    let _ = rt_str.heap.release(w);
                }
            }
            assert_eq!(ok_calls, STR_ITERS);
            assert_eq!(rt_str.heap.live_objects(), 0);
            black_box(ok_calls)
        },
    )?;
    log_rep(&rep_str);
    rep_str.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    rep_str.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(matches!(
        rep_str.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}

fn bench_i64_dispatch(
    name: &'static str,
    small: CompiledDispatch,
    large: CompiledDispatch,
    expect: WorkExpectation,
) -> BenchRes {
    let mut rt = RtContext::default();
    let rep = check_scaling(
        name,
        16,
        8,
        |n| if n == 16 { &small } else { &large },
        |cd| run_i64_dispatch_loop(cd, &mut rt),
    )?;
    log_rep(&rep);
    rep.assert_work(expect)?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

fn bench_linear_neg_ctrl() -> BenchRes {
    let lin_small = compile_dispatch(
        &gen_linear_neg_ctrl_src(16),
        15,
        None,
        15 * 7 + 3,
        false,
        false,
    )?;
    let lin_large = compile_dispatch(
        &gen_linear_neg_ctrl_src(128),
        127,
        None,
        127 * 7 + 3,
        false,
        false,
    )?;
    let mut rt_lin = RtContext::default();
    let rep_lin = check_scaling(
        "r9_match_neg_ctrl_linear_scan_16_to_128",
        16,
        8,
        |n| if n == 16 { &lin_small } else { &lin_large },
        |cd| run_i64_dispatch_loop(cd, &mut rt_lin),
    )?;
    log_rep(&rep_lin);
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    assert!(matches!(
        rep_lin.assert_work(WorkExpectation::Sublinear { max_ratio: 2.0 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}

#[test]
fn r9_match_switch_lut_and_dispatch_pmu_scaling() -> BenchRes {
    bench_utf8_str_lut()?;
    bench_i64_dispatch(
        "r9_match_scalar_rodata_lut_o1_16_to_128",
        compile_dispatch(&gen_scalar_lut_src(16), 15, None, 15 * 7 + 3, true, false)?,
        compile_dispatch(
            &gen_scalar_lut_src(128),
            127,
            None,
            127 * 7 + 3,
            true,
            false,
        )?,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
    )?;
    bench_i64_dispatch(
        "r9_match_nonconst_br_table_o1_16_to_128",
        compile_dispatch(
            &gen_br_table_src(16),
            15,
            Some(10),
            10 + 15 * 3 + 1,
            false,
            true,
        )?,
        compile_dispatch(
            &gen_br_table_src(128),
            127,
            Some(10),
            10 + 127 * 3 + 1,
            false,
            true,
        )?,
        WorkExpectation::Sublinear { max_ratio: 1.5 },
    )?;
    bench_i64_dispatch(
        "r9_match_sparse_binary_search_ologk_16_to_128",
        compile_dispatch(
            &gen_sparse_bsearch_src(16),
            15 * 100_000,
            None,
            15 * 5 + 2,
            false,
            false,
        )?,
        compile_dispatch(
            &gen_sparse_bsearch_src(128),
            127 * 100_000,
            None,
            127 * 5 + 2,
            false,
            false,
        )?,
        WorkExpectation::Sublinear { max_ratio: 2.0 },
    )?;
    bench_linear_neg_ctrl()
}
