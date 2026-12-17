//! Wave O32c: 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host RPATHs, `0` debug bytes,
//! `live_objects() == 0`), inline `Len` + single-tail `PVecRoot` `ArrayGet` + fast RC
//! verification, and Core-0 hardware-PMU `1x -> 8x` scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AotConfig, AotOutputMode, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, LinkConfig, OptLevel,
    emit_module_object, link_executable,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    CompileConfig, CompiledUnit, DiagFormat, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel,
    OracleConfig, compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const WAVE_O32C_SRC: &str = r#"
struct Header { name: Utf8String, val: Utf8String, flags: int }

scan_headers(hdrs: [Header], raw: Bytes, n: int) -> int {
    sl = raw.slice(1, raw.len - 1);
    len_sum = hdrs.len + raw.len + sl.len;
    acc = loop i {
        initial .s = len_sum;
        while i < n;
        idx = bitAnd(i, 7);
        h = hdrs[idx] else #outOfBounds -> Header(name: "", val: "", flags: 0);
        s' = bitAnd(s + h.flags + h.name.len + h.val.len, 1073741823);
    }.s;
    oob = hdrs[99] else #outOfBounds -> Header(name: "x", val: "y", flags: 3);
    acc + oob.flags
}

run_o32c(n: int) -> int {
    hdrs: [Header] = [
        Header(name: "Host", val: "zed.local", flags: 1),
        Header(name: "Accept", val: "text/plain", flags: 2),
        Header(name: "User-Agent", val: "bench/1", flags: 3),
        Header(name: "Connection", val: "keep-alive", flags: 4),
        Header(name: "X-Trace", val: "abcd1234", flags: 5),
        Header(name: "Content-Type", val: "application/json", flags: 6),
        Header(name: "Cache-Control", val: "no-cache", flags: 7),
        Header(name: "Accept-Encoding", val: "gzip", flags: 8),
    ];
    raw = Bytes(71, 69, 84, 32, 47, 112, 108, 97, 105, 110, 116, 101, 120, 116, 13, 10);
    nums: [int] = [1, 2, 3, 4];
    scan_headers(hdrs, raw, n) + nums.len
}

main() -> int = run_o32c(64);
"#;

fn compile_unit(src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "wave_o32c.zed",
        src,
        CompileConfig::at(MiddleEndLevel::Release),
        DotAssign,
    )?;
    if cu.has_errors() {
        return Err(cu.render_diagnostics(DiagFormat::Plain).into());
    }
    Ok(cu)
}

fn find_func(cu: &CompiledUnit, name: &str) -> Result<zed_zir::FuncId, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    res.residual_module
        .funcs
        .iter_enumerated()
        .find(|(_, f)| cu.interner.resolve(f.name) == Some(name))
        .map(|(id, _)| id)
        .ok_or_else(|| format!("missing func {name}").into())
}

#[test]
fn wave_o32c_four_way_parity_inline_len_pvec_get_and_tiny_elf() -> TestRes {
    let rep = verify_differential_with_mode(
        "wave_o32c_parity",
        WAVE_O32C_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_unit(WAVE_O32C_SRC)?;
    let res = unit.residual().ok_or("missing residual")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let main_fid = find_func(&unit, "main")?;
    let out = jit.call_func_owned(main_fid, &mut ctx, &[])?;
    let jit_val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "Perceus RC leak detected");
    assert_eq!(rep.kernel_canonical, format!("int:{jit_val}"));

    let out_dir = std::env::temp_dir().join("zed_wave_o32c_aot_parity");
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("wave_o32c_bin");
    let cfg = AotConfig {
        opt_level: OptLevel::Speed,
        atoms: unit.atoms,
        output_mode: AotOutputMode::PrintResult,
        ..AotConfig::default()
    };
    let obj = emit_module_object(
        &res.residual_module,
        &res.residual_rc_plan,
        None,
        None,
        &cfg,
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    link_executable(&obj, &link_cfg)?;
    let bytes = fs::read(&exe_path)?;
    assert!(
        (bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
        "stripped ELF {} > 1 MB",
        bytes.len()
    );
    let elf = inspect_elf64(&bytes)?;
    assert_eq!(elf.debug_bytes, 0, "stripped ELF leaked debug bytes");
    assert!(
        extract_elf_rpaths(&bytes)?.is_empty(),
        "stripped ELF leaked host RPATHs"
    );
    for sym in &elf.defined {
        for denied in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !sym.name.contains(denied),
                "leaked compiler symbol `{}` matching `{denied}`",
                sym.name
            );
        }
    }
    let run_out = Command::new(&exe_path).output()?;
    assert!(run_out.status.success());
    let stdout = String::from_utf8(run_out.stdout)?.trim().to_string();
    assert_eq!(stdout, format!("int:{jit_val}"));
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn wave_o32c_pmu_scaling_linear_pvec_scan_with_negative_controls() -> TestRes {
    let cu = compile_unit(WAVE_O32C_SRC)?;
    let res = cu.residual().ok_or("missing residual")?;
    let run_fid = find_func(&cu, "run_o32c")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?;

    let mut warm_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let wa = OwnedWord::int(64);
    let w1 = jit.call_func_owned(run_fid, &mut warm_ctx, &[&wa])?;
    warm_ctx.heap.release(w1)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep = check_scaling(
        "wave_o32c_pvec_single_tail_and_inline_len",
        1_024,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(run_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(rep.assert_bytes(BytesExpectation::ExpectZero).is_err());

    let quad = check_scaling(
        "wave_o32c_neg_quadratic",
        64,
        3,
        |n| n,
        |&n| {
            let mut s = 0u64;
            for i in 0..black_box(n) {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s)
        },
    );
    assert!(quad.is_err(), "quadratic work must fail linear scaling");
    Ok(())
}
