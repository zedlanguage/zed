//! Wave O32: 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `live_objects() == 0`), selfhost
//! lockstep checks, and hardware-PMU `1x -> 8x` scaling + negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;
use std::process::Command;

use zed_benchkit::{BytesExpectation, CountingAllocator, WorkExpectation, check_scaling};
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

fn compile_unit(src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "wave_o32.zed",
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
fn wave_o32_four_way_parity_bitwise_shift_and_record_loops() -> TestRes {
    let src = r#"
struct Span { off: int, len: int }

step_bits(buf: [int], sp: Span, acc: int) -> int {
    loop i {
        initial .h = acc;
        initial .cur = sp;
        while i < cur.len;
        b = buf[cur.off + i] else #outOfBounds -> 0;
        lo = bitAnd(b, 255);
        hi = shl(bitOr(lo, 1), 3);
        mix = bitXor(shr(hi, 1), lo);
        cur' = cur with { off = cur.off };
        h' = bitAnd(h + mix, 1073741823);
    }.h
}

main() -> int {
    buf = loop i {
        initial .v: [int] = [];
        while i < 32;
        v' = v.push(bitAnd(i * 17 + 5, 255));
    }.v;
    sp = Span(off: 0, len: buf.len);
    s1 = step_bits(buf, sp, 7);
    big_ok = shl(1, 63) > 0;
    s1 + (if big_ok then 1 else 0)
}
"#;
    let rep =
        verify_differential_with_mode("wave_o32_parity", src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_unit(src)?;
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

    let out_dir = std::env::temp_dir().join("zed_wave_o32_aot_parity");
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("wave_o32_bin");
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
fn wave_o32_pmu_scaling_zero_alloc_and_linear_alloc_with_neg_controls() -> TestRes {
    let src = r#"
bit_loop(n: int) -> int {
    loop i {
        initial .acc = 0;
        while i < n;
        x = bitAnd(i * 31 + 7, 255);
        y = bitXor(shl(x, 4), shr(x, 2));
        acc' = bitAnd(acc + y, 1073741823);
    }.acc
}

alloc_loop(n: int) -> int {
    arr = loop i {
        initial .v: [int] = [];
        while i < n;
        v' = v.push(bitAnd(i, 255));
    }.v;
    arr.len
}

main() -> int = bit_loop(16) + alloc_loop(16);
"#;
    let cu = compile_unit(src)?;
    let res = cu.residual().ok_or("missing residual")?;
    let bit_fid = find_func(&cu, "bit_loop")?;
    let alloc_fid = find_func(&cu, "alloc_loop")?;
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
    let w1 = jit.call_func_owned(bit_fid, &mut warm_ctx, &[&wa])?;
    warm_ctx.heap.release(w1)?;
    let w2 = jit.call_func_owned(alloc_fid, &mut warm_ctx, &[&wa])?;
    warm_ctx.heap.release(w2)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep_zero = check_scaling(
        "wave_o32_bit_shift_zero_alloc",
        4_096,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(bit_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_zero.assert_bytes(BytesExpectation::ExpectZero)?;
    rep_zero.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep_zero
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err()
    );

    let rep_alloc = check_scaling(
        "wave_o32_push_linear_alloc",
        2_048,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(alloc_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_alloc.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_alloc.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(
        rep_alloc
            .assert_bytes(BytesExpectation::ExpectZero)
            .is_err()
    );

    // Negative control: quadratic work must fail linear scaling check.
    let quad = check_scaling(
        "wave_o32_neg_quadratic",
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

#[test]
fn wave_o32_selfhost_mirrors_present_with_headers() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (rel, header) in [
        (
            "zed/selfhost/codegen/ssa_flat_mut.zed",
            "Mirrors: crates/zed-codegen/src/ssa_flat_mut.rs",
        ),
        (
            "zed/selfhost/codegen/ssa_prim_boxed.zed",
            "Mirrors: crates/zed-codegen/src/ssa_prim_boxed.rs",
        ),
        (
            "zed/selfhost/codegen/rt_arith_fast.zed",
            "Mirrors: crates/zed-codegen/src/rt_arith_fast.rs",
        ),
        (
            "zed/selfhost/codegen/rt_archive_src.zed",
            "Mirrors: crates/zed-codegen/src/rt_archive_src.rs",
        ),
    ] {
        let txt = fs::read_to_string(root.join(rel))?;
        assert!(txt.contains(header), "missing mirror header in {rel}");
    }
    Ok(())
}
