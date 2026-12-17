//! Wave O32b: 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//! stripped AOT ELF < 1 MB`, `0` compiler symbols, `0` host RPATHs, `0` debug bytes,
//! `live_objects() == 0`), selfhost lockstep checks, and hardware-PMU `1x -> 8x` scaling
//! + fail-closed negative control.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::path::Path;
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

const HTTP_LIKE_SRC: &str = r#"
struct Req { off: int, len: int, flags: int }

leaf_mix(x: int) -> int = bitXor(x + 3, 15);

parse_step(buf: [int], r: Req, idx: int) -> Req {
    b = buf[r.off + idx] else #outOfBounds -> 0;
    neg_b = -b;
    ok = !(b == 0);
    delta = if ok then leaf_mix(b) - neg_b else 1;
    Req(off: r.off, len: r.len, flags: bitAnd(r.flags + delta, 1073741823))
}

extend_chunks(n: int) -> int {
    chunk: [int] = [1, 2, 3, 4];
    out = loop i {
        initial .acc: [int] = [];
        while i < n;
        acc' = acc ++ chunk;
    }.acc;
    out.len
}

run_pipeline(n: int) -> int {
    buf = loop i {
        initial .v: [int] = [];
        while i < 16;
        v' = v.push(bitAnd(i * 13 + 5, 255));
    }.v;
    final_req = loop i {
        initial .r = Req(off: 0, len: buf.len, flags: 7);
        while i < n;
        r' = parse_step(buf, r, bitAnd(i, 15));
    }.r;
    final_req.flags + extend_chunks(16)
}

main() -> int = run_pipeline(64);
"#;

fn compile_unit(src: &str) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(
        "wave_o32b.zed",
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
fn wave_o32b_four_way_parity_slab_extend_loop_hot_and_unary() -> TestRes {
    let rep = verify_differential_with_mode(
        "wave_o32b_parity",
        HTTP_LIKE_SRC,
        &OracleConfig::default(),
        DotAssign,
    )?;
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.kernel_canonical, rep.aot_canonical);

    let unit = compile_unit(HTTP_LIKE_SRC)?;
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

    let out_dir = std::env::temp_dir().join("zed_wave_o32b_aot_parity");
    fs::create_dir_all(&out_dir)?;
    let exe_path = out_dir.join("wave_o32b_bin");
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
fn wave_o32b_pmu_scaling_linear_extend_and_record_recycle_with_neg_control() -> TestRes {
    let cu = compile_unit(HTTP_LIKE_SRC)?;
    let res = cu.residual().ok_or("missing residual")?;
    let pipe_fid = find_func(&cu, "run_pipeline")?;
    let ext_fid = find_func(&cu, "extend_chunks")?;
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
    let w1 = jit.call_func_owned(pipe_fid, &mut warm_ctx, &[&wa])?;
    warm_ctx.heap.release(w1)?;
    let w2 = jit.call_func_owned(ext_fid, &mut warm_ctx, &[&wa])?;
    warm_ctx.heap.release(w2)?;
    assert_eq!(warm_ctx.heap.live_objects(), 0);

    let rep_pipe = check_scaling(
        "wave_o32b_record_slab_and_loop_hot",
        2_048,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(pipe_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_pipe.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;

    let rep_ext = check_scaling(
        "wave_o32b_flat_extend_owned_linear",
        1_024,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let w = jit
                .call_func_owned(ext_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(v)
        },
    )?;
    rep_ext.assert_bytes(BytesExpectation::MustAllocate)?;
    rep_ext.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
    assert!(rep_ext.assert_bytes(BytesExpectation::ExpectZero).is_err());

    let quad = check_scaling(
        "wave_o32b_neg_quadratic",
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
fn wave_o32b_selfhost_mirrors_present_with_headers() -> TestRes {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (rel, header) in [
        (
            "zed/selfhost/codegen/leaf_inline.zed",
            "Mirrors: crates/zed-codegen/src/leaf_inline.rs",
        ),
        (
            "zed/selfhost/codegen/ssa_flat_mut.zed",
            "Mirrors: crates/zed-codegen/src/ssa_flat_mut.rs",
        ),
        (
            "zed/selfhost/codegen/ssa_loop_hot.zed",
            "Mirrors: crates/zed-codegen/src/ssa_loop_hot.rs",
        ),
        (
            "zed/selfhost/rt/flat_slab.zed",
            "Mirrors: crates/zed-rt/src/flat_slab.rs",
        ),
    ] {
        let txt = fs::read_to_string(root.join(rel))?;
        assert!(txt.contains(header), "missing mirror header in {rel}");
    }
    Ok(())
}
