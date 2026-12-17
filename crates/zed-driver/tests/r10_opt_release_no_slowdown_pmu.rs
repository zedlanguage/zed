//! Regression & Core-0 hardware-PMU suite verifying `--opt release` NEVER slows down
//! or bloats heap allocations relative to `--opt off` on multi-stage codec, stream,
//! and UTF-8 rope pipelines, alongside 4-way differential parity (`zed-kernel ==
//! --opt off JIT == --opt release JIT == stripped AOT ELF < 1 MB`, `0` compiler
//! symbols, `0` RPATHs, `0` debug bytes, `live_objects() == 0` under
//! `ZED_RT_ASSERT_UNIQUE=1`) and `1x -> 8x` Core-0 PMU scaling + fail-closed
//! negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::hint::black_box;
use std::process::Command;

use zed_benchkit::{
    BytesExpectation, CountingAllocator, WorkExpectation, WorkMetric, check_scaling,
    measure_with_threads,
};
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

const STREAM_PIPELINE_SRC: &str = r#"
local generate_packets(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push((i * 37 + 13) mod 1009 + 1);
  out'
};
local filter_valid(raw: [int]) -> Map(int[0..], int) = raw.where(x -> x mod 3 != 0);
local decode_payloads(valid: Map(int[0..], int)) -> Map(int[0..], int) = valid.whereMap(
  x -> if x mod 5 == 0 { #none } else { x * 7 + 3 },
);
local consume_stream(decoded: Map(int[0..], int)) -> int {
  wit = decoded.find(v -> v > 5000) else #none -> -1;
  has_hi = decoded.any(v -> v > 6500);
  all_pos = decoded.all(v -> v > 0);
  flags = if has_hi { 1 } else { 0 } + if all_pos { 2 } else { 0 };
  decoded.fold(0, (acc, v) -> acc + v) + wit + flags
}
run_stream(n: int) -> int = consume_stream(decode_payloads(filter_valid(generate_packets(n))));
main() -> int = run_stream(128);
"#;

const HEX_TLV_PIPELINE_SRC: &str = r#"
struct Frame { tag: int, payload: int }
local hex_nibble(b: int) -> int = if b >= 48 && b <= 57 { b - 48 } else {
  if b >= 97 && b <= 102 { b - 87 } else { 0 }
};
local make_hex_wire(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push(48 + (i mod 4)).push(97 + (i mod 6));
  out'
};
local decode_hex_bytes(raw: [int]) -> [int] {
  pairs = raw.len div 2;
  loop i {
    initial out: [int] = [];
    while i < pairs;
    hi = raw[i * 2] else #outOfBounds -> 48;
    lo = raw[i * 2 + 1] else #outOfBounds -> 48;
    out' = out.push(hex_nibble(hi) * 16 + hex_nibble(lo));
    out'
  }
}
local parse_frames(bytes: [int]) -> [Frame] = loop i {
  initial out: [Frame] = [];
  while i < bytes.len;
  b = bytes[i] else #outOfBounds -> 0;
  out' = out.push(Frame(tag: b div 16, payload: b mod 16));
  out'
};
local sum_frames(frames: [Frame], want_tag: int) -> int = loop i {
  initial total = 0;
  while i < frames.len;
  f = frames[i] else #outOfBounds -> Frame(tag: -1, payload: 0);
  total' = if f.tag == want_tag { total + f.payload } else { total };
  total'
};
run_hex_tlv(n: int) -> int = sum_frames(parse_frames(decode_hex_bytes(make_hex_wire(n))), 2);
main() -> int = run_hex_tlv(128);
"#;

const ROPE_TOKENIZE_PIPELINE_SRC: &str = r#"
local build_csv(n: int) -> Utf8String = loop i {
  initial acc = "";
  while i < n;
  acc' = acc ++ (if i mod 2 == 0 { "ab," } else { "xyz," });
  acc'
};
local normalize_text(raw: Utf8String) -> Utf8String = raw ++ "end";
local checksum_tokens(s: Utf8String) -> int {
  toks = s.split(",");
  loop i {
    initial acc = 0;
    while i < toks.len;
    t = toks[i] else #outOfBounds -> "";
    tl = t.byte_len;
    acc' = if tl >= 3 { acc + tl * 31 + (t.byte_at(0) else #outOfBounds -> 0) } else { acc };
    acc'
  }
}
run_rope_tokenize(n: int) -> int = checksum_tokens(normalize_text(build_csv(n)));
main() -> int = run_rope_tokenize(128);
"#;

const RLE_RECORD_PIPELINE_SRC: &str = r#"
struct Row { active: bool, amount: int }
local make_rle(n: int) -> [int] = loop i {
  initial out: [int] = [];
  while i < n;
  out' = out.push(2).push(10 + (i mod 30));
  out'
};
local rle_expand(enc: [int]) -> [int] {
  pairs = enc.len div 2;
  loop i {
    initial out: [int] = [];
    while i < pairs;
    val = enc[i * 2 + 1] else #outOfBounds -> 0;
    out' = out.push(val).push(val + 1);
    out'
  }
}
local to_rows(vals: [int]) -> [Row] = loop i {
  initial out: [Row] = [];
  while i < vals.len;
  v = vals[i] else #outOfBounds -> 0;
  out' = out.push(Row(active: v mod 3 != 0, amount: v * 5));
  out'
};
local fold_revenue(rows: [Row]) -> int = loop i {
  initial total = 0;
  while i < rows.len;
  r = rows[i] else #outOfBounds -> Row(active: false, amount: 0);
  total' = if r.active { total + r.amount } else { total };
  total'
};
run_rle_csv(n: int) -> int = fold_revenue(to_rows(rle_expand(make_rle(n))));
main() -> int = run_rle_csv(128);
"#;

const NEG_QUADRATIC_SRC: &str = r#"
run_quadratic(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  inner = loop j {
    initial s = 0;
    while j < n;
    s' = s + ((i + j) mod 7);
    s'
  };
  acc' = acc + inner;
  acc'
};
main() -> int = run_quadratic(16);
"#;

fn compile_unit(
    name: &str,
    src: &str,
    level: MiddleEndLevel,
) -> Result<CompiledUnit, Box<dyn Error>> {
    let cu = compile_source_with_mode(name, src, CompileConfig::at(level), DotAssign)?;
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
        .ok_or_else(|| format!("missing func `{name}`").into())
}

fn compile_jit(cu: &CompiledUnit, opt_level: OptLevel) -> Result<JitModule, Box<dyn Error>> {
    let res = cu.residual().ok_or("missing residual")?;
    Ok(JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level,
            atoms: cu.atoms,
            ..JitConfig::default()
        },
    )?)
}

fn measure_mode(
    name: &str,
    src: &str,
    fn_name: &str,
    n_arg: i64,
    me: MiddleEndLevel,
    cg: OptLevel,
) -> Result<(i64, u64, u64, WorkMetric), Box<dyn Error>> {
    let cu = compile_unit(name, src, me)?;
    let fid = find_func(&cu, fn_name)?;
    let jit = compile_jit(&cu, cg)?;
    // Warm up JIT icache on a separate context, then measure on a fresh RtContext
    // (matching standalone AOT execution without cross-run FlatSlab pooling bias).
    let arg = OwnedWord::int(n_arg);
    {
        let mut warm_ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128 * 1024 * 1024);
        let warm = jit.call_func_owned(fid, &mut warm_ctx, &[&arg])?;
        warm_ctx.heap.release(warm)?;
        assert_eq!(
            warm_ctx.heap.live_objects(),
            0,
            "RC leak after warmup in {name}"
        );
    }
    let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128 * 1024 * 1024);
    let (out_res, sample) = measure_with_threads(|| jit.call_func_owned(fid, &mut ctx, &[&arg]))?;
    let out = out_res?;
    let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
    black_box(val);
    ctx.heap.release(out)?;
    assert_eq!(ctx.heap.live_objects(), 0, "RC leak after run in {name}");
    Ok((val, sample.work, sample.bytes, sample.metric))
}

fn assert_no_release_regression(
    label: &str,
    rel_ins: u64,
    off_ins: u64,
    rel_bytes: u64,
    off_bytes: u64,
) -> Result<(), String> {
    if rel_ins > off_ins {
        return Err(format!(
            "{label}: --opt release retired MORE instructions than --opt off ({rel_ins} > {off_ins})"
        ));
    }
    if rel_bytes > off_bytes {
        return Err(format!(
            "{label}: --opt release allocated MORE heap bytes than --opt off ({rel_bytes} > {off_bytes})"
        ));
    }
    Ok(())
}

#[test]
fn opt_release_no_slowdown_pmu_and_heap_across_codec_pipelines() -> TestRes {
    let cases = [
        (
            "stream_multi_stage",
            STREAM_PIPELINE_SRC,
            "run_stream",
            512i64,
        ),
        (
            "hex_tlv_pipeline",
            HEX_TLV_PIPELINE_SRC,
            "run_hex_tlv",
            512i64,
        ),
        (
            "utf8_rope_tokenize",
            ROPE_TOKENIZE_PIPELINE_SRC,
            "run_rope_tokenize",
            512i64,
        ),
        (
            "rle_csv_structured",
            RLE_RECORD_PIPELINE_SRC,
            "run_rle_csv",
            512i64,
        ),
    ];
    for (name, src, fn_name, n) in cases {
        let (off_v, off_ins, off_bytes, off_m) =
            measure_mode(name, src, fn_name, n, MiddleEndLevel::Off, OptLevel::Fast)?;
        let (rel_v, rel_ins, rel_bytes, rel_m) = measure_mode(
            name,
            src,
            fn_name,
            n,
            MiddleEndLevel::Release,
            OptLevel::Speed,
        )?;
        assert_eq!(
            off_v, rel_v,
            "{name}: --opt off vs --opt release output mismatch"
        );
        if std::env::var_os("ZED_BENCH_REQUIRE_PMU").is_some() {
            assert_eq!(off_m, WorkMetric::RetiredInstructions);
            assert_eq!(rel_m, WorkMetric::RetiredInstructions);
        }
        assert_no_release_regression(name, rel_ins, off_ins, rel_bytes, off_bytes)?;
    }

    // Fail-closed negative controls: synthetic 1.44x instruction slowdown and 1.20x heap bloat
    // MUST be rejected.
    assert!(assert_no_release_regression("neg_ins", 1440, 1000, 500, 500).is_err());
    assert!(assert_no_release_regression("neg_heap", 950, 1000, 1200, 1000).is_err());
    Ok(())
}

#[test]
fn opt_release_four_way_parity_and_stripped_aot_elf_under_assert_unique() -> TestRes {
    let cases = [
        ("hex_tlv_parity", HEX_TLV_PIPELINE_SRC, true),
        ("rope_tok_parity", ROPE_TOKENIZE_PIPELINE_SRC, true),
        ("rle_csv_parity", RLE_RECORD_PIPELINE_SRC, true),
        ("stream_parity", STREAM_PIPELINE_SRC, false),
    ];
    let out_dir = std::env::temp_dir().join("zed_r10_opt_release_no_slowdown_aot");
    fs::create_dir_all(&out_dir)?;

    for (name, src, check_kernel) in cases {
        let mut expected = String::new();
        if check_kernel {
            let rep =
                verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
            assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
            assert_eq!(rep.kernel_canonical, rep.jit_post_pe_canonical);
            assert_eq!(rep.kernel_canonical, rep.aot_canonical);
            expected = rep.kernel_canonical;
        }

        for (me, cg) in [
            (MiddleEndLevel::Off, OptLevel::Fast),
            (MiddleEndLevel::Release, OptLevel::Speed),
        ] {
            let cu = compile_unit(name, src, me)?;
            let fid = find_func(&cu, "main")?;
            let jit = compile_jit(&cu, cg)?;
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let out = jit.call_func_owned(fid, &mut ctx, &[])?;
            let val = out.as_ref(&ctx.heap)?.as_word().as_int().ok_or("int")?;
            ctx.heap.release(out)?;
            assert_eq!(ctx.heap.live_objects(), 0, "{name}: live_objects != 0");
            let rendered = format!("int:{val}");
            if expected.is_empty() {
                expected = rendered;
            } else {
                assert_eq!(expected, rendered);
            }
        }

        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let res = cu.residual().ok_or("missing residual")?;
        let exe_path = out_dir.join(format!("{name}_bin"));
        let aot_cfg = AotConfig {
            opt_level: OptLevel::Speed,
            atoms: cu.atoms,
            output_mode: AotOutputMode::PrintResult,
            ..AotConfig::default()
        };
        let obj = emit_module_object(
            &res.residual_module,
            &res.residual_rc_plan,
            None,
            None,
            &aot_cfg,
        )?;
        let mut link_cfg = LinkConfig::new(&exe_path);
        link_cfg.strip = true;
        link_executable(&obj, &link_cfg)?;
        let elf_bytes = fs::read(&exe_path)?;
        assert!(
            (elf_bytes.len() as u64) <= MAX_STANDALONE_AOT_BYTES,
            "{name}: stripped ELF {} > 1 MB",
            elf_bytes.len()
        );
        let elf = inspect_elf64(&elf_bytes)?;
        assert_eq!(
            elf.debug_bytes, 0,
            "{name}: stripped ELF leaked debug bytes"
        );
        assert!(
            extract_elf_rpaths(&elf_bytes)?.is_empty(),
            "{name}: stripped ELF leaked host RPATHs"
        );
        for sym in &elf.defined {
            for denied in COMPILER_SYMBOL_DENYLIST {
                assert!(
                    !sym.name.contains(denied),
                    "{name}: leaked compiler symbol `{}` matching `{denied}`",
                    sym.name
                );
            }
        }
        let run_out = Command::new(&exe_path)
            .env("ZED_RT_ASSERT_UNIQUE", "1")
            .output()?;
        assert!(
            run_out.status.success(),
            "{name}: AOT failed under ZED_RT_ASSERT_UNIQUE=1: {}",
            String::from_utf8_lossy(&run_out.stderr)
        );
        let stdout = String::from_utf8(run_out.stdout)?.trim().to_string();
        assert_eq!(stdout, expected);
    }
    let _ = fs::remove_dir_all(&out_dir);
    Ok(())
}

#[test]
fn opt_release_pmu_linear_scaling_and_quadratic_negative_control() -> TestRes {
    let cases = [
        ("stream_scale", STREAM_PIPELINE_SRC, "run_stream"),
        ("hex_tlv_scale", HEX_TLV_PIPELINE_SRC, "run_hex_tlv"),
        (
            "rope_tok_scale",
            ROPE_TOKENIZE_PIPELINE_SRC,
            "run_rope_tokenize",
        ),
        ("rle_csv_scale", RLE_RECORD_PIPELINE_SRC, "run_rle_csv"),
    ];
    for (name, src, fn_name) in cases {
        let cu = compile_unit(name, src, MiddleEndLevel::Release)?;
        let fid = find_func(&cu, fn_name)?;
        let jit = compile_jit(&cu, OptLevel::Speed)?;
        let rep = check_scaling(
            name,
            128,
            5,
            |n| n as i64,
            |&n| {
                let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 128 * 1024 * 1024);
                let arg = OwnedWord::int(black_box(n));
                let w = jit
                    .call_func_owned(fid, &mut ctx, &[&arg])
                    .unwrap_or_else(|_| OwnedWord::int(0));
                let v = w.as_int().unwrap_or(0);
                let _ = ctx.heap.release(w);
                assert_eq!(ctx.heap.live_objects(), 0);
                black_box(v)
            },
        )?;
        rep.assert_work(WorkExpectation::Linear { min_ratio: 1.5 })?;
        rep.assert_bytes(BytesExpectation::MustAllocate)?;
    }

    // Negative control: O(n^2) quadratic loop MUST fail closed against WorkExpectation::Linear.
    let neg_cu = compile_unit("neg_quad", NEG_QUADRATIC_SRC, MiddleEndLevel::Release)?;
    let neg_fid = find_func(&neg_cu, "run_quadratic")?;
    let neg_jit = compile_jit(&neg_cu, OptLevel::Speed)?;
    let neg_rep = check_scaling(
        "neg_quad",
        64,
        3,
        |n| n as i64,
        |&n| {
            let mut ctx = RtContext::with_limits(DEFAULT_STACK_LIMIT, 64 * 1024 * 1024);
            let arg = OwnedWord::int(black_box(n));
            let w = neg_jit
                .call_func_owned(neg_fid, &mut ctx, &[&arg])
                .unwrap_or_else(|_| OwnedWord::int(0));
            let v = w.as_int().unwrap_or(0);
            let _ = ctx.heap.release(w);
            black_box(v)
        },
    );
    assert!(neg_rep.is_err(), "O(n^2) negative control MUST fail closed");
    Ok(())
}
