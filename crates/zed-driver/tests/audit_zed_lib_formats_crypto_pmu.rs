//! 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`,
//! `0` compiler/debug symbols, `live_objects() == 0`) and Core-0 Hardware-PMU `1x -> 8x` scaling +
//! fail-closed negative controls for `zed/lib/{arch,crypto,formats,sim}/` and the new `1 B/byte`
//! `Bytes` / `SmallBytes` / `BytesSlice` Protobuf wire codec (`zed/lib/formats/protobuf_bytes.zed`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, WorkMetric, black_box, check_scaling, check_scaling_allocating,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, MiddleEndLevel, OracleConfig, build_aot,
    compile_source, verify_differential,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_zir::ir::FuncId;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_lib4_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_file(rel: &str) -> Result<String, Box<dyn Error>> {
    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..");
    Ok(fs::read_to_string(root.join(rel))?)
}

fn assert_4way(tag: &str, rel_path: &str, expected: &str) -> TestRes {
    let src = repo_file(rel_path)?;
    let rep = verify_differential(tag, &src, &OracleConfig::default())?;
    assert_eq!(rep.kernel_canonical, expected, "{tag}: kernel mismatch");
    assert_eq!(rep.jit_pre_pe_canonical, expected, "{tag}: pre-PE mismatch");
    assert_eq!(
        rep.jit_post_pe_canonical, expected,
        "{tag}: post-PE mismatch"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: AOT mismatch");
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF size {} >= {}",
        rep.aot_size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    eprintln!(
        "[4way] {tag}: canonical={} aot_bytes={}",
        rep.aot_canonical, rep.aot_size_bytes
    );
    Ok(())
}

fn assert_stripped_elf_clean(tag: &str, rel_path: &str) -> TestRes {
    let src = repo_file(rel_path)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source(rel_path, &src, cfg)?;
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.0.join(format!("{tag}_aot"));
    let built = build_aot(&unit, &BuildConfig::new(&exe_path))?;
    assert!(
        built.binary.size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped AOT ELF {} >= {}",
        built.binary.size_bytes,
        MAX_STANDALONE_AOT_BYTES
    );
    let nm = Command::new("nm")
        .arg("-D")
        .arg(&built.binary.path)
        .output()?;
    let syms = String::from_utf8_lossy(&nm.stdout);
    for forbidden in ["zed_driver", "zed_check", "cranelift", "rustc"] {
        assert!(
            !syms.contains(forbidden),
            "{tag}: forbidden symbol `{forbidden}` leaked into stripped ELF"
        );
    }
    eprintln!(
        "[elf] {tag}: size_bytes={} (< 1 MB), 0 compiler symbols",
        built.binary.size_bytes
    );
    Ok(())
}

fn compile_jit_fn(rel_path: &str, fn_name: &str) -> Result<(JitModule, FuncId), Box<dyn Error>> {
    let src = repo_file(rel_path)?;
    let cfg = CompileConfig::at(MiddleEndLevel::Release);
    let unit = compile_source(rel_path, &src, cfg)?;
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
    let sym = unit
        .interner
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol `{fn_name}` in `{rel_path}`"))?;
    let fid = jit
        .func_by_name(sym)
        .ok_or_else(|| format!("compiled module missing `{fn_name}`"))?;
    Ok((jit, fid))
}

fn assert_pmu_report(
    rep: &ScalingReport,
    bytes: BytesExpectation,
    max_work: f64,
    max_bytes: f64,
) -> TestRes {
    eprintln!(
        "[PMU 1x->8x] {} ({:?}): work={:.2}x ({} -> {}), bytes={:?} ({} -> {})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert_eq!(
        rep.metric,
        WorkMetric::RetiredInstructions,
        "{}: must measure hardware PMU RetiredInstructions",
        rep.name
    );
    rep.assert_bytes(bytes)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= max_work,
        "{}: work ratio {:.2}x > {max_work:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "{}: bytes ratio {:.2}x > {max_bytes:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn zed_lib_formats_and_crypto_4way_parity_and_stripped_elf() -> TestRes {
    assert_4way(
        "protobuf_bytes",
        "zed/lib/formats/protobuf_bytes.zed",
        "int:42",
    )?;
    assert_4way(
        "protobuf_wire",
        "zed/lib/formats/protobuf_wire.zed",
        "int:42",
    )?;
    assert_4way("crypto_aead", "zed/lib/crypto/aead.zed", "int:111")?;
    assert_4way("crypto_x25519", "zed/lib/crypto/x25519.zed", "int:11")?;
    assert_stripped_elf_clean("protobuf_bytes", "zed/lib/formats/protobuf_bytes.zed")?;
    assert_stripped_elf_clean("crypto_aead", "zed/lib/crypto/aead.zed")?;
    Ok(())
}

#[test]
fn zed_lib_formats_and_crypto_pmu_scaling_and_negative_controls() -> TestRes {
    // 1. Zero-alloc inline `SmallBytes` Protobuf varint + fixed32 + fixed64 encode/decode (ExpectZero).
    let (jit_pb, fid_small) = compile_jit_fn(
        "zed/lib/formats/protobuf_bytes.zed",
        "pbwb_bench_small_varint_zero_alloc",
    )?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let r_small = check_scaling(
        "pbwb_small_varint_zero_alloc",
        512,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit_pb.call_func_owned(fid_small, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_small,
        BytesExpectation::ExpectZero,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 2. Compact 1 B/byte `Bytes` Protobuf message encode + O(N) decode (MustAllocate).
    let (jit_pb_dec, fid_dec) = compile_jit_fn(
        "zed/lib/formats/protobuf_bytes.zed",
        "pbwb_bench_decode_linear",
    )?;
    let r_dec = check_scaling_allocating(
        "pbwb_decode_linear_bytes",
        128,
        5,
        |n| n as i64,
        |&n| {
            let arg = OwnedWord::int(black_box(n));
            let out = jit_pb_dec.call_func_owned(fid_dec, &mut ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = ctx.heap.release(w);
            }
            assert_eq!(ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_dec,
        BytesExpectation::MustAllocate,
        HARD_LIMIT_RATIO,
        HARD_LIMIT_RATIO,
    )?;

    // 3. `@cryptosafe` ChaCha20-Poly1305 AEAD linear sealing over N-byte plaintext (MustAllocate).
    let (jit_aead, fid_aead) = compile_jit_fn("zed/lib/crypto/aead.zed", "aead_bench_seal_bytes")?;
    let r_aead = check_scaling_allocating(
        "crypto_aead_seal_linear",
        256,
        3,
        |n| n as i64,
        |&n| {
            let mut call_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            let arg = OwnedWord::int(black_box(n));
            let out = jit_aead.call_func_owned(fid_aead, &mut call_ctx, &[&arg]);
            assert!(out.is_ok(), "JIT call failed: {out:?}");
            if let Ok(w) = out {
                let _ = call_ctx.heap.release(w);
            }
            assert_eq!(call_ctx.heap.live_objects(), 0);
        },
    )?;
    assert_pmu_report(
        &r_aead,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        PREFERRED_RATIO,
    )?;

    // 4. Negative control #1: synthetic O(n^2) workload MUST fail closed.
    let neg_quad = check_scaling(
        "neg_ctrl_quadratic_work",
        64,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            let _ = black_box(acc);
        },
    );
    assert!(
        matches!(neg_quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {neg_quad:?}"
    );

    // 5. Negative control #2: allocating report MUST fail ExpectZero; zero-alloc MUST fail MustAllocate.
    assert!(
        r_dec.assert_bytes(BytesExpectation::ExpectZero).is_err(),
        "MustAllocate workload unexpectedly passed ExpectZero"
    );
    assert!(
        r_small
            .assert_bytes(BytesExpectation::MustAllocate)
            .is_err(),
        "ExpectZero workload unexpectedly passed MustAllocate"
    );
    Ok(())
}
