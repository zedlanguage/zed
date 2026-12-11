//! Hardware-PMU `1x -> 8x` scaling benchmarks for Ring-2 standard libraries
//! (`R9-02c/ring2-crypto`):
//! 1. `O(N)` streaming FIPS 180-4 SHA-256 (`crypto.zed::crypto_bench_sha256_bytes`,
//!    `MustAllocate`, `live_objects() == 0`).
//! 2. `O(1)` zero-allocation `@cryptosafe` constant-time select & compare
//!    (`crypto.zed::crypto_bench_ct_o1`, `<= 1.5x`, `ExpectZero` `0 -> 0 B`).
//! 3. `O(N)` RFC 8439 ChaCha20-Poly1305 AEAD seal (`crypto/aead.zed::aead_bench_seal_bytes`,
//!    `MustAllocate`).
//! 4. `O(N)` HTTP/1.1 serialize + parse (`net.zed::net_bench_http_bytes`, `MustAllocate`)
//!    and TLS 1.3 record encode + decode (`net/tls13.zed::tls_bench_record_bytes`, `MustAllocate`).
//! 5. `O(N)` RFC 8259 JSON validation (`codec_wire.zed::json_bench_linear`, `MustAllocate`)
//!    and Protobuf field scan (`net/protobuf.zed::proto_bench_scan_linear`, `MustAllocate`).
//! 6. `O(N)` compensated Neumaier reduction (`math.zed::math_bench_neumaier_linear`,
//!    `MustAllocate`).
//! 7. Negative controls proving quadratic `WorkLimitExceeded` and `ExpectZero`
//!    `UnexpectedAllocation` fail deterministically.

#![forbid(unsafe_code)]

use std::error::Error;
use std::path::PathBuf;

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    ScalingReport, WorkExpectation, black_box, check_scaling,
};
use zed_codegen::{AtomTable, JitConfig, JitModule, OptLevel};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_stage::{StageLimits, compile_unit_interleaved_with_mode};
use zed_syntax::SyntaxMode;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type BenchRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct PrecompiledEntry {
    jit: JitModule,
    sym: SymId,
}

fn compile_lib_entry(rel_path: &str, fn_name: &str) -> Result<PrecompiledEntry, Box<dyn Error>> {
    let path = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../zed/lib")
        .join(rel_path);
    let pkg = zed_driver::PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..zed_driver::PackageConfig::default()
    };
    let workspace = zed_driver::load_workspace_from_file(&path, &pkg)?;
    assert!(!workspace.has_errors(), "{:?}", workspace.diagnostics);
    let src = zed_driver::link_workspace_to_source(&workspace);
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved_with_mode(
        FileId(0),
        &src,
        zed_check::intrinsics::IntrinsicCheckConfig::default(),
        &mut interner,
        StageLimits::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(staged.parsed.errors.is_empty(), "{rel_path} parse errors");
    assert!(
        staged.resolved.errors.is_empty(),
        "{rel_path} resolve errors"
    );
    assert!(!staged.typed.has_errors(), "{rel_path} type errors");
    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let atoms = AtomTable::from_interner(&mut interner);
    let jit = JitModule::compile(
        &elab.module,
        &elab.rc_plan,
        JitConfig {
            atoms,
            opt_level: OptLevel::Speed,
            ..JitConfig::default()
        },
    )?;
    let sym = interner
        .get(fn_name)
        .ok_or_else(|| format!("missing `{fn_name}` in {rel_path}"))?;
    Ok(PrecompiledEntry { jit, sym })
}

fn run_i64_entry(ctx: &mut RtContext, entry: &PrecompiledEntry, n: usize) -> i64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: i64 = -1;
    let arg_res = i64::try_from(n)
        .map_err(|e| e.to_string())
        .and_then(|v| OwnedWord::from_scalar(Word::int(v)).map_err(|e| e.to_string()));
    match arg_res {
        Ok(arg) => match entry.jit.call_by_name_owned(entry.sym, ctx, &[&arg]) {
            Ok(out) => {
                match out.as_ref(&ctx.heap) {
                    Ok(wref) => match wref.as_int() {
                        Some(v) => out_val = v,
                        None => err_msg = Some("non-int JIT result".to_owned()),
                    },
                    Err(e) => err_msg = Some(e.to_string()),
                }
                if let Err(e) = ctx.heap.release(out) {
                    err_msg = Some(e.to_string());
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        },
        Err(e) => err_msg = Some(e),
    }
    assert_eq!(err_msg, None, "JIT entry call failed");
    assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after JIT call");
    out_val
}

fn run_f64_entry(ctx: &mut RtContext, entry: &PrecompiledEntry, n: usize) -> f64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: f64 = f64::NAN;
    let arg_res = i64::try_from(n)
        .map_err(|e| e.to_string())
        .and_then(|v| OwnedWord::from_scalar(Word::int(v)).map_err(|e| e.to_string()));
    match arg_res {
        Ok(arg) => match entry.jit.call_by_name_owned(entry.sym, ctx, &[&arg]) {
            Ok(out) => {
                match out.as_ref(&ctx.heap) {
                    Ok(wref) => match wref.as_f64() {
                        Some(v) => out_val = v,
                        None => err_msg = Some("non-f64 JIT result".to_owned()),
                    },
                    Err(e) => err_msg = Some(e.to_string()),
                }
                if let Err(e) = ctx.heap.release(out) {
                    err_msg = Some(e.to_string());
                }
            }
            Err(e) => err_msg = Some(e.to_string()),
        },
        Err(e) => err_msg = Some(e),
    }
    assert_eq!(err_msg, None, "JIT f64 entry call failed");
    assert_eq!(ctx.heap.live_objects(), 0, "RtHeap leak after JIT call");
    out_val
}

fn assert_linear(rep: &ScalingReport) -> BenchRes {
    eprintln!(
        "[r9_ring2_crypto_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "{} work {:.2}x > {LINEAR_WORK_CAP:.2}x",
        rep.name,
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= LINEAR_WORK_CAP,
            "{} bytes {:.2}x > {LINEAR_WORK_CAP:.2}x",
            rep.name,
            br
        );
    }
    Ok(())
}

#[test]
fn r9_ring2_crypto_sha256_and_aead_linear_scaling() -> BenchRes {
    let sha_entry = compile_lib_entry("crypto.zed", "crypto_bench_sha256_bytes")?;
    let mut sha_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let sha_rep = check_scaling(
        "r9_sha256_256_to_2048",
        256,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut sha_ctx, &sha_entry, n);
            assert!(out >= 0);
            black_box(out)
        },
    )?;
    assert_linear(&sha_rep)?;

    let aead_entry = compile_lib_entry("crypto/aead.zed", "aead_bench_seal_bytes")?;
    let mut aead_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let aead_rep = check_scaling(
        "r9_aead_seal_256_to_2048",
        256,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut aead_ctx, &aead_entry, n);
            assert!(out >= 0);
            black_box(out)
        },
    )?;
    assert_linear(&aead_rep)?;
    Ok(())
}

#[test]
fn r9_ring2_crypto_ct_o1_zero_alloc_scaling() -> BenchRes {
    let ct_entry = compile_lib_entry("crypto.zed", "crypto_bench_ct_o1")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let rep = check_scaling(
        "r9_cryptosafe_ct_o1_64_to_512",
        64,
        3,
        |sz| sz,
        |&n| {
            let mut acc: i64 = 0;
            for step in 0..128usize {
                let val = run_i64_entry(&mut ctx, &ct_entry, n ^ step);
                assert!(val >= 0);
                acc = acc.wrapping_add(val);
            }
            black_box(acc)
        },
    )?;
    assert_eq!(ctx.heap.live_objects(), 0);
    eprintln!(
        "[r9_ring2_crypto_scaling] {} ({:?}): work={:.2}x ({}->{}) bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    rep.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    Ok(())
}

#[test]
fn r9_ring2_http_tls_json_proto_math_linear_scaling() -> BenchRes {
    let http_entry = compile_lib_entry("net.zed", "net_bench_http_bytes")?;
    let mut http_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let http_rep = check_scaling(
        "r9_http11_512_to_4096",
        512,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut http_ctx, &http_entry, n);
            assert_eq!(out, i64::try_from(n).unwrap_or(0) + 2);
            black_box(out)
        },
    )?;
    assert_linear(&http_rep)?;

    let tls_entry = compile_lib_entry("net/tls13.zed", "tls_bench_record_bytes")?;
    let mut tls_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let tls_rep = check_scaling(
        "r9_tls13_256_to_2048",
        256,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut tls_ctx, &tls_entry, n);
            assert_eq!(out, i64::try_from(n).unwrap_or(0));
            black_box(out)
        },
    )?;
    assert_linear(&tls_rep)?;

    let json_entry = compile_lib_entry("codec_wire.zed", "json_bench_linear")?;
    let mut json_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let json_rep = check_scaling(
        "r9_json_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut json_ctx, &json_entry, n);
            assert_eq!(out, i64::try_from(n).unwrap_or(0) + 1);
            black_box(out)
        },
    )?;
    assert_linear(&json_rep)?;

    let proto_entry = compile_lib_entry("net/protobuf.zed", "proto_bench_scan_linear")?;
    let mut proto_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let proto_rep = check_scaling(
        "r9_protobuf_128_to_1024",
        128,
        3,
        |sz| sz,
        |&n| {
            let out = run_i64_entry(&mut proto_ctx, &proto_entry, n);
            assert_eq!(out, i64::try_from(n).unwrap_or(0));
            black_box(out)
        },
    )?;
    assert_linear(&proto_rep)?;

    let math_entry = compile_lib_entry("math.zed", "math_bench_neumaier_linear")?;
    let mut math_ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    let math_rep = check_scaling(
        "r9_math_neumaier_256_to_2048",
        256,
        3,
        |sz| sz,
        |&n| {
            let out = run_f64_entry(&mut math_ctx, &math_entry, n);
            let want = (n.saturating_sub(2)) as f64;
            assert!((out - want).abs() < 1e-12);
            black_box(out)
        },
    )?;
    assert_linear(&math_rep)?;
    Ok(())
}

#[test]
fn r9_ring2_crypto_scaling_negative_controls() -> BenchRes {
    // 1. Quadratic loop must trigger `WorkLimitExceeded` (no `?` — `Err` is the expected path!).
    let quad_res = check_scaling(
        "r9_neg_quadratic_64_to_512",
        64,
        3,
        |sz| sz,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i as u64).wrapping_mul(j as u64) ^ 0x9e37);
                }
            }
            black_box(acc)
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded on quadratic negative control, got {quad_res:?}"
    );

    // 2. Heap allocation under `ExpectZero` must trigger `UnexpectedAllocation`.
    let alloc_rep = check_scaling(
        "r9_neg_alloc_64_to_512",
        64,
        3,
        |sz| sz,
        |&n| {
            let mut buf: Vec<u64> = Vec::with_capacity(n);
            for i in 0..n {
                buf.push((i as u64).wrapping_mul(7));
            }
            black_box(buf)
        },
    )?;
    let zero_res = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(zero_res, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation under ExpectZero, got {zero_res:?}"
    );
    Ok(())
}
