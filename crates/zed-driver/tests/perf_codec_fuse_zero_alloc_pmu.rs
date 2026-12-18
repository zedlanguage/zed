//! Multi-stage UMP `codec_fuse` zero-allocation 4-way differential parity
//! (`zed-kernel == Pre-PE JIT == Post-PE JIT == stripped AOT ELF < 1 MB`),
//! truncated/malformed input soundness (`live_objects() == 0`), and Core-0
//! Hardware-PMU `1x -> 8x` `ExpectZero` heap scaling + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::cell::RefCell;
use std::error::Error;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{
    AtomTable, COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf,
};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;

const LINEAR_WORK_CAP: f64 = if cfg!(debug_assertions) {
    HARD_LIMIT_RATIO
} else {
    PREFERRED_RATIO
};

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        static CTR: AtomicU64 = AtomicU64::new(0);
        let id = CTR.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "zed_codec_fuse_zero_alloc_{tag}_{}_{id}",
            std::process::id()
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// 3-stage binary wire decoder:
/// Stage 1: fixed-width header + varint payload extraction into intermediate buffer.
/// Stage 2: guarded `else #outOfBounds` decode-transform into structured values.
/// Stage 3: index-weighted fold accumulator + malformed/truncated early-exit path.
const CODEC_3STAGE_WIRE_SRC: &str = r#"
decode_varint_sum(n: int) -> int {
  wire = loop i {
    initial out: [int] = [];
    while i < n;
    tag = (i mod 7) + 1;
    lo = (i * 19 + 5) mod 127;
    hi = (i * 3 + 1) mod 63;
    a = out.push(tag).push(lo + 128);
    out' = a.push(hi);
    out'
  };
  hdr_vals = loop j {
    initial pos = 0;
    initial acc: [int] = [];
    while pos + 2 < wire.len;
    tag = wire[pos] else #outOfBounds -> 0;
    b0 = wire[pos + 1] else #outOfBounds -> 0;
    b1 = wire[pos + 2] else #outOfBounds -> 0;
    v = (b0 - 128) + b1 * 128;
    acc' = acc.push(tag * 1000 + v);
    pos' = pos + 3;
    acc'
  };
  loop k {
    initial sum = 0;
    while k < hdr_vals.len;
    item = hdr_vals[k] else #outOfBounds -> 0;
    sum' = sum + item + k;
    sum'
  }
}

decode_truncated_guard(raw_len: int) -> int {
  buf = loop i {
    initial out: [int] = [];
    while i < raw_len;
    out' = out.push((i * 11 + 3) mod 251);
    out'
  };
  loop j {
    initial pos = 0;
    initial total = 0;
    initial err = 0;
    while pos < buf.len && err == 0;
    b0 = buf[pos] else #outOfBounds -> -1;
    b1 = buf[pos + 1] else #outOfBounds -> -1;
    next_err = if b0 < 0 || b1 < 0 { 1 } else { 0 };
    next_tot = if next_err == 0 { total + b0 * 256 + b1 } else { total };
    total' = next_tot;
    err' = next_err;
    pos' = pos + 2;
    if err' != 0 { -1000 - total' } else { total' }
  }
}

main() -> int = decode_varint_sum(24) + decode_truncated_guard(15) + decode_truncated_guard(16);
"#;

/// Zero-allocation streaming decoder benchmark: fused single-pass accumulation over
/// synthesized wire frames with `ExpectZero` heap allocations across `1x -> 8x`.
const CODEC_PMU_ZERO_ALLOC_SRC: &str = r#"
stream_header_varint_fold(n: int) -> int = loop i {
  initial acc = 0;
  while i < n;
  tag = (i mod 7) + 1;
  lo = (i * 19 + 5) mod 127;
  hi = (i * 3 + 1) mod 63;
  v = lo + hi * 128;
  acc' = acc + tag * 17 + v + i;
  acc'
};

stream_truncated_early_exit(n: int) -> int = loop i {
  initial acc = 0;
  initial stop = 0;
  while i < n && stop == 0;
  b = (i * 13 + 7) mod 255;
  bad = if i + 1 == n && (n mod 2) == 1 { 1 } else { 0 };
  acc' = if bad == 0 { acc + b } else { acc };
  stop' = bad;
  if stop' != 0 { -acc' } else { acc' }
};

main() -> int = stream_header_varint_fold(64) + stream_truncated_early_exit(63);
"#;

fn run_4way_and_stripped_elf(name: &str, src: &str) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        report.jit_pre_pe_canonical, report.kernel_canonical,
        "{name}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, report.kernel_canonical,
        "{name}: post-PE JIT mismatch"
    );
    assert_eq!(
        report.aot_canonical, report.kernel_canonical,
        "{name}: AOT mismatch"
    );

    let unit = compile_source_with_mode(name, src, CompileConfig::default(), DotAssign)?;
    assert!(!unit.has_errors(), "{name}: unexpected compile errors");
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
    let owned = jit.call_entry_owned(&mut ctx)?;
    let rendered = format_word_surface(&ctx, owned.as_ref(&ctx.heap)?, &unit.interner);
    assert!(!rendered.is_empty(), "{name}: empty JIT surface output");
    ctx.heap.release(owned)?;
    assert_eq!(ctx.heap.live_objects(), 0, "{name}: Perceus RC leak in JIT");

    let tmp = TempDirGuard::new(name)?;
    let elf_path = tmp.0.join(format!("{name}.elf"));
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    assert!(
        (bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES,
        "{name}: stripped AOT ELF exceeded 1 MB: {} bytes",
        bytes.len()
    );
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0, "{name}: debug_bytes must be 0");
    assert_eq!(
        extract_elf_rpaths(&bytes),
        Ok(Vec::new()),
        "{name}: RPATH must be empty"
    );
    let elf_info = inspect_elf64(&bytes)?;
    assert!(
        elf_info.text_bytes > 0,
        "{name}: ELF .text must be non-empty"
    );
    eprintln!(
        "CODEC_FUSE_4WAY {name}: bytes={} text={} debug={} result={rendered}",
        bytes.len(),
        elf_info.text_bytes,
        audit.debug_bytes
    );
    Ok(())
}

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "codec_fuse_pmu.zed",
            CODEC_PMU_ZERO_ALLOC_SRC,
            CompileConfig::default(),
            DotAssign,
        )?;
        let res = unit.staged.residual.as_ref().ok_or("missing residual")?;
        let atoms = AtomTable::from_interner(&mut unit.interner);
        let jit = JitModule::compile(
            &res.residual_module,
            &res.residual_rc_plan,
            JitConfig {
                atoms,
                opt_level: OptLevel::Speed,
                ..JitConfig::default()
            },
        )?;
        Ok(Self {
            jit,
            interner: unit.interner,
        })
    }

    fn sym(&self, name: &str) -> Result<SymId, Box<dyn Error>> {
        self.interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`").into())
    }
}

fn call_i64(ctx: &RefCell<RtContext>, bench: &CompiledBench, sym: SymId, n: usize) -> i64 {
    let mut rt = ctx.borrow_mut();
    let arg_res = OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0)));
    assert!(arg_res.is_ok(), "scalar arg error: {arg_res:?}");
    let Ok(arg) = arg_res else { return 0 };
    let out_res = bench.jit.call_by_name_owned(sym, &mut rt, &[&arg]);
    assert!(out_res.is_ok(), "JIT call error: {out_res:?}");
    let Ok(out) = out_res else { return 0 };
    let maybe_val = out.as_ref(&rt.heap).ok().and_then(|w| w.as_int());
    assert!(maybe_val.is_some(), "non-int JIT result");
    let rel_res = rt.heap.release(out);
    assert!(rel_res.is_ok(), "heap release error: {rel_res:?}");
    assert_eq!(rt.heap.live_objects(), 0, "heap leak after JIT call");
    maybe_val.unwrap_or(0)
}

#[test]
fn codec_fuse_4way_parity_and_stripped_elf_under_1mb() -> TestRes {
    run_4way_and_stripped_elf("codec_3stage_wire", CODEC_3STAGE_WIRE_SRC)?;
    run_4way_and_stripped_elf("codec_pmu_stream", CODEC_PMU_ZERO_ALLOC_SRC)
}

#[test]
fn codec_fuse_core0_pmu_zero_alloc_scaling_and_negative_controls() -> TestRes {
    let bench = CompiledBench::build()?;
    let stream_sym = bench.sym("stream_header_varint_fold")?;
    let trunc_sym = bench.sym("stream_truncated_early_exit")?;
    let ctx = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));

    let stream_rep = check_scaling(
        "codec_fuse_zero_alloc_stream",
        4_096,
        5,
        |n| n,
        |&n| black_box(call_i64(&ctx, &bench, stream_sym, n)),
    )?;
    stream_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    stream_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        stream_rep.work_ratio <= LINEAR_WORK_CAP,
        "stream work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        stream_rep.work_ratio
    );

    let trunc_rep = check_scaling(
        "codec_fuse_truncated_early_exit",
        4_097,
        5,
        |n| n,
        |&n| black_box(call_i64(&ctx, &bench, trunc_sym, n)),
    )?;
    trunc_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    trunc_rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        trunc_rep.work_ratio <= LINEAR_WORK_CAP,
        "truncated early-exit work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        trunc_rep.work_ratio
    );

    // Negative control A: sublinear O(log n) LCG rejected by Linear.
    let neg_sub = check_scaling(
        "codec_fuse_neg_sub_lcg",
        4_096,
        5,
        |n| n,
        |&n| {
            let steps = (n.ilog2() as usize) * 64;
            let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
            for i in 0..steps {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s)
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(neg_sub, Err(BenchError::WorkBelowMinimum { .. })),
        "expected WorkBelowMinimum for O(log n) control, got {neg_sub:?}"
    );

    // Negative control B: quadratic O(n^2) rejected by Linear.
    let neg_super = check_scaling(
        "codec_fuse_neg_quadratic",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            black_box(acc)
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(neg_super, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) control, got {neg_super:?}"
    );

    // Negative control C: unexpected heap allocation rejected by ExpectZero.
    let neg_alloc = check_scaling(
        "codec_fuse_neg_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?
    .assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(neg_alloc, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {neg_alloc:?}"
    );
    Ok(())
}
