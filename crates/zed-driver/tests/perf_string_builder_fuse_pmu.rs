//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! for `string_builder_fuse` (`Theta` string builder + multi-way concat chains).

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
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, build_aot,
    compile_source_with_mode, format_word_surface, inspect_elf64, verify_differential_with_mode,
};
use zed_intern::{Interner, SymId};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_syntax::SyntaxMode::DotAssign;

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
        let dir =
            std::env::temp_dir().join(format!("zed_sbf_4way_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const FOURWAY_THETA_BUILDER_SRC: &str = r#"
build_log(n: int) -> Utf8String = loop i {
  initial .acc = "hdr:";
  while i < n;
  seg = if i mod 2 == 0 then "αβ," else "γδ;";
  acc' = acc ++ seg;
}.acc;

main() -> int {
  s = build_log(4);
  if s == "hdr:αβ,γδ;αβ,γδ;" then s.byte_len else -1
}
"#;

const FOURWAY_CONCAT_CHAIN_SRC: &str = r#"
join5(a: Utf8String, b: Utf8String, c: Utf8String, d: Utf8String, e: Utf8String) -> Utf8String =
  "" ++ a ++ "" ++ b ++ "-" ++ c ++ d ++ e ++ "";

main() -> int {
  s = join5("zed", "pl", "opt", "2026", "!");
  if s == "zedpl-opt2026!" then s.len else -1
}
"#;

const FOURWAY_CRYPTOSAFE_SRC: &str = r#"
@cryptosafe
ct_concat(a: Utf8String, b: Utf8String, c: Utf8String) -> Utf8String = a ++ b ++ c;

main() -> int {
  s = ct_concat("sec", "ret", "99");
  if s == "secret99" then s.len else -1
}
"#;

const PMU_BENCH_SRC: &str = r#"
theta_build_len(n: int) -> int {
  s = loop i {
    initial .acc = "";
    while i < n;
    chunk = if i mod 2 == 0 then "abcd" else "efgh";
    acc' = acc ++ chunk;
  }.acc;
  s.len
}

chain_concat_len(n: int) -> int = loop i {
  initial .total = 0;
  while i < n;
  p = if i mod 2 == 0 then "aa" else "bb";
  s = "" ++ p ++ ":" ++ "mid" ++ ":" ++ p ++ "!";
  total' = total + s.len;
}.total;

main() -> int = theta_build_len(16) + chain_concat_len(16);
"#;

fn run_4way_and_stripped_elf(
    name: &str,
    src: &str,
    want_canonical: &str,
    want_surface: &str,
) -> TestRes {
    let report = verify_differential_with_mode(name, src, &OracleConfig::default(), DotAssign)?;
    assert_eq!(
        report.kernel_canonical, want_canonical,
        "{name}: kernel mismatch"
    );
    assert_eq!(
        report.jit_pre_pe_canonical, want_canonical,
        "{name}: pre-PE JIT mismatch"
    );
    assert_eq!(
        report.jit_post_pe_canonical, want_canonical,
        "{name}: post-PE JIT mismatch"
    );
    assert_eq!(report.aot_canonical, want_canonical, "{name}: AOT mismatch");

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
    assert_eq!(rendered, want_surface, "{name}: JIT surface mismatch");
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
        "SBF_4WAY {name}: bytes={} text={} debug={} result={want_surface}",
        bytes.len(),
        elf_info.text_bytes,
        audit.debug_bytes
    );
    Ok(())
}

#[test]
fn fourway_parity_theta_string_builder_utf8_and_stripped_elf() -> TestRes {
    // "hdr:" (4) + 4 * (2-byte Greek * 2 + 1 ASCII = 5) = 24 bytes
    run_4way_and_stripped_elf("sbf_theta_utf8", FOURWAY_THETA_BUILDER_SRC, "int:24", "24")
}

#[test]
fn fourway_parity_concat_chain_and_stripped_elf() -> TestRes {
    // "zedpl-opt2026!" = 14 bytes
    run_4way_and_stripped_elf("sbf_concat_chain", FOURWAY_CONCAT_CHAIN_SRC, "int:14", "14")
}

#[test]
fn fourway_parity_cryptosafe_concat_and_stripped_elf() -> TestRes {
    // "secret99" = 8 bytes
    run_4way_and_stripped_elf("sbf_cryptosafe", FOURWAY_CRYPTOSAFE_SRC, "int:8", "8")
}

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "sbf_pmu_bench.zed",
            PMU_BENCH_SRC,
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

fn call_i64(
    ctx: &mut RtContext,
    bench: &CompiledBench,
    sym: SymId,
    arg: Option<&OwnedWord>,
) -> i64 {
    let mut out_val: i64 = -1;
    if let Some(a) = arg
        && let Ok(out) = bench.jit.call_by_name_owned(sym, ctx, &[a])
    {
        if let Ok(w) = out.as_ref(&ctx.heap)
            && let Some(v) = w.as_int()
        {
            out_val = v;
        }
        let _ = ctx.heap.release(out);
    }
    out_val
}

#[test]
fn pmu_theta_string_builder_scales_linearly_not_quadratically() -> TestRes {
    let bench = CompiledBench::build()?;
    let sym = bench.sym("theta_build_len")?;
    let rep = check_scaling(
        "sbf_theta_builder_linear",
        2048,
        5,
        |n| {
            let arg = i64::try_from(n)
                .ok()
                .and_then(|v| OwnedWord::from_scalar(Word::int(v)).ok());
            (RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)), arg, n)
        },
        |(ctx_cell, arg, n)| {
            let mut ctx = ctx_cell.borrow_mut();
            let got = call_i64(&mut ctx, &bench, sym, arg.as_ref());
            assert_eq!(got, (*n as i64) * 4);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(got);
        },
    )?;
    eprintln!(
        "SBF_PMU theta_builder: work_ratio={:.2}x bytes=({}->{}) bytes_ratio={:?} work=({}->{}) metric={:?}",
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "theta builder work_ratio {:.2}x exceeded {:.2}x cap (quadratic regression?)",
        rep.work_ratio,
        LINEAR_WORK_CAP
    );
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    let bytes_ratio = rep.bytes_ratio.ok_or("missing bytes_ratio")?;
    assert!(
        bytes_ratio <= LINEAR_WORK_CAP,
        "theta builder bytes_ratio {bytes_ratio:.2}x exceeded {LINEAR_WORK_CAP:.2}x cap"
    );
    Ok(())
}

#[test]
fn pmu_concat_chain_scales_linearly() -> TestRes {
    let bench = CompiledBench::build()?;
    let sym = bench.sym("chain_concat_len")?;
    let rep = check_scaling(
        "sbf_concat_chain_linear",
        256,
        5,
        |n| {
            let arg = i64::try_from(n)
                .ok()
                .and_then(|v| OwnedWord::from_scalar(Word::int(v)).ok());
            (RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT)), arg, n)
        },
        |(ctx_cell, arg, n)| {
            let mut ctx = ctx_cell.borrow_mut();
            let got = call_i64(&mut ctx, &bench, sym, arg.as_ref());
            assert_eq!(got, (*n as i64) * 10);
            assert_eq!(ctx.heap.live_objects(), 0);
            black_box(got);
        },
    )?;
    eprintln!(
        "SBF_PMU concat_chain: work_ratio={:.2}x bytes=({}->{}) bytes_ratio={:?} work=({}->{}) metric={:?}",
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.bytes_ratio,
        rep.work_small,
        rep.work_large,
        rep.metric
    );
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "concat chain work_ratio {:.2}x exceeded {:.2}x cap",
        rep.work_ratio,
        LINEAR_WORK_CAP
    );
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    // 1. neg_super: O(n^2) work must fail Linear work check with WorkLimitExceeded.
    let super_rep = check_scaling(
        "sbf_neg_super",
        64,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    s = s.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(s);
        },
    );
    assert!(
        matches!(super_rep, Err(BenchError::WorkLimitExceeded { .. })),
        "neg_super must fail with WorkLimitExceeded, got {super_rep:?}"
    );

    // 2. neg_sub: O(1) LCG work must fail Linear work check with WorkBelowMinimum.
    let sub_rep = check_scaling(
        "sbf_neg_sub",
        256,
        3,
        |n| n,
        |&n| {
            let mut s: u64 = (n as u64) | 1;
            for i in 0..1024_usize {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s);
        },
    )?;
    assert!(
        matches!(
            sub_rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }),
            Err(BenchError::WorkBelowMinimum { .. })
        ),
        "neg_sub must fail with WorkBelowMinimum, got {sub_rep:?}"
    );

    // 3. neg_alloc: allocating closure must fail ExpectZero with UnexpectedAllocation.
    let alloc_rep = check_scaling(
        "sbf_neg_alloc",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v);
        },
    )?;
    assert!(
        matches!(
            alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "neg_alloc must fail with UnexpectedAllocation, got {alloc_rep:?}"
    );
    Ok(())
}
