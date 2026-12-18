//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! for zero-allocation `O(1)` constant-map & `BiMap.inv` LUT / range / affine
//! lowering (`const_map_lower*.rs`).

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
        let dir = std::env::temp_dir().join(format!(
            "zed_const_map_lut_{tag}_{}_{id}",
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

const FOURWAY_CONST_LUT_SRC: &str = r#"
local DENSE_ZERO = { 0 -> 10, 1 -> 20, 2 -> 30, 3 -> 40, 4 -> 50, 5 -> 60 };
local OFFSET_RNG = { 100 -> 0, 101 -> 1, 102 -> 2, 103 -> 3, 104 -> 4, 105 -> 5 };
local TAG_BIMAP = { #alpha <-> 10, #beta <-> 11, #gamma <-> 12, #delta <-> 13 };

@cryptosafe
ct_lookup(k: int) -> int {
  m = { 0 -> 7, 1 -> 11, 2 -> 13, 3 -> 17 };
  m[k] else #outOfBounds -> 0
}

main() -> int {
  a = DENSE_ZERO[3];
  b = DENSE_ZERO[99] else #notFound -> 5;
  c = if 103 in OFFSET_RNG then 1 else 0;
  d = if 99 in OFFSET_RNG then 100 else 0;
  e = OFFSET_RNG[104];
  f = TAG_BIMAP[#gamma];
  g = match TAG_BIMAP.inv[11] { #alpha -> 1, #beta -> 2, #gamma -> 3, #delta -> 4 };
  h = if TAG_BIMAP.inv.contains(13) then 1 else 0;
  i = ct_lookup(2);
  a + b + c + d + e + f + g + h + i
}
"#;

const PMU_LUT_BENCH_SRC: &str = r#"
local OFFSET_LUT = {
  100 -> 11, 101 -> 22, 102 -> 33, 103 -> 44,
  104 -> 55, 105 -> 66, 106 -> 77, 107 -> 88
};
local TAG_BIMAP = {
  #t0 <-> 0, #t1 <-> 1, #t2 <-> 2, #t3 <-> 3,
  #t4 <-> 4, #t5 <-> 5, #t6 <-> 6, #t7 <-> 7
};

dense_range_lut_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  k = 100 + (i mod 8);
  hit = if k in OFFSET_LUT then 1 else 0;
  v = OFFSET_LUT[k] else #notFound -> 0;
  acc' = acc + hit + v;
}.acc;

bimap_inv_lut_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  code = i mod 8;
  tag = TAG_BIMAP.inv[code];
  back = TAG_BIMAP[tag];
  has = if TAG_BIMAP.inv.contains(code) then 1 else 0;
  acc' = acc + back + has;
}.acc;

main() -> int = dense_range_lut_loop(8) + bimap_inv_lut_loop(8);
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
        "CONST_LUT_4WAY {name}: bytes={} text={} debug={} result={want_surface}",
        bytes.len(),
        elf_info.text_bytes,
        audit.debug_bytes
    );
    Ok(())
}

#[test]
fn fourway_parity_const_map_offset_range_bimap_and_cryptosafe() -> TestRes {
    // 40 + 5 + 1 + 0 + 4 + 12 + 2 + 1 + 13 = 78
    run_4way_and_stripped_elf("const_map_bimap_lut", FOURWAY_CONST_LUT_SRC, "int:78", "78")
}

struct CompiledLutBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledLutBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "const_map_lut_pmu.zed",
            PMU_LUT_BENCH_SRC,
            CompileConfig::default(),
            DotAssign,
        )?;
        assert!(!unit.has_errors(), "unexpected compile errors in PMU bench");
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

fn call_prebuilt_i64(
    ctx_cell: &RefCell<RtContext>,
    bench: &CompiledLutBench,
    sym: SymId,
    arg: &OwnedWord,
) -> i64 {
    let mut ctx = ctx_cell.borrow_mut();
    let mut out_val: i64 = -1;
    let mut err_msg: Option<String> = None;
    match bench.jit.call_by_name_owned(sym, &mut ctx, &[arg]) {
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
    }
    assert_eq!(err_msg, None, "JIT call failed");
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after JIT call");
    out_val
}

#[test]
fn pmu_dense_offset_lut_and_bimap_inv_zero_alloc() -> TestRes {
    let bench = CompiledLutBench::build()?;
    let ctx_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let arg8 = OwnedWord::from_scalar(Word::int(8))?;

    let sym_dense = bench.sym("dense_range_lut_loop")?;
    // 8 hits + (11+22+33+44+55+66+77+88 = 396) = 404.
    assert_eq!(call_prebuilt_i64(&ctx_cell, &bench, sym_dense, &arg8), 404);
    let rep_dense = check_scaling(
        "dense_offset_range_lut",
        4_096,
        5,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))).ok(),
        |arg_opt| {
            arg_opt.as_ref().map_or(0, |a| {
                black_box(call_prebuilt_i64(&ctx_cell, &bench, sym_dense, a))
            })
        },
    )?;
    rep_dense.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_dense.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_dense.work_ratio <= LINEAR_WORK_CAP,
        "dense_range_lut_loop ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep_dense.work_ratio
    );

    let sym_bimap = bench.sym("bimap_inv_lut_loop")?;
    // (0..=7 sum = 28) + 8 = 36.
    assert_eq!(call_prebuilt_i64(&ctx_cell, &bench, sym_bimap, &arg8), 36);
    let rep_bimap = check_scaling(
        "bimap_inv_lut",
        4_096,
        5,
        |n| OwnedWord::from_scalar(Word::int(i64::try_from(n).unwrap_or(0))).ok(),
        |arg_opt| {
            arg_opt.as_ref().map_or(0, |a| {
                black_box(call_prebuilt_i64(&ctx_cell, &bench, sym_bimap, a))
            })
        },
    )?;
    rep_bimap.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep_bimap.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep_bimap.work_ratio <= LINEAR_WORK_CAP,
        "bimap_inv_lut_loop ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep_bimap.work_ratio
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "const_lut_neg_quadratic",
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
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) control, got {quad_res:?}"
    );

    let sub_res = check_scaling(
        "const_lut_neg_sublinear",
        4_096,
        5,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..256 {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            black_box(s ^ (n as u64))
        },
    )
    .and_then(|r| r.assert_work(WorkExpectation::Linear { min_ratio: 4.0 }));
    assert!(
        matches!(sub_res, Err(BenchError::WorkBelowMinimum { .. })),
        "expected WorkBelowMinimum for O(1) LCG control, got {sub_res:?}"
    );

    let alloc = check_scaling(
        "const_lut_neg_alloc",
        64,
        5,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len())
        },
    )?;
    let alloc_res = alloc.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(alloc_res, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation on ExpectZero control, got {alloc_res:?}"
    );
    Ok(())
}
