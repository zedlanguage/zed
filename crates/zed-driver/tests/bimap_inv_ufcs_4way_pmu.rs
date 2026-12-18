//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`) and Core-0 Hardware-PMU `1x -> 8x` scaling
//! for first-class `BiMap` (`K <-> V`, `.inv`, `.inv.inv`, UFCS non-shadowing).

#![forbid(unsafe_code)]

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
            std::env::temp_dir().join(format!("zed_bimap_4way_{tag}_{}_{id}", std::process::id()));
        fs::create_dir_all(&dir)?;
        Ok(Self(dir))
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const FOURWAY_CONST_SRC: &str = r#"
struct Wrapper { v: int }
inv(w: Wrapper) -> int = w.v * 10;

OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };

take_morph(m: Map(#add | #sub | #mul | #div, 1 | 2 | 3 | 4)) -> 1 | 2 | 3 | 4 | #notFound = m[#mul];

main() -> int {
  f = OPS[#add];
  r = match OPS.inv[2] { #add -> 10, #sub -> 20, #mul -> 30, #div -> 40 };
  d = OPS.inv.inv[#div];
  c1 = if OPS.contains(#sub) then 1 else 0;
  c2 = if OPS.inv.contains(3) then 1 else 0;
  w = Wrapper(v: 7).inv;
  m = take_morph(OPS) else #notFound -> 0;
  f + r + d + c1 + c2 + w + m + OPS.len + OPS.count + OPS.keys.len + OPS.values.len
}
"#;

const FOURWAY_DYNAMIC_SRC: &str = r#"
make_pair_sum(x: int, y: int) -> int {
  m = { #a <-> x, #b <-> y };
  k1 = match m.inv[y] { #a -> 10, #b -> 20, #notFound -> -1 };
  k2 = match m.inv[999] { #a -> 10, #b -> 20, #notFound -> 5 };
  v1 = m.inv.inv[#a] else #notFound -> -100;
  k3 = match m.inv.inv.inv[x] { #a -> 7, #b -> 8, #notFound -> -1 };
  k1 + k2 + v1 + k3 + m.len + m.keys.len + m.values.len
}

main() -> int = make_pair_sum(100, 200);
"#;

const PMU_BENCH_SRC: &str = r#"
OPS = { #add <-> 1, #sub <-> 2, #mul <-> 3, #div <-> 4 };

const_bimap_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  op = match i mod 4 { 0 -> #add, 1 -> #sub, 2 -> #mul, _ -> #div };
  code = OPS[op];
  back = OPS.inv[code];
  inc = match back { #add -> 1, #sub -> 2, #mul -> 3, #div -> 4 };
  acc' = acc + code + inc;
}.acc;

dyn_bimap_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  k0 = i * 2 + 1;
  k1 = i * 2 + 2;
  m = { #a <-> k0, #b <-> k1 };
  hit = match m.inv[k1] { #a -> 1, #b -> 2, #notFound -> 0 };
  acc' = acc + hit;
}.acc;

main() -> int = const_bimap_loop(8) + dyn_bimap_loop(8);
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
        "BIMAP_4WAY {name}: bytes={} text={} debug={} result={want_surface}",
        bytes.len(),
        elf_info.text_bytes,
        audit.debug_bytes
    );
    Ok(())
}

#[test]
fn fourway_parity_const_bimap_ufcs_and_stripped_elf() -> TestRes {
    // 1 + 20 + 4 + 1 + 1 + 70 + 3 + 4 + 4 + 4 + 4 = 116
    run_4way_and_stripped_elf("bimap_const_ufcs", FOURWAY_CONST_SRC, "int:116", "116")
}

#[test]
fn fourway_parity_dynamic_bimap_inv_and_stripped_elf() -> TestRes {
    // 20 + 5 + 100 + 7 + 2 + 2 + 2 = 138
    run_4way_and_stripped_elf("bimap_dynamic_inv", FOURWAY_DYNAMIC_SRC, "int:138", "138")
}

struct CompiledBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "bimap_pmu_bench.zed",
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

fn call_i64(ctx: &mut RtContext, bench: &CompiledBench, sym: SymId, n: usize) -> i64 {
    let mut err_msg: Option<String> = None;
    let mut out_val: i64 = -1;
    let arg_res = i64::try_from(n)
        .map_err(|e| e.to_string())
        .and_then(|v| OwnedWord::from_scalar(Word::int(v)).map_err(|e| e.to_string()));
    match arg_res {
        Ok(arg) => match bench.jit.call_by_name_owned(sym, ctx, &[&arg]) {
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
    assert_eq!(ctx.heap.live_objects(), 0, "heap leak after JIT call");
    out_val
}

#[test]
fn pmu_const_bimap_forward_and_inv_loop_zero_alloc() -> TestRes {
    let bench = CompiledBench::build()?;
    let sym = bench.sym("const_bimap_loop")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    // For n=8: two full cycles of (1+1)+(2+2)+(3+3)+(4+4) = 2*20 = 40.
    assert_eq!(call_i64(&mut ctx, &bench, sym, 8), 40);

    let rep = check_scaling(
        "const_bimap_forward_and_inv",
        4_096,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, sym, n)),
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "const_bimap_loop work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    eprintln!(
        "BIMAP_PMU const_bimap_loop: ratio={:.2}x bytes=({:?}->{:?}) work=({}->{}) metric={:?}",
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.work_small,
        rep.work_large,
        rep.metric
    );
    Ok(())
}

#[test]
fn pmu_dynamic_bimap_build_and_inv_lookup_linear() -> TestRes {
    let bench = CompiledBench::build()?;
    let sym = bench.sym("dyn_bimap_loop")?;
    let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
    assert_eq!(call_i64(&mut ctx, &bench, sym, 8), 16);

    let rep = check_scaling(
        "dyn_bimap_build_and_inv",
        256,
        5,
        |n| n,
        |&n| black_box(call_i64(&mut ctx, &bench, sym, n)),
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::MustAllocate)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "dyn_bimap_loop work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    eprintln!(
        "BIMAP_PMU dyn_bimap_loop: ratio={:.2}x bytes=({:?}->{:?}) work=({}->{}) metric={:?}",
        rep.work_ratio,
        rep.bytes_small,
        rep.bytes_large,
        rep.work_small,
        rep.work_large,
        rep.metric
    );
    Ok(())
}

#[test]
fn pmu_negative_controls_fail_closed() -> TestRes {
    let quad_res = check_scaling(
        "bimap_neg_quadratic",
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

    let alloc = check_scaling(
        "bimap_neg_alloc",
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
