//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! JIT == stripped AOT ELF < 1 MB`), duplicate key/value rejection, and Core-0
//! Hardware-PMU `1x -> 8x` scaling for top-level `local` and public R1 `BiMap`
//! constants (`{ k <-> v }`, `M[k]`, `M.inv[v]`, `M.inv.inv[k]`).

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
            "zed_r1_bimap_const_{tag}_{}_{id}",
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

const LOCAL_AND_PUBLIC_BIMAP_SRC: &str = r#"
local TAGS = { #a <-> 1, #b <-> 2, #c <-> 3, #d <-> 4 };
PUB_CODES = { #ok <-> 200, #notFound <-> 404, #err <-> 500 };

encode_local(k: #a | #b | #c | #d) -> 1 | 2 | 3 | 4 = TAGS[k];
decode_local(v: 1 | 2 | 3 | 4) -> #a | #b | #c | #d = TAGS.inv[v];

main() -> int {
  f = encode_local(#c);
  r = match decode_local(2) { #a -> 10, #b -> 20, #c -> 30, #d -> 40 };
  d = TAGS.inv.inv[#d];
  c1 = if TAGS.contains(#a) then 1 else 0;
  c2 = if TAGS.inv.contains(4) then 1 else 0;
  p = PUB_CODES[#ok];
  q = match PUB_CODES.inv[500] { #ok -> 1, #notFound -> 2, #err -> 3 };
  f + r + d + c1 + c2 + p + q + TAGS.len + TAGS.keys.len + TAGS.values.len
}
"#;

const PMU_LOCAL_BIMAP_SRC: &str = r#"
local TAGS = { #a <-> 1, #b <-> 2, #c <-> 3, #d <-> 4 };

local_bimap_lookup_loop(n: int) -> int = loop i {
  initial .acc = 0;
  while i < n;
  k = match i mod 4 { 0 -> #a, 1 -> #b, 2 -> #c, _ -> #d };
  code = TAGS[k];
  back = TAGS.inv[code];
  inc = match back { #a -> 1, #b -> 2, #c -> 3, #d -> 4 };
  acc' = acc + code + inc;
}.acc;

main() -> int = local_bimap_lookup_loop(8);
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
        "R1_BIMAP_4WAY {name}: bytes={} text={} debug={} result={want_surface}",
        bytes.len(),
        elf_info.text_bytes,
        audit.debug_bytes
    );
    Ok(())
}

#[test]
fn fourway_parity_local_and_public_r1_bimap_constants() -> TestRes {
    // 3 + 20 + 4 + 1 + 1 + 200 + 3 + 4 + 4 + 4 = 244
    run_4way_and_stripped_elf(
        "r1_bimap_local_pub",
        LOCAL_AND_PUBLIC_BIMAP_SRC,
        "int:244",
        "244",
    )
}

#[test]
fn local_bimap_duplicate_key_and_value_rejected() -> TestRes {
    let dup_key = "local TAGS = { #a <-> 1, #a <-> 2 };\nmain() -> int = TAGS[#a];\n";
    let dup_val = "local TAGS = { #a <-> 1, #b <-> 1 };\nmain() -> int = TAGS[#a];\n";
    for (label, src) in [("dup_key", dup_key), ("dup_val", dup_val)] {
        let unit = compile_source_with_mode(label, src, CompileConfig::default(), DotAssign)?;
        assert!(
            unit.has_errors(),
            "{label}: expected compile error on duplicate BiMap entry"
        );
    }
    Ok(())
}

struct CompiledLocalBench {
    jit: JitModule,
    interner: Interner,
}

impl CompiledLocalBench {
    fn build() -> Result<Self, Box<dyn Error>> {
        let mut unit = compile_source_with_mode(
            "r1_bimap_pmu.zed",
            PMU_LOCAL_BIMAP_SRC,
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
    bench: &CompiledLocalBench,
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
fn pmu_local_const_bimap_forward_and_inv_zero_alloc() -> TestRes {
    let bench = CompiledLocalBench::build()?;
    let sym = bench.sym("local_bimap_lookup_loop")?;
    let ctx_cell = RefCell::new(RtContext::new(DEFAULT_STACK_LIMIT));
    let arg8 = OwnedWord::from_scalar(Word::int(8))?;
    // Two cycles of (1+1)+(2+2)+(3+3)+(4+4) = 40.
    assert_eq!(call_prebuilt_i64(&ctx_cell, &bench, sym, &arg8), 40);

    let rep = check_scaling(
        "local_const_bimap_forward_inv",
        4_096,
        5,
        |n| {
            let v = i64::try_from(n).unwrap_or(0);
            OwnedWord::from_scalar(Word::int(v)).ok()
        },
        |arg_opt| {
            if let Some(arg) = arg_opt {
                black_box(call_prebuilt_i64(&ctx_cell, &bench, sym, arg))
            } else {
                0
            }
        },
    )?;
    rep.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    rep.assert_bytes(BytesExpectation::ExpectZero)?;
    assert!(
        rep.work_ratio <= LINEAR_WORK_CAP,
        "local_bimap_lookup_loop work ratio {:.2}x exceeded {LINEAR_WORK_CAP:.2}x",
        rep.work_ratio
    );
    eprintln!(
        "R1_BIMAP_PMU local_const: ratio={:.2}x bytes=({:?}->{:?}) work=({}->{}) metric={:?}",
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
        "r1_bimap_neg_quadratic",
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
        "r1_bimap_neg_sublinear",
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
        "r1_bimap_neg_alloc",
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
