//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `live_objects() == 0`),
//! Rust-vs-Selfhost lockstep checks, and Core-0 Hardware-PMU `1x -> 8x` scaling
//! (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls for the 7
//! foundational selfhost crates (`diag`, `domains`, `ds`, `hash`, `intern`,
//! `num`, `span`).

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport, black_box,
    check_scaling, check_scaling_allocating, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_diag::lookup_rule;
use zed_domains::{Bound, Interval};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_ds::BitSet;
use zed_hash::{Domain, FramedHasher};
use zed_intern::Interner;
use zed_num::{Int, IntWidth, dot_t1_58_2bit, pack_t1_58_2bit, pack_t1_58_base3};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};
use zed_span::LineIndex;

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_core7_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str) -> TestRes {
    let report =
        verify_differential_with_mode(name, src, &OracleConfig::default(), SyntaxMode::DotAssign)?;
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit =
        compile_source_with_mode(name, src, CompileConfig::default(), SyntaxMode::DotAssign)?;
    assert!(!unit.has_errors());
    if let Some(res) = unit.residual()
        && let Some(main_sym) = unit.interner.get("main")
    {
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
        let out = jit.call_by_name_owned(main_sym, &mut ctx, &[])?;
        assert!(ctx.heap.release(out).is_ok());
        assert_eq!(ctx.heap.live_objects(), 0);
    }

    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = true;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < MAX_STANDALONE_AOT_BYTES);
    let audit = check_standalone_elf(
        &bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    assert_eq!(audit.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    let elf_info = inspect_elf64(&bytes)?;
    assert!(elf_info.text_bytes > 0);
    eprintln!(
        "[core7_4way] {name}: 4-way={want}, stripped_elf={} B (< 1 MB), live_objects=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    eprintln!(
        "[core7_pmu] {} ({:?}): work={:.2}x ({}->{}), bytes={:?} ({}->{})",
        rep.name,
        rep.metric,
        rep.work_ratio,
        rep.work_small,
        rep.work_large,
        rep.bytes_ratio,
        rep.bytes_small,
        rep.bytes_large,
    );
    assert!(
        rep.assert_bytes(bytes).is_ok(),
        "bytes expectation {:?} failed for `{}`: {rep:?}",
        bytes,
        rep.name
    );
    assert!(
        rep.work_ratio <= max_work,
        "work ratio {:.2}x > {max_work:.2}x for `{}`",
        rep.work_ratio,
        rep.name
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(
            br <= max_bytes,
            "bytes ratio {:.2}x > {max_bytes:.2}x for `{}`",
            br,
            rep.name
        );
    }
}

#[test]
fn core7_packed_int_codecs_4way_parity_and_stripped_elf() -> TestRes {
    let codecs_src =
        fs::read_to_string(repo_root().join("zed/selfhost/num/packed_int_codecs.zed"))?;
    let driver = r#"
main() -> int {
  wa = [1, -1, 1, 1, -1, -1, 1, -1, 1, 1];
  wb = [1, 1, 1, -1, -1, 1, 1, -1, -1, 1];
  pa = match pack_i1_bipolar(wa) { (b is [int]) -> b, _ -> [] };
  pb = match pack_i1_bipolar(wb) { (b is [int]) -> b, _ -> [] };
  d1 = match xnor_popcount_dot_i1(pa, pb, wa.len) { (v is int) -> v, _ -> -999 };
  trits = [-1, 0, 1, -1, 1, 0, -1, 1, 1];
  acts = [10, 20, 30, 40, 50, 60, 70, 80, 90];
  pt2 = match pack_t1_58_2bit(trits) { (b is [int]) -> b, _ -> [] };
  dt2 = match dot_t1_58_2bit(pt2, acts) { (v is int) -> v, _ -> -999 };
  pt3 = match pack_t1_58_base3(trits) { (b is [int]) -> b, _ -> [] };
  ut3 = match unpack_t1_58_base3(pt3, trits.len) { (v is [int]) -> v, _ -> [] };
  d1 + dt2 + ut3.len
}
"#;
    let combined = format!("{codecs_src}\n{driver}");
    let rs_trits: [i8; 9] = [-1, 0, 1, -1, 1, 0, -1, 1, 1];
    let rs_acts: [i32; 9] = [10, 20, 30, 40, 50, 60, 70, 80, 90];
    let rs_pt2 = pack_t1_58_2bit(&rs_trits)?;
    assert_eq!(dot_t1_58_2bit(&rs_pt2, &rs_acts)?, 130);
    assert_eq!(pack_t1_58_base3(&rs_trits)?.len(), 2);
    assert_eq!(IntWidth::parse("t1_58"), Some(IntWidth::TernaryT158));
    audit_4way_and_stripped_elf("core7_packed_int_codecs", &combined, "int:141")
}

#[test]
fn pmu_core7_selfhost_packed_int_jit_linear_1x_to_8x() -> TestRes {
    let codecs_src =
        fs::read_to_string(repo_root().join("zed/selfhost/num/packed_int_codecs.zed"))?;
    let bench_src = format!(
        "{codecs_src}\n\
bench_t158(n: int) -> int {{\n\
  trits = loop i {{\n\
    initial .out: [int] = [];\n\
    while i < n;\n\
    out' = out.push((i mod 3) - 1);\n\
  }}.out;\n\
  acts = loop i {{\n\
    initial .out: [int] = [];\n\
    while i < n;\n\
    out' = out.push((i mod 7) + 1);\n\
  }}.out;\n\
  pt = match pack_t1_58_2bit(trits) {{ (b is [int]) -> b, _ -> [] }};\n\
  match dot_t1_58_2bit(pt, acts) {{ (v is int) -> v, _ -> -999 }}\n\
}}\n\
main() -> int = bench_t158(16);\n"
    );
    let unit = compile_source_with_mode(
        "core7_packed_int_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_t158")
        .ok_or("missing bench_t158")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep = check_scaling_allocating(
        "core7_selfhost_t158_jit_64_to_512",
        64,
        512,
        |n| OwnedWord::int(n as i64),
        |arg| {
            let mut ctx = RtContext::new(DEFAULT_STACK_LIMIT);
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[arg]) {
                let live = ctx.heap.release(out).is_ok() && ctx.heap.live_objects() == 0;
                assert!(live);
                keep(&live);
            }
        },
    )?;
    assert_scaling(&rep, BytesExpectation::MustAllocate, PREFERRED_RATIO, 10.5);
    Ok(())
}

#[test]
fn pmu_core7_all_seven_crates_1x_to_8x_and_negative_controls() -> TestRes {
    // 1. diag: O(1) ExpectZero catalog lookup (including W_DEPRECATED_FILTER).
    let diag_rep = check_scaling(
        "core7_diag_catalog_lookup_o1",
        64,
        512,
        |n| n,
        |&n| {
            let mut hits = 0usize;
            for _ in 0..256 {
                let code = if (n & 1) == 0 {
                    "W_DEPRECATED_FILTER"
                } else {
                    "W_WHERE_MATCH_EMPTY"
                };
                if lookup_rule(black_box(code)).is_some() {
                    hits += 1;
                }
            }
            keep(&hits);
        },
    )?;
    assert_scaling(&diag_rep, BytesExpectation::ExpectZero, 1.5, 1.5);

    // 2. domains + ds + hash + intern + num + span: 1x -> 8x linear workload.
    let linear_rep = check_scaling_allocating(
        "core7_foundations_64_to_512",
        64,
        512,
        |n| (n, "alpha beta gamma delta\n".repeat(n)),
        |(n, src)| {
            let li = LineIndex::new(src);
            let mut h = FramedHasher::new(Domain::Module);
            let mut it = Interner::new();
            let mut bs = BitSet::with_capacity(*n);
            let mut iv = Interval::closed(Bound::Finite(Int::from(0)), Bound::Finite(Int::from(1)));
            for i in 0..*n {
                h.write_u64(i as u64);
                bs.insert(i);
                let sym = it.intern(if (i & 1) == 0 { "alpha" } else { "beta" });
                iv = iv.join(&Interval::closed(
                    Bound::Finite(Int::from(i as i64)),
                    Bound::Finite(Int::from(i as i64 + 1)),
                ));
                keep(&sym);
            }
            let d = h.finish();
            keep(&(
                li.line_count(),
                bs.count_ones(),
                d.as_bytes()[0],
                iv.is_top(),
            ));
        },
    )?;
    assert_scaling(
        &linear_rep,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    // 3. Fail-closed negative controls: O(n^2) work limit & ExpectZero allocation violation.
    let quad = check_scaling(
        "core7_neg_quadratic_trap",
        32,
        256,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i ^ j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { .. })));

    let alloc_rep = check_scaling_allocating(
        "core7_neg_unexpected_alloc",
        64,
        512,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v.len());
        },
    )?;
    assert!(matches!(
        alloc_rep.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    Ok(())
}
