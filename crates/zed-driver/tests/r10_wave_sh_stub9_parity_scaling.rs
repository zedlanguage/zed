//! Wave SH-STUB-9 verification suite:
//! 1. Lockstep `float_diff_is_empty` 4x4 cross-precision Rust-vs-Zed differential parity + 4-way
//!    stripped AOT ELF (< 1 MB, 0 debug bytes, 0 compiler symbols, 0 RC leaks).
//! 2. Pure-Zed `zed/selfhost/rt/` upgraded mirrors 4-way differential parity + stripped AOT ELF.
//! 3. Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed negative controls.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, PREFERRED_RATIO,
    WorkExpectation, black_box, check_scaling, check_scaling_fresh, keep,
};
use zed_driver::{
    BuildConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig, RunConfig, SyntaxMode,
    build_workspace_aot, inspect_elf64, link_workspace_to_source, load_workspace_from_file,
    run_workspace_jit, verify_differential_with_mode,
};
use zed_types::{FloatDomain, FloatKind, float_diff_is_empty};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
const PMU_RUNS: usize = 5;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct StagedWorkspace {
    root: PathBuf,
}

impl StagedWorkspace {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let root =
            std::env::temp_dir().join(format!("zed-stub9-{tag}-{}-{seq}", std::process::id()));
        fs::create_dir_all(&root)?;
        let selfhost = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../zed/selfhost");
        fs::copy(selfhost.join("zed.manifest"), root.join("zed.manifest"))?;
        for src in zed_files(&selfhost)? {
            let dst = root.join(src.strip_prefix(&selfhost)?);
            fs::create_dir_all(dst.parent().ok_or("no parent dir")?)?;
            fs::copy(src, dst)?;
        }
        Ok(Self { root })
    }

    fn write_entry(&self, name: &str, src: &str) -> Result<PathBuf, Box<dyn Error>> {
        let path = self.root.join(name);
        fs::write(&path, src)?;
        Ok(path)
    }
}

impl Drop for StagedWorkspace {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.root);
    }
}

fn zed_files(dir: &Path) -> Result<Vec<PathBuf>, Box<dyn Error>> {
    let mut out = Vec::new();
    for entry in fs::read_dir(dir)? {
        let path = entry?.path();
        if path.is_dir() {
            out.extend(zed_files(&path)?);
        } else if path.extension().is_some_and(|e| e == "zed") {
            out.push(path);
        }
    }
    out.sort();
    Ok(out)
}

fn dot_pkg_config() -> PackageConfig {
    PackageConfig {
        syntax_mode: SyntaxMode::DotAssign,
        ..PackageConfig::default()
    }
}

fn verify_four_way_and_elf(tag: &str, entry: &Path, expected_surface: &str) -> TestRes {
    let jit = run_workspace_jit(entry, dot_pkg_config(), &RunConfig::default(), None)?;
    assert_eq!(jit.live_objects, 0, "Perceus RC leak in `{tag}`");
    assert_eq!(
        jit.surface, expected_surface,
        "JIT surface mismatch in `{tag}`"
    );

    let loaded = load_workspace_from_file(entry, &dot_pkg_config())?;
    assert!(!loaded.has_errors(), "workspace load errors in `{tag}`");
    let linked = link_workspace_to_source(&loaded);
    let rep = verify_differential_with_mode(
        tag,
        &linked,
        &OracleConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert_eq!(rep.max_check_executions, 1);
    assert_eq!(rep.kernel_canonical, rep.jit_pre_pe_canonical);
    assert_eq!(rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical);
    assert_eq!(rep.jit_post_pe_canonical, rep.aot_canonical);
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: AOT ELF {} B >= 1 MB",
        rep.aot_size_bytes,
    );

    let bin_path = entry.with_extension("aot_bin");
    let _built = build_workspace_aot(entry, dot_pkg_config(), &BuildConfig::new(&bin_path))?;
    let elf = inspect_elf64(&fs::read(&bin_path)?)?;
    assert!(
        elf.total_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: stripped ELF {} B >= 1 MB",
        elf.total_bytes,
    );
    assert_eq!(
        elf.debug_bytes, 0,
        "{tag}: stripped AOT ELF has debug bytes"
    );
    let forbidden = ["zed_syntax", "zed_check", "cranelift"];
    let bad_syms: Vec<&str> = elf
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .filter(|n| forbidden.iter().any(|c| n.contains(c)))
        .collect();
    assert!(
        bad_syms.is_empty(),
        "{tag}: compiler symbols leaked: {bad_syms:?}"
    );
    eprintln!(
        "{tag}: 4-way PASS, stripped AOT ELF = {} B (< 1 MB), debug = 0 B, compiler syms = 0, live_objects = 0",
        elf.total_bytes,
    );
    Ok(())
}

#[test]
fn t01_float_diff_is_empty_4x4_rust_vs_zed_parity() -> TestRes {
    let kinds = [
        FloatKind::F16,
        FloatKind::Bf16,
        FloatKind::F32,
        FloatKind::F64,
    ];
    let mut rust_bits = String::new();
    for &k1 in &kinds {
        for &k2 in &kinds {
            let t1 = FloatDomain::top(k1);
            let t2 = FloatDomain::top(k2);
            let n1 = FloatDomain::from_key_range(k1, None, true);
            let n2 = FloatDomain::from_key_range(k2, None, true);
            let c1 = float_diff_is_empty(&[t1], &[t2]);
            let c2 = float_diff_is_empty(&[n1], &[n2]);
            let c3 = float_diff_is_empty(&[t1, n2], &[t1]);
            let c4 = float_diff_is_empty(&[t1, t2], &[t1, t2]);
            assert_eq!(c1, k1 == k2, "top({k1:?}) - top({k2:?})");
            assert_eq!(c2, k1 == k2, "nan({k1:?}) - nan({k2:?})");
            assert_eq!(c3, k1 == k2, "(top({k1:?}) | nan({k2:?})) - top({k1:?})");
            assert!(
                c4,
                "(top({k1:?}) | top({k2:?})) - (top({k1:?}) | top({k2:?}))"
            );
            for b in [c1, c2, c3, c4] {
                rust_bits.push(if b { '1' } else { '0' });
            }
        }
    }
    let expected = format!("{rust_bits:?}");

    let zed_src = r#"//! 4x4 cross-precision `float_diff_is_empty` parity driver.
import types.float_domain.{FloatDomain, FloatKind, float_domain_from_key_range, float_domain_top};
import types.float_domain_ops.{float_diff_is_empty};

local nan_dom(k: FloatKind) -> FloatDomain {
  float_domain_from_key_range(k, #none, true)
}

local bit(b: bool) -> Utf8String {
  if b { "1" } else { "0" }
}

main() -> Utf8String {
  ks: [FloatKind] = [#f16, #bf16, #f32, #f64];
  loop {
    initial i = 0;
    initial .out = "";
    while i < 4;
    k1 = ks[i] else #outOfBounds -> #f64;
    inner = loop {
      initial j = 0;
      initial .acc = out;
      while j < 4;
      k2 = ks[j] else #outOfBounds -> #f64;
      t1 = float_domain_top(k1);
      t2 = float_domain_top(k2);
      n1 = nan_dom(k1);
      n2 = nan_dom(k2);
      c1 = float_diff_is_empty([t1], [t2]);
      c2 = float_diff_is_empty([n1], [n2]);
      c3 = float_diff_is_empty([t1, n2], [t1]);
      c4 = float_diff_is_empty([t1, t2], [t1, t2]);
      acc' = acc ++ bit(c1) ++ bit(c2) ++ bit(c3) ++ bit(c4);
      j' = j + 1;
    };
    out' = inner.acc;
    i' = i + 1;
  }.out
}
"#;
    let ws = StagedWorkspace::new("float_4x4")?;
    let entry = ws.write_entry("float_4x4.zed", zed_src)?;
    verify_four_way_and_elf("wave_sh_stub9_float_4x4", &entry, &expected)
}

#[test]
fn t02_rt_mirrors_four_way_parity() -> TestRes {
    let ws = StagedWorkspace::new("rt_mirrors")?;
    let entry_rt = ws.root.join("rt/tests/probe_wave_sh_stub9.zed");
    verify_four_way_and_elf("wave_sh_stub9_rt_mirrors", &entry_rt, "0")?;
    let entry_pam = ws.root.join("rt/tests/probe_wave_sh_stub9_pam.zed");
    verify_four_way_and_elf("wave_sh_stub9_pam_mirrors", &entry_pam, "0")?;
    let entry_aux = ws.root.join("rt/tests/probe_wave_sh_stub9_aux.zed");
    verify_four_way_and_elf("wave_sh_stub9_aux_mirrors", &entry_aux, "0")
}

#[test]
fn t03_wave_sh_stub9_pmu_scaling_and_negative_control() -> TestRes {
    let kinds = [
        FloatKind::F16,
        FloatKind::Bf16,
        FloatKind::F32,
        FloatKind::F64,
    ];

    // 1. Mixed 4-precision `float_diff_is_empty` scales near-linearly (O(n log n) <= HARD_LIMIT_RATIO).
    let mixed = check_scaling_fresh(
        "float_diff_is_empty_mixed_4kind",
        1024,
        PMU_RUNS,
        |n| {
            let mut pos = Vec::with_capacity(n);
            let mut neg = Vec::with_capacity(n);
            for i in 0..n {
                let k = kinds[i & 3];
                let lo = (i as u64).wrapping_mul(4);
                pos.push(FloatDomain::from_key_range(
                    k,
                    Some((lo, lo + 2)),
                    (i & 7) == 0,
                ));
                neg.push(FloatDomain::from_key_range(k, Some((lo, lo + 3)), true));
            }
            (pos, neg)
        },
        |(pos, neg)| {
            let empty = float_diff_is_empty(&pos, &neg);
            assert!(empty);
            keep(&empty);
            empty
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes={:?} ({} -> {}) metric={:?}",
        mixed.name,
        mixed.work_ratio,
        mixed.work_small,
        mixed.work_large,
        mixed.bytes_ratio,
        mixed.bytes_small,
        mixed.bytes_large,
        mixed.metric,
    );
    mixed.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    assert!(
        mixed.work_ratio <= HARD_LIMIT_RATIO,
        "mixed work_ratio {:.2}x exceeded hard cap {:.1}x (preferred {:.1}x)",
        mixed.work_ratio,
        HARD_LIMIT_RATIO,
        PREFERRED_RATIO,
    );
    mixed.assert_bytes(BytesExpectation::MustAllocate)?;

    // 2a. Empty `pos` with growing `neg` is zero-allocation and linear in |neg|.
    let empty_pos = check_scaling(
        "float_diff_is_empty_empty_pos_zero_alloc",
        64,
        PMU_RUNS,
        |n| {
            (0..n)
                .map(|i| FloatDomain::top(kinds[i & 3]))
                .collect::<Vec<_>>()
        },
        |neg| {
            let mut acc = 0u64;
            for _ in 0..256 {
                let res = float_diff_is_empty(black_box(&[]), black_box(neg.as_slice()));
                acc = acc.wrapping_add(u64::from(res));
            }
            keep(&acc);
            acc
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        empty_pos.name,
        empty_pos.work_ratio,
        empty_pos.work_small,
        empty_pos.work_large,
        empty_pos.bytes_small,
        empty_pos.bytes_large,
        empty_pos.metric,
    );
    empty_pos.assert_work(WorkExpectation::Linear { min_ratio: 3.5 })?;
    empty_pos.assert_bytes(BytesExpectation::ExpectZero)?;

    // 2b. `FloatDomain::is_empty` single-interval predicate is O(1) and zero-allocation.
    let o1 = check_scaling(
        "float_domain_is_empty_o1_zero_alloc",
        64,
        PMU_RUNS,
        |n| {
            (0..n)
                .map(|i| FloatDomain::top(kinds[i & 3]))
                .collect::<Vec<_>>()
        },
        |doms| {
            let mut acc = 0u64;
            for _ in 0..1024 {
                let d = black_box(&doms[0]);
                acc = acc.wrapping_add(u64::from(d.is_empty()));
            }
            keep(&acc);
            acc
        },
    )?;
    eprintln!(
        "{}: work={:.2}x ({} -> {}) bytes=({} -> {}) metric={:?}",
        o1.name,
        o1.work_ratio,
        o1.work_small,
        o1.work_large,
        o1.bytes_small,
        o1.bytes_large,
        o1.metric,
    );
    assert!(
        o1.work_ratio <= 1.5,
        "O(1) is_empty work_ratio {:.2}x exceeded 1.5x",
        o1.work_ratio,
    );
    o1.assert_bytes(BytesExpectation::ExpectZero)?;

    // 3. Fail-closed negative controls: quadratic work fails Linear; allocation fails ExpectZero.
    let quad = check_scaling(
        "neg_ctrl_quadratic_fails_linear",
        64,
        PMU_RUNS,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
            acc
        },
    );
    assert!(
        matches!(quad, Err(BenchError::WorkLimitExceeded { .. })),
        "expected quadratic negative control to fail with WorkLimitExceeded, got {quad:?}",
    );

    let alloc_ctrl = check_scaling(
        "neg_ctrl_alloc_fails_expect_zero",
        64,
        PMU_RUNS,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            keep(&v);
            v
        },
    )?;
    assert!(
        matches!(
            alloc_ctrl.assert_bytes(BytesExpectation::ExpectZero),
            Err(BenchError::UnexpectedAllocation { .. })
        ),
        "expected allocating negative control to fail ExpectZero",
    );
    Ok(())
}
