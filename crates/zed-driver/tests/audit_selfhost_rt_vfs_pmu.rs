//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`), Rust `zed-rt::vfs` oracle lockstep parity, and
//! Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`) + fail-closed
//! negative controls for `zed/selfhost/rt/vfs/**`.

#![forbid(unsafe_code)]

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, PREFERRED_RATIO, ScalingReport,
    WorkExpectation, black_box, check_scaling, check_scaling_allocating, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::{
    BuildConfig, CompileConfig, MAX_STANDALONE_AOT_BYTES, OracleConfig, SyntaxMode, build_aot,
    compile_source_with_mode, inspect_elf64, verify_differential_with_mode,
};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, MaterializationPlan, NestedInflationAllowance, VfsCacheKey,
    VfsCachePolicy, VfsMount, VfsMountContext, VfsResourceTracker, VfsSlice, VfsSliceCache,
    crc32_ieee, normalize_entry_path, normalize_vfs_path, split_vfs_chain,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

const VFS_CORE_MODULES: &[&str] = &[
    "vfs/error.zed",
    "vfs/path.zed",
    "vfs/budget.zed",
    "vfs/fd_pool.zed",
    "vfs/slice.zed",
    "vfs/cache.zed",
];
const VFS_EXTRA_MODULES: &[&str] = &[
    "vfs/sort.zed",
    "vfs/deflate_huff.zed",
    "vfs/deflate.zed",
    "vfs/dir_view.zed",
    "vfs/tar_view.zed",
    "vfs/zip_parse.zed",
    "vfs/zip_view.zed",
    "vfs/archive_bridge.zed",
    "vfs/container.zed",
];

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!(
        "zed_selfhost_rt_vfs_audit_{tag}_{}_{seq}.elf",
        std::process::id()
    ))
}

fn strip_imports(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let mut in_import = false;
    for line in src.lines() {
        let t = line.trim();
        if in_import {
            if t.ends_with(';') {
                in_import = false;
            }
            continue;
        }
        if t.starts_with("import ") {
            if !t.ends_with(';') {
                in_import = true;
            }
            continue;
        }
        out.push_str(line);
        out.push('\n');
    }
    out
}

fn load_vfs_bundle(rel_paths: &[&str], driver: &str) -> Result<String, Box<dyn Error>> {
    let root = repo_root().join("zed/selfhost/rt");
    let mut combined = String::new();
    for rel in rel_paths {
        combined.push_str(&strip_imports(&fs::read_to_string(root.join(rel))?));
        combined.push('\n');
    }
    combined.push_str(driver);
    Ok(combined)
}

fn audit_4way_and_stripped_elf(name: &str, src: &str, want: &str, max_bytes: u64) -> TestRes {
    let ocfg = OracleConfig {
        strip_aot: max_bytes <= MAX_STANDALONE_AOT_BYTES,
        ..OracleConfig::default()
    };
    let report = verify_differential_with_mode(name, src, &ocfg, SyntaxMode::DotAssign)?;
    assert_eq!(
        (
            report.kernel_canonical.as_str(),
            report.jit_pre_pe_canonical.as_str()
        ),
        (want, want)
    );
    assert_eq!(
        (
            report.jit_post_pe_canonical.as_str(),
            report.aot_canonical.as_str()
        ),
        (want, want)
    );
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
        assert_eq!(
            (ctx.heap.live_objects(), ctx.heap.unique_poison_trips()),
            (0, 0)
        );
    }
    let elf_path = temp_elf_path(name);
    let mut cfg = BuildConfig::new(&elf_path);
    cfg.strip = max_bytes <= MAX_STANDALONE_AOT_BYTES;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&built.binary.path)?;
    let _ = fs::remove_file(&built.binary.path);
    assert!((bytes.len() as u64) < max_bytes);
    let audit = check_standalone_elf(&bytes, COMPILER_SYMBOL_DENYLIST, Some(max_bytes))?;
    assert!(!cfg.strip || audit.debug_bytes == 0);
    assert_eq!(extract_elf_rpaths(&bytes), Ok(Vec::new()));
    assert!(inspect_elf64(&bytes)?.text_bytes > 0);
    eprintln!(
        "[selfhost_rt_vfs_4way] {name}: 4-way={want}, stripped_elf={} B, live=0",
        bytes.len()
    );
    Ok(())
}

fn assert_scaling(rep: &ScalingReport, bytes: BytesExpectation, max_work: f64, max_bytes: f64) {
    assert!(rep.assert_bytes(bytes).is_ok(), "bytes failed: {rep:?}");
    assert!(
        rep.work_ratio <= max_work,
        "work {:.2}x > {max_work:.2}x",
        rep.work_ratio
    );
    if let Some(br) = rep.bytes_ratio {
        assert!(br <= max_bytes, "bytes {br:.2}x > {max_bytes:.2}x");
    }
}

fn u16le(b: &mut Vec<u8>, vs: &[u16]) {
    vs.iter()
        .for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
}
fn u32le(b: &mut Vec<u8>, vs: &[u32]) {
    vs.iter()
        .for_each(|v| b.extend_from_slice(&v.to_le_bytes()));
}

/// Builds a valid `.zip` with stored `"a.txt"` (`b"hello"`) and deflated `"b.txt"` (`b"world"`).
fn build_fixture_zip() -> Vec<u8> {
    type ZipEntry<'a> = (&'a [u8], u16, &'a [u8], &'a [u8]);
    let entries: &[ZipEntry<'_>] = &[
        (b"a.txt", 0, b"hello", b"hello"),
        (
            b"b.txt",
            8,
            &[0x01, 0x05, 0x00, 0xFA, 0xFF, b'w', b'o', b'r', b'l', b'd'],
            b"world",
        ),
    ];
    let (mut buf, mut cd) = (Vec::new(), Vec::new());
    for &(name, method, comp, uncomp) in entries {
        let (lfh_off, crc) = (buf.len() as u32, crc32_ieee(uncomp));
        u32le(&mut buf, &[0x0403_4b50]);
        u16le(&mut buf, &[20, 0, method]);
        u32le(&mut buf, &[0, crc, comp.len() as u32, uncomp.len() as u32]);
        u16le(&mut buf, &[name.len() as u16, 0]);
        buf.extend_from_slice(name);
        buf.extend_from_slice(comp);

        u32le(&mut cd, &[0x0201_4b50]);
        u16le(&mut cd, &[20, 20, 0, method]);
        u32le(&mut cd, &[0, crc, comp.len() as u32, uncomp.len() as u32]);
        u16le(&mut cd, &[name.len() as u16, 0, 0, 0, 0]);
        u32le(&mut cd, &[0, lfh_off]);
        cd.extend_from_slice(name);
    }
    let (cd_off, cd_size) = (buf.len() as u32, cd.len() as u32);
    buf.extend_from_slice(&cd);
    u32le(&mut buf, &[0x0605_4b50]);
    u16le(
        &mut buf,
        &[0, 0, entries.len() as u16, entries.len() as u16],
    );
    u32le(&mut buf, &[cd_size, cd_off]);
    u16le(&mut buf, &[0]);
    buf
}

#[test]
fn selfhost_rt_vfs_core_4way_and_rust_oracle_parity() -> TestRes {
    assert_eq!(normalize_vfs_path("a\\./b//c")?, "a/b/c");
    assert!(normalize_vfs_path("a/../b").is_err());
    assert!(normalize_vfs_path("C:a").is_err());
    assert!(normalize_entry_path(".").is_err());
    assert_eq!(split_vfs_chain("a!/b!/c")?, vec!["a", "b", "c"]);

    let cfg = InflationBudgetConfig {
        max_total_inflated_bytes: 10_000,
        max_compression_ratio: 10,
        max_nesting_depth: 2,
        max_open_fds: 2,
        max_entries_per_container: 100,
    };
    let allow = NestedInflationAllowance::new(cfg);
    assert!(allow.check_declared_ratio(4096, 1).is_ok());
    assert!(allow.check_declared_ratio(4097, 100).is_err());
    assert!(
        allow
            .enter_nested()?
            .enter_nested()?
            .enter_nested()
            .is_err()
    );

    let pol = VfsCachePolicy {
        mem_cache_threshold: 1024,
        max_spill_bytes: 4096,
        ..VfsCachePolicy::default()
    };
    let rep_hint = AccessHint::RepeatedReads { expected_reads: 2 };
    assert_eq!(
        pol.decide_materialization("a", true, 99999, AccessHint::SingleSequential)?,
        MaterializationPlan::ZeroCopySlice
    );
    assert_eq!(
        pol.decide_materialization("a", false, 512, rep_hint)?,
        MaterializationPlan::TransientMemCache
    );
    assert!(
        pol.decide_materialization("a", false, 2048, AccessHint::RandomAccess)
            .is_err()
    );

    let parent = VfsSlice::from_bytes(vec![1, 2, 3, 4]);
    let (cache, tr) = (VfsSliceCache::new(6, 10), VfsResourceTracker::new());
    let (k1, k2, k3) = (
        VfsCacheKey::new(&parent, "a"),
        VfsCacheKey::new(&parent, "b"),
        VfsCacheKey::new(&parent, "c"),
    );
    cache.insert(k1.clone(), VfsSlice::from_bytes(vec![1, 2, 3]), &tr);
    cache.insert(k2.clone(), VfsSlice::from_bytes(vec![4, 5, 6]), &tr);
    assert!(cache.get(&k1, &tr).is_some());
    cache.insert(k3, VfsSlice::from_bytes(vec![7, 8, 9]), &tr);
    assert!(cache.get(&k2, &tr).is_none());

    let mut mods = VFS_CORE_MODULES.to_vec();
    mods.push("vfs/tests_core.zed");
    let driver = "main() -> int = vfs_test_path_and_error() + vfs_test_budget_and_policy() + vfs_test_fd_slice_and_cache();\n";
    let combined = load_vfs_bundle(&mods, driver)?;
    audit_4way_and_stripped_elf(
        "selfhost_rt_vfs_core",
        &combined,
        "int:34",
        MAX_STANDALONE_AOT_BYTES,
    )
}

#[test]
fn selfhost_rt_vfs_archives_and_zip_oracle_4way_parity() -> TestRes {
    let zip_bytes = build_fixture_zip();
    let rs_ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let rs_mount = VfsMount::open_slice(VfsSlice::from_bytes(zip_bytes.clone()), rs_ctx)?;
    assert_eq!(rs_mount.format_name(), "zip");
    assert_eq!(rs_mount.entries().len(), 2);
    assert_eq!(
        rs_mount
            .open_entry("a.txt", AccessHint::SingleSequential)?
            .read_all(64)?,
        b"hello"
    );
    assert_eq!(
        rs_mount
            .open_entry("b.txt", AccessHint::RepeatedReads { expected_reads: 2 })?
            .read_all(64)?,
        b"world"
    );
    assert_eq!(crc32_ieee(b"123456789"), 0xCBF4_3926);

    let zip_lit = zip_bytes
        .iter()
        .map(u8::to_string)
        .collect::<Vec<_>>()
        .join(", ");
    let oracle_fn = format!(
        "vfs_test_zip_oracle() -> int {{\n  zb = [{zip_lit}]; ctx0 = vfs_mount_ctx_new(vfs_cache_policy_default(), vfs_inflation_budget_default()); fs0 = vfs_host_fs_new();\n  match vfs_mount_open_slice(vfs_slice_from_bytes(zb), ctx0) {{\n    (m is VfsMountInner) -> {{\n      ok_a = match vfs_mount_open_entry(m, [97, 46, 116, 120, 116], #singleSequential, fs0, ctx0) {{ (sl, _) -> match vfs_slice_read_all(sl, 64) {{ (bs is [int]) -> if vfs_bytes_eq(bs, [104, 101, 108, 108, 111]) then 1 else 0, _ -> 0 }}, _ -> 0 }};\n      ok_b = match vfs_mount_open_entry(m, [98, 46, 116, 120, 116], #repeatedReads(2), fs0, ctx0) {{ (sl, c1) -> match vfs_mount_open_entry(m, [98, 46, 116, 120, 116], #repeatedReads(2), fs0, c1) {{ (sl2, c2) -> match vfs_slice_read_all(sl2, 64) {{ (bs is [int]) -> if vfs_bytes_eq(bs, [119, 111, 114, 108, 100]) && sl.len == 5 && vfs_tracker_snapshot(c2.tracker).cache_hits == 1 && vfs_tracker_snapshot(c2.tracker).decompression_count == 1 then 1 else 0, _ -> 0 }}, _ -> 0 }}, _ -> 0 }};\n      ok_a + ok_b\n    }}, _ -> 0 }}\n}}\n"
    );
    let mut mods = VFS_CORE_MODULES.to_vec();
    mods.extend_from_slice(VFS_EXTRA_MODULES);
    mods.push("vfs/tests_archives.zed");
    let defl_src = load_vfs_bundle(&mods, "main() -> int = vfs_test_deflate_and_crc();\n")?;
    audit_4way_and_stripped_elf("vfs_deflate", &defl_src, "int:6", MAX_STANDALONE_AOT_BYTES)?;
    let full_driver = format!(
        "{oracle_fn}main() -> int = vfs_test_views_and_container() + vfs_test_zip_oracle();\n"
    );
    let full_src = load_vfs_bundle(&mods, &full_driver)?;
    audit_4way_and_stripped_elf("vfs_container_oracle", &full_src, "int:12", 4 * 1024 * 1024)
}

#[test]
fn selfhost_rt_vfs_hygiene_and_mirrors_gate() -> TestRes {
    let dir = repo_root().join("zed/selfhost/rt/vfs");
    let mut count = 0usize;
    for entry in fs::read_dir(&dir)? {
        let p = entry?.path();
        if p.extension().and_then(|e| e.to_str()) != Some("zed") {
            continue;
        }
        count += 1;
        let src = fs::read_to_string(&p)?;
        assert!(src.lines().count() <= 500, "{}: > 500 LOC", p.display());
        assert!(!src.contains(".filter("), "{}: uses .filter(", p.display());
        assert!(
            src.lines()
                .next()
                .is_some_and(|l| l.starts_with("//! Mirrors: crates/zed-rt/src/vfs")),
            "{}: missing Mirrors: header",
            p.display()
        );
    }
    assert!(count >= 15, "expected >= 15 vfs .zed files, got {count}");
    Ok(())
}

#[test]
fn pmu_selfhost_rt_vfs_1x_to_8x_scaling_and_negative_controls() -> TestRes {
    let bench_driver = "bench_vfs_pipeline(n: int) -> int {\n  payload = loop i { initial .bs: [int] = []; while i < n; bs' = bs.push(bitAnd(i * 31 + 17, 255)); }.bs;\n  crc = vfs_crc32_ieee(payload); sl = vfs_slice_from_bytes(payload);\n  st = loop i { initial .cache = vfs_cache_new(65536, 65536); initial .tr = vfs_tracker_new(); while i < n / 4;\n    k = vfs_cache_key_new(sl, [65, bitAnd(i, 127), bitAnd(shr(i, 7), 127)]);\n    (c1, t1) = vfs_cache_insert(cache, k, vfs_slice_from_bytes([1, 2, 3, 4]), tr);\n    (c2, _hit, _s, t2) = vfs_cache_get(c1, k, t1); cache' = c2; tr' = t2; };\n  bitAnd(crc, 255) + vfs_tracker_snapshot(st.tr).cache_hits\n}\nmain() -> int = bench_vfs_pipeline(64);\n";
    let bench_src = load_vfs_bundle(
        &[
            "vfs/error.zed",
            "vfs/path.zed",
            "vfs/budget.zed",
            "vfs/fd_pool.zed",
            "vfs/slice.zed",
            "vfs/cache.zed",
            "vfs/deflate_huff.zed",
        ],
        bench_driver,
    )?;
    let unit = compile_source_with_mode(
        "selfhost_rt_vfs_pmu",
        &bench_src,
        CompileConfig::default(),
        SyntaxMode::DotAssign,
    )?;
    assert!(!unit.has_errors());
    let res = unit.residual().ok_or("missing residual")?;
    let fn_sym = unit
        .interner
        .get("bench_vfs_pipeline")
        .ok_or("missing bench_vfs_pipeline")?;
    let jit = JitModule::compile(
        &res.residual_module,
        &res.residual_rc_plan,
        JitConfig {
            opt_level: OptLevel::Speed,
            atoms: unit.atoms,
            ..JitConfig::default()
        },
    )?;

    let rep_alloc = check_scaling_fresh(
        "selfhost_rt_vfs_pipeline_jit_128_to_1024",
        128,
        5,
        |n| {
            (
                RtContext::new(DEFAULT_STACK_LIMIT),
                OwnedWord::int(n as i64),
            )
        },
        |(mut ctx, arg)| {
            if let Ok(out) = jit.call_by_name_owned(fn_sym, &mut ctx, &[&arg]) {
                let clean = ctx.heap.release(out).is_ok()
                    && ctx.heap.live_objects() == 0
                    && ctx.heap.unique_poison_trips() == 0;
                assert!(clean);
                keep(&clean);
            }
        },
    )?;
    assert_scaling(
        &rep_alloc,
        BytesExpectation::MustAllocate,
        PREFERRED_RATIO,
        10.5,
    );

    let pol = VfsCachePolicy::default();
    let rep_zero = check_scaling(
        "selfhost_rt_vfs_policy_o1_expect_zero",
        64,
        5,
        |n| n,
        |&n| {
            let mut acc = 0usize;
            for i in 0..256usize {
                let stored = ((n + i) & 1) == 0;
                if let Ok(plan) =
                    pol.decide_materialization("a", stored, 128, AccessHint::SingleSequential)
                {
                    acc = acc.wrapping_add(usize::from(plan == MaterializationPlan::ZeroCopySlice));
                }
            }
            keep(&acc);
        },
    )?;
    assert_scaling(&rep_zero, BytesExpectation::ExpectZero, 1.5, 1.5);

    let quad = check_scaling(
        "selfhost_rt_vfs_neg_quadratic_trap",
        32,
        3,
        |n| n,
        |&n| {
            let mut acc = 0u64;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add(black_box((i * j) as u64));
                }
            }
            keep(&acc);
        },
    );
    assert!(matches!(quad, Err(BenchError::WorkLimitExceeded { ratio, .. }) if ratio > 10.5));
    let alloc_violation = check_scaling_allocating(
        "selfhost_rt_vfs_neg_expect_zero_trap",
        16,
        3,
        |n| n,
        |&n| keep(&vec![1u64; n].len()),
    )?;
    assert!(matches!(
        alloc_violation.assert_bytes(BytesExpectation::ExpectZero),
        Err(BenchError::UnexpectedAllocation { .. })
    ));
    let neg_sub = check_scaling(
        "selfhost_rt_vfs_neg_sublinear_lcg_trap",
        256,
        3,
        |n| n,
        |&n| {
            let mut s = 1u64;
            for i in 0..n {
                s = s
                    .wrapping_mul(6_364_136_223_846_793_005)
                    .wrapping_add((i as u64) | 1);
            }
            keep(&s);
        },
    )?;
    assert!(matches!(
        neg_sub.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 }),
        Err(BenchError::SublinearLimitExceeded { .. })
    ));
    Ok(())
}
