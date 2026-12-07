#![forbid(unsafe_code)]
//! End-to-end verification of the pure-Zed `libzed::vfs` container-agnostic
//! VFS and universal `PerceusResource` suite (`libzed/src/vfs/core.zed`,
//! `libzed/src/vfs/{slice,policy,cache,zip_view,tar_view,container,resource}.zed`,
//! and `libzed/tests/{vfs_test,vfs_bench}.zed`).
//!
//! Verifies:
//! 1. All 10 new `.zed` files are `<= 500` LOC, parse cleanly, format
//!    idempotently with exact structural AST preservation, hold `PortCaps = []`
//!    in `libzed/zed.manifest`, carry zero compiler/tooling/backend/capability
//!    I/O imports, pass public-hygiene checks, and compile standalone with 0
//!    warnings.
//! 2. Integrated JIT self-test (`test_all_vfs_integrated() == 255`) and all 4
//!    scaling benchmark drivers (`> 0`) run cleanly with `live_objects() == 0`.
//! 3. Live Rust-vs-`libzed` differential parity against `zed_rt::vfs` (4-plan
//!    materialization matrix, anti-traversal normalization, nested zero-copy
//!    `zip-in-zip` & `tar-in-zip` resolution, iterative recursive walk, stored
//!    RAR5, corrupt CRC-32, encrypted ZIP, traversal & depth guards).
//! 4. Live Rust-vs-`libzed` differential parity against `zed_rt::resource` and
//!    `zed_rt::port_policy` (non-closing default `on_error`, closing override,
//!    idempotent `close_once`, reverse-dependency DAG teardown, `idempotentWrite`
//!    `retry`/`hedge` schedules & deadline checks).
//! 5. Full 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE JIT ==
//!    stripped AOT ELF < 1 MB`, `0` compiler symbols defined & undefined, `0`
//!    debug bytes, `0` host rpaths, `max_check_executions <= 1`) plus 3-way
//!    parity on the full `src/vfs/core.zed` facade.

#[path = "r9_libzed_vfs/fixtures.rs"]
mod fixtures;
#[path = "r9_libzed_vfs/hardening.rs"]
mod hardening;

use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use fixtures::{
    FACADE_3WAY_SUFFIX, FOUR_WAY_CASES, audit_stripped_elf_bytes, build_nested_parity_archives,
    discover_libzed_root, find_hygiene_violation,
};
use zed_codegen::{JitConfig, JitModule, OptLevel};
use zed_driver::{
    BuildConfig, CompileConfig, CompiledUnit, MAX_STANDALONE_AOT_BYTES, OracleConfig,
    PackageConfig, RunConfig, build_aot, compile_source, link_workspace_to_source,
    load_workspace_from_file, run_jit, verify_differential, word_to_kernel,
};
use zed_intern::Interner;
use zed_kernel::Value;
use zed_rt::port_policy::{
    BackoffSchedule, Deadline, HedgeLegResult, HedgePolicy, HedgeWinner, ManualClock, PolicyClock,
    PolicyError, RetryPolicy, WriteIdempotencyPolicy,
};
use zed_rt::port_types::IoReason;
use zed_rt::resource::{FailureAtom, ManagedResource, ResourceSpec, ResourceTracker};
use zed_rt::vfs::{
    AccessHint, InflationBudgetConfig, MaterializationPlan, TempDirCap, VfsCachePolicy, VfsError,
    VfsMount, VfsMountContext, VfsSlice, normalize_entry_path,
};
use zed_rt::{DEFAULT_STACK_LIMIT, OwnedWord, RtContext, Word};
use zed_span::FileId;
use zed_syntax::ast_eq::check_modules_structurally_equal;
use zed_syntax::{format_module, parse_module};

pub(crate) type TestRes = Result<(), Box<dyn Error>>;

const VFS_SRC_FILES: [&str; 9] = [
    "src/vfs/slice.zed",
    "src/vfs/policy.zed",
    "src/vfs/cache.zed",
    "src/vfs/zip_view.zed",
    "src/vfs/tar_view.zed",
    "src/vfs/rar_view.zed",
    "src/vfs/container.zed",
    "src/vfs/resource.zed",
    "src/vfs/core.zed",
];

const VFS_TEST_FILES: [&str; 2] = ["tests/vfs_test.zed", "tests/vfs_bench.zed"];

static SEQ_ID: AtomicU64 = AtomicU64::new(0);

fn next_tmp_path(tag: &str) -> PathBuf {
    let seq = SEQ_ID.fetch_add(1, Ordering::Relaxed);
    std::env::temp_dir().join(format!("zed-r9-vfs-{tag}-{}-{seq}", std::process::id()))
}

fn link_entry_with_suffix(entry: &Path, suffix: &str) -> Result<String, Box<dyn Error>> {
    let ws = load_workspace_from_file(entry, &PackageConfig::default())?;
    assert!(
        !ws.has_errors(),
        "workspace load errors for {}: {:?}",
        entry.display(),
        ws.diagnostics
    );
    let mut linked = link_workspace_to_source(&ws);
    if !linked.ends_with('\n') {
        linked.push('\n');
    }
    linked.push_str(suffix);
    Ok(linked)
}

pub(crate) struct JitHost {
    unit: CompiledUnit,
    jit: JitModule,
}

impl JitHost {
    fn compile(tag: &str, linked_source: &str) -> Result<Self, Box<dyn Error>> {
        let unit = compile_source(
            &format!("{tag}.zed"),
            linked_source,
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "{tag} compile diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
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
        Ok(Self { unit, jit })
    }

    pub(crate) fn call_int(
        &self,
        name: &str,
        args: &[&OwnedWord],
        rt: &mut RtContext,
    ) -> Result<i64, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, rt, args)?;
        let val = word_to_kernel(rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        match &val {
            Value::Int(n) => n
                .to_i64()
                .ok_or_else(|| format!("{name}: int out of range").into()),
            other => Err(format!("{name}: expected Int, got {other:?}").into()),
        }
    }

    pub(crate) fn call_ints(
        &self,
        name: &str,
        args: &[&OwnedWord],
        rt: &mut RtContext,
    ) -> Result<Vec<i64>, Box<dyn Error>> {
        let sym = self
            .unit
            .interner
            .get(name)
            .ok_or_else(|| format!("missing `{name}`"))?;
        let out = self.jit.call_by_name_owned(sym, rt, args)?;
        let val = word_to_kernel(rt, out.as_ref(&rt.heap)?)?;
        rt.heap.release(out).map_err(|e| format!("{e:?}"))?;
        match &val {
            Value::Tuple(items) => {
                let mut res = Vec::with_capacity(items.len());
                for item in items {
                    match item {
                        Value::Int(n) => res.push(n.to_i64().ok_or("int out of range")?),
                        other => return Err(format!("{name}: non-int `{other:?}`").into()),
                    }
                }
                Ok(res)
            }
            other => Err(format!("{name}: expected array, got {other:?}").into()),
        }
    }
}

fn scalar_words(vals: &[i64]) -> Result<Vec<OwnedWord>, Box<dyn Error>> {
    let mut out = Vec::with_capacity(vals.len());
    for &v in vals {
        out.push(OwnedWord::from_scalar(Word::int(v))?);
    }
    Ok(out)
}

pub(crate) fn alloc_byte_array(
    rt: &mut RtContext,
    bytes: &[u8],
) -> Result<OwnedWord, Box<dyn Error>> {
    let vals: Vec<i64> = bytes.iter().map(|&b| i64::from(b)).collect();
    alloc_int_array(rt, &vals)
}

fn alloc_int_array(rt: &mut RtContext, vals: &[i64]) -> Result<OwnedWord, Box<dyn Error>> {
    let elems = scalar_words(vals)?;
    let refs: Vec<&OwnedWord> = elems.iter().collect();
    let arr = rt
        .heap
        .alloc_array_owned(&refs)
        .map_err(|e| format!("{e:?}"))?;
    release_all(rt, elems)?;
    Ok(arr)
}

pub(crate) fn release_all(rt: &mut RtContext, words: Vec<OwnedWord>) -> TestRes {
    for w in words {
        rt.heap.release(w).map_err(|e| format!("{e:?}"))?;
    }
    Ok(())
}

fn audit_zed_file(libzed: &Path, rel: &str, is_src: bool) -> TestRes {
    let text = fs::read_to_string(libzed.join(rel))?;
    let loc = text.lines().count();
    assert!(loc <= 500, "{rel} exceeds 500 LOC budget ({loc})");
    if let Some(hit) = find_hygiene_violation(&text) {
        return Err(format!("{rel}: hygiene violation `{hit}`").into());
    }
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("import ") {
            assert!(
                !trimmed.contains("compiler")
                    && !trimmed.contains("tooling")
                    && !trimmed.contains("backend"),
                "{rel}: forbidden compiler/tooling/backend import `{trimmed}`"
            );
            if is_src {
                assert!(
                    !trimmed.contains("src.sys.fs")
                        && !trimmed.contains("src.sys.proc")
                        && !trimmed.contains("src.text.log")
                        && !trimmed.contains("src.fs")
                        && !trimmed.contains("src.proc")
                        && !trimmed.contains("src.log"),
                    "{rel}: pure VFS module must not import capability I/O `{trimmed}`"
                );
            }
        }
    }
    let mut i1 = Interner::new();
    let parsed = parse_module(FileId(0), &text, &mut i1);
    assert!(parsed.errors.is_empty(), "{rel} parse: {:?}", parsed.errors);
    let fmt1 = format_module(&parsed.arena, &i1, &parsed.top_decls);
    let mut i2 = Interner::new();
    let parsed2 = parse_module(FileId(1), &fmt1, &mut i2);
    assert!(
        parsed2.errors.is_empty(),
        "{rel} fmt parse: {:?}",
        parsed2.errors
    );
    let fmt2 = format_module(&parsed2.arena, &i2, &parsed2.top_decls);
    assert_eq!(fmt1, fmt2, "{rel}: formatter not idempotent");
    check_modules_structurally_equal(
        &parsed.arena,
        &i1,
        &parsed.top_decls,
        &parsed2.arena,
        &i2,
        &parsed2.top_decls,
    )
    .map_err(|e| format!("{rel} AST mismatch after format: {e:?}").into())
}

fn verify_4way_and_elf(
    tag: &str,
    linked_source: &str,
    expected: &str,
) -> Result<u64, Box<dyn Error>> {
    let rep = verify_differential(tag, linked_source, &OracleConfig::default())?;
    assert_eq!(
        rep.kernel_canonical, rep.jit_pre_pe_canonical,
        "{tag}: kernel != pre-PE"
    );
    assert_eq!(
        rep.jit_pre_pe_canonical, rep.jit_post_pe_canonical,
        "{tag}: pre-PE != post-PE"
    );
    assert_eq!(
        rep.jit_post_pe_canonical, rep.aot_canonical,
        "{tag}: post-PE != AOT"
    );
    assert_eq!(rep.aot_canonical, expected, "{tag}: canonical mismatch");
    assert!(
        rep.max_check_executions <= 1,
        "{tag}: duplicate checker {}",
        rep.max_check_executions
    );
    assert!(
        rep.aot_size_bytes < MAX_STANDALONE_AOT_BYTES,
        "{tag}: ELF >= {MAX_STANDALONE_AOT_BYTES} B"
    );

    let unit = compile_source(
        &format!("{tag}.zed"),
        linked_source,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "{tag} diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let out_path = next_tmp_path(&format!("elf-{tag}"));
    let mut cfg = BuildConfig::new(out_path.clone());
    cfg.opt_level = OptLevel::Speed;
    cfg.enable_proof_opts = true;
    cfg.strip = true;
    cfg.emit_dwarf = false;
    let built = build_aot(&unit, &cfg)?;
    let bytes = fs::read(&out_path)?;
    let _ = fs::remove_file(&out_path);
    audit_stripped_elf_bytes(tag, &bytes, built.binary.size_bytes)?;
    Ok(built.binary.size_bytes)
}

#[test]
fn r9_vfs_modules_loc_format_ast_eq_caps_and_hygiene() -> TestRes {
    let libzed = discover_libzed_root()?;
    for rel in VFS_SRC_FILES {
        audit_zed_file(&libzed, rel, true)?;
    }
    for rel in VFS_TEST_FILES {
        audit_zed_file(&libzed, rel, false)?;
    }
    let ws = load_workspace_from_file(
        &libzed.join("tests/vfs_test.zed"),
        &PackageConfig::default(),
    )?;
    assert!(!ws.has_errors(), "workspace errors: {:?}", ws.diagnostics);
    let manifest = ws.manifest.as_ref().ok_or("missing zed.manifest")?;
    for rel in VFS_SRC_FILES {
        let segs: Vec<String> = rel
            .trim_end_matches(".zed")
            .split('/')
            .map(str::to_owned)
            .collect();
        let caps = manifest.granted_for_unit(&segs);
        assert!(
            caps.is_empty(),
            "{rel} must have PortCaps = [], found {caps:?}"
        );
        let linked = link_entry_with_suffix(&libzed.join(rel), "main() -> int = 1;\n")?;
        let unit = compile_source(
            &format!("standalone_{}.zed", segs.join("_")),
            &linked,
            CompileConfig::default(),
        )?;
        assert!(
            !unit.has_errors() && unit.diagnostics.is_empty(),
            "{rel} standalone diagnostics:\n{}",
            unit.render_diagnostics(zed_driver::DiagFormat::Plain)
        );
    }
    Ok(())
}

#[test]
fn r9_vfs_integrated_jit_and_bench_smoke() -> TestRes {
    let libzed = discover_libzed_root()?;
    let linked_test = link_entry_with_suffix(
        &libzed.join("tests/vfs_test.zed"),
        "main() -> int = test_all_vfs_integrated();\n",
    )?;
    let host_t = JitHost::compile("all_vfs_jit", &linked_test)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let mask = host_t.call_int("main", &[], &mut rt)?;
    assert_eq!(rt.heap.live_objects(), 0, "all_vfs_jit leaked objects");
    assert_eq!(
        mask, 255,
        "all 8 integrated VFS suites must pass (mask=255)"
    );

    let linked_bench = link_entry_with_suffix(
        &libzed.join("tests/vfs_bench.zed"),
        r#"
main() -> int = {
    local r1 = bench_vfs_walk_and_teardown_linear(bench_vfs_build_walk_fixture(8), bench_vfs_build_res_pool_fixture(8));
    local r2 = bench_vfs_o1_slice_close_policy(bench_vfs_build_o1_slice_fixture(16), bench_vfs_build_o1_closed_pool(16), bench_vfs_build_o1_policy_fixture());
    local r3 = bench_vfs_ologk_lru_evict_and_touch(bench_vfs_build_lru_fixture(16));
    local r4 = bench_vfs_linear_scan_neg(bench_vfs_build_raw_fixture(64));
    if r1 > 0 && r2 > 0 && r3 > 0 && r4 > 0 { 1 } else { 0 }
};
"#,
    )?;
    let host_b = JitHost::compile("vfs_bench_smoke", &linked_bench)?;
    let ok = host_b.call_int("main", &[], &mut rt)?;
    assert_eq!(rt.heap.live_objects(), 0, "vfs_bench_smoke leaked objects");
    assert_eq!(ok, 1, "all 4 VFS scaling drivers must succeed");
    Ok(())
}

fn check_policy_matrix_parity(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let hints: [(AccessHint, i64, i64); 5] = [
        (AccessHint::SingleSequential, 0, 1),
        (AccessHint::RepeatedReads { expected_reads: 1 }, 1, 1),
        (AccessHint::RepeatedReads { expected_reads: 2 }, 1, 2),
        (AccessHint::RandomAccess, 2, 1),
        (AccessHint::NestedContainer, 3, 1),
    ];
    let tmp_dir = next_tmp_path("policy-cap");
    fs::create_dir_all(&tmp_dir)?;
    let td_cap = TempDirCap::from_dir(&tmp_dir)?;
    for stored in [true, false] {
        for uncomp in [512u64, 4096, 8192, 65536] {
            for &(hint, h_code, reads) in &hints {
                for has_cap in [false, true] {
                    let pol = VfsCachePolicy {
                        mem_cache_threshold: 4096,
                        max_mem_cache_bytes: 16 * 1024 * 1024,
                        max_spill_bytes: 16384,
                        temp_dir_cap: has_cap.then(|| td_cap.clone()),
                    };
                    let rust_code =
                        match pol.decide_materialization("entry.bin", stored, uncomp, hint) {
                            Ok(MaterializationPlan::ZeroCopySlice) => 0,
                            Ok(MaterializationPlan::StreamDirect) => 1,
                            Ok(MaterializationPlan::TransientMemCache) => 2,
                            Ok(MaterializationPlan::SpillTempFile) => 3,
                            Err(VfsError::MissingTempDirCap { .. }) => -10,
                            Err(VfsError::BudgetExceeded { .. }) => -11,
                            Err(other) => {
                                return Err(format!("unexpected Rust error: {other:?}").into());
                            }
                        };
                    let args = scalar_words(&[
                        i64::from(stored),
                        i64::try_from(uncomp)?,
                        h_code,
                        reads,
                        4096,
                        16384,
                        i64::from(has_cap),
                    ])?;
                    let refs: Vec<&OwnedWord> = args.iter().collect();
                    let zed_code = host.call_int("jit_vfs_decide", &refs, rt)?;
                    release_all(rt, args)?;
                    assert_eq!(
                        zed_code, rust_code,
                        "plan mismatch stored={stored} uncomp={uncomp} hint={hint:?} cap={has_cap}"
                    );
                }
            }
        }
    }
    let _ = fs::remove_dir_all(&tmp_dir);
    Ok(())
}

fn check_path_parity(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let cases = [
        "a/b/c.txt",
        "dir//nested/file.bin",
        "",
        "/",
        "/etc/passwd",
        "../secret",
        "a/../b",
        "a/./b",
        "\\windows\\sys",
        "\\\\server\\share\\x",
        "C:drive.txt",
        "bad\0nul.txt",
    ];
    for raw in cases {
        let rust_norm = normalize_entry_path(raw);
        let arg = alloc_byte_array(rt, raw.as_bytes())?;
        let zed_res = host.call_ints("jit_vfs_norm_path", &[&arg], rt)?;
        rt.heap.release(arg).map_err(|e| format!("{e:?}"))?;
        match rust_norm {
            Ok(norm) => {
                let expected: Vec<i64> = norm.bytes().map(i64::from).collect();
                assert_eq!(zed_res, expected, "path parity mismatch for `{raw}`");
            }
            Err(_) => {
                assert_eq!(zed_res, vec![256], "path `{raw}` must reject fail-closed");
            }
        }
    }
    Ok(())
}

fn check_nested_zero_copy_parity(
    host: &JitHost,
    rt: &mut RtContext,
    tag: &str,
    raw: &[u8],
    chain: &str,
    payload: &[u8],
    expected_walk: i64,
) -> TestRes {
    let ctx = VfsMountContext::new(VfsCachePolicy::default(), InflationBudgetConfig::default());
    let mount = VfsMount::open_slice(VfsSlice::from_bytes(raw.to_vec()), ctx)?;
    let rust_leaf = mount.resolve_chain(chain, AccessHint::SingleSequential)?;
    let rust_bytes = rust_leaf.read_all(1024 * 1024)?;
    let rust_stats = mount.context().tracker.snapshot();
    let rust_walk = mount.walk_recursive(8)?;
    assert_eq!(rust_bytes, payload);
    assert_eq!(rust_stats.bytes_copied_to_mem, 0);
    assert_eq!(rust_stats.zero_copy_slices_created, 2);

    let w_raw = alloc_byte_array(rt, raw)?;
    let w_ch = alloc_byte_array(rt, chain.as_bytes())?;
    let sc = scalar_words(&[0, 8, 100])?;
    let zed_bytes = host.call_ints("jit_vfs_resolve_bytes", &[&w_raw, &w_ch, &sc[0]], rt)?;
    let zed_zc = host.call_ints("jit_vfs_resolve_zero_copy_stats", &[&w_raw, &w_ch], rt)?;
    let zed_walk = host.call_int("jit_vfs_walk_count", &[&w_raw, &sc[1], &sc[2]], rt)?;
    release_all(rt, vec![w_raw, w_ch])?;
    release_all(rt, sc)?;

    let exp_ints: Vec<i64> = rust_bytes.iter().map(|&b| i64::from(b)).collect();
    assert_eq!(zed_bytes, exp_ints, "{tag}: byte parity mismatch");
    assert_eq!(zed_zc[1], i64::try_from(payload.len())?, "{tag}: slice len");
    assert_eq!(zed_zc[2], 0, "{tag}: zero bytes copied");
    assert_eq!(zed_zc[3], 2, "{tag}: 2 zero-copy slices");
    assert_eq!(zed_zc[4], 0, "{tag}: 0 decompressions");
    assert_eq!(
        zed_walk,
        i64::try_from(rust_walk.len())?,
        "{tag}: walk count"
    );
    assert_eq!(zed_walk, expected_walk, "{tag}: expected walk count");
    Ok(())
}

#[test]
fn r9_vfs_live_rust_vs_libzed_vfs_parity() -> TestRes {
    let libzed = discover_libzed_root()?;
    let linked =
        link_entry_with_suffix(&libzed.join("tests/vfs_test.zed"), "main() -> int = 1;\n")?;
    let host = JitHost::compile("vfs_parity_jit", &linked)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    check_policy_matrix_parity(&host, &mut rt)?;
    check_path_parity(&host, &mut rt)?;

    let payload = b"Zero-copy nested payload through zip-in-zip & tar-in-zip!";
    let (outer_zip, tar_in_zip) = build_nested_parity_archives(payload);
    check_nested_zero_copy_parity(
        &host,
        &mut rt,
        "zip_in_zip",
        &outer_zip,
        "inner.zip!/deep/leaf.txt",
        payload,
        3,
    )?;
    check_nested_zero_copy_parity(
        &host,
        &mut rt,
        "tar_in_zip",
        &tar_in_zip,
        "bundle.tar!/notes/msg.txt",
        payload,
        2,
    )?;
    hardening::run_all_p0_hardening_regressions(&host, &mut rt, payload)?;
    assert_eq!(rt.heap.live_objects(), 0, "vfs_parity_jit leaked objects");
    Ok(())
}

struct DemoSpec;
impl ResourceSpec<u64, u64, ()> for DemoSpec {
    const TYPE_NAME: &'static str = "DemoRes";
    fn init(cfg: u64) -> Result<u64, ()> {
        Ok(cfg)
    }
    fn close(_resource: u64) {}
}

struct ClosingSpec;
impl ResourceSpec<u64, u64, ()> for ClosingSpec {
    const TYPE_NAME: &'static str = "ClosingRes";
    const ON_ERROR_CLOSES: bool = true;
    fn init(cfg: u64) -> Result<u64, ()> {
        Ok(cfg)
    }
    fn close(_resource: u64) {}
}

struct RetryCase<'a> {
    pol: WriteIdempotencyPolicy,
    max_r: u32,
    bo_k: i64,
    sched: BackoffSchedule,
    base: u64,
    step: u64,
    cap: u64,
    dl: Option<u64>,
    durs: &'a [u64],
    stats: &'a [i64],
}

fn eval_retry_case(host: &JitHost, rt: &mut RtContext, c: &RetryCase<'_>) -> TestRes {
    let mut clk = ManualClock::new(0);
    let rp = RetryPolicy::new(c.max_r, c.sched);
    let rust_res = rp.execute_checked(c.pol, &mut clk, c.dl.map(Deadline::at_ns), |att, cl| {
        let i = att as usize;
        cl.advance_ns(c.durs[i]);
        match c.stats[i] {
            0 => Ok(777i64),
            1 => Err(PolicyError::Io(IoReason::Busy)),
            _ => Err(PolicyError::Io(IoReason::NotFound)),
        }
    });
    let rust_vec = match rust_res {
        Ok(out) => vec![
            i64::from(out.attempts),
            i64::try_from(out.total_backoff_ns)?,
            i64::try_from(clk.reading().monotonic_ns)?,
        ],
        Err(PolicyError::NonIdempotentRetry { .. }) => vec![-2, 0, 0],
        Err(PolicyError::Timeout { .. }) => vec![-3, 0, 0],
        Err(PolicyError::Io(IoReason::Busy)) => vec![-4, 0, 0],
        Err(_) => vec![-5, 0, 0],
    };
    let durs_i64: Vec<i64> = c
        .durs
        .iter()
        .map(|&x| i64::try_from(x).unwrap_or(0))
        .collect();
    let w_durs = alloc_int_array(rt, &durs_i64)?;
    let w_stats = alloc_int_array(rt, c.stats)?;
    let sc = scalar_words(&[
        i64::from(c.pol.writes_external),
        i64::from(c.pol.idempotent_write),
        i64::from(c.pol.has_idempotency_key),
        i64::from(c.max_r),
        c.bo_k,
        i64::try_from(c.base)?,
        i64::try_from(c.step)?,
        i64::try_from(c.cap)?,
        c.dl.map_or(-1, |d| i64::try_from(d).unwrap_or(-1)),
    ])?;
    let mut refs: Vec<&OwnedWord> = sc.iter().collect();
    refs.push(&w_durs);
    refs.push(&w_stats);
    let zed_vec = host.call_ints("jit_vfs_retry_eval", &refs, rt)?;
    release_all(rt, sc)?;
    release_all(rt, vec![w_durs, w_stats])?;
    assert_eq!(zed_vec, rust_vec, "retry parity mismatch bo={}", c.bo_k);
    Ok(())
}

struct HedgeCase {
    pol: WriteIdempotencyPolicy,
    ha: u64,
    dl: Option<u64>,
    p_dur: u64,
    p_ok: bool,
    p_ret: bool,
    p_val: i64,
    s_dur: u64,
    s_ok: bool,
    s_val: i64,
}

fn eval_hedge_case(host: &JitHost, rt: &mut RtContext, c: &HedgeCase) -> TestRes {
    let mut clk = ManualClock::new(0);
    let hp = HedgePolicy::new(c.ha)?;
    let rust_res = hp.execute_raced_checked(
        c.pol,
        &mut clk,
        c.dl.map(Deadline::at_ns),
        || HedgeLegResult {
            duration_ns: c.p_dur,
            outcome: if c.p_ok {
                Ok(c.p_val)
            } else if c.p_ret {
                Err(PolicyError::Io(IoReason::Busy))
            } else {
                Err(PolicyError::Io(IoReason::NotFound))
            },
        },
        || HedgeLegResult {
            duration_ns: c.s_dur,
            outcome: if c.s_ok {
                Ok(c.s_val)
            } else {
                Err(PolicyError::Io(IoReason::Busy))
            },
        },
    );
    let rust_vec = match rust_res {
        Ok(o) => vec![
            o.value,
            if o.winner == HedgeWinner::Primary {
                1
            } else {
                2
            },
            i64::from(o.secondary_launched),
            i64::from(o.cancelled_loser),
            i64::try_from(o.elapsed_ns)?,
        ],
        Err(PolicyError::InvalidConfig { .. }) => vec![-1, 0, 0, 0, 0],
        Err(PolicyError::NonIdempotentRetry { .. }) => vec![-2, 0, 0, 0, 0],
        Err(PolicyError::Timeout { .. }) => vec![-3, 0, 0, 0, 0],
        Err(_) => vec![-4, 0, 0, 0, 0],
    };
    let sc = scalar_words(&[
        i64::from(c.pol.writes_external),
        i64::from(c.pol.idempotent_write),
        i64::from(c.pol.has_idempotency_key),
        i64::try_from(c.ha)?,
        c.dl.map_or(-1, |d| i64::try_from(d).unwrap_or(-1)),
        i64::try_from(c.p_dur)?,
        i64::from(c.p_ok),
        i64::from(c.p_ret),
        c.p_val,
        i64::try_from(c.s_dur)?,
        i64::from(c.s_ok),
        c.s_val,
    ])?;
    let refs: Vec<&OwnedWord> = sc.iter().collect();
    let zed_vec = host.call_ints("jit_vfs_hedge_eval", &refs, rt)?;
    release_all(rt, sc)?;
    assert_eq!(zed_vec, rust_vec, "hedge parity mismatch p_dur={}", c.p_dur);
    Ok(())
}

type RetryRow<'a> = (
    WriteIdempotencyPolicy,
    u32,
    i64,
    BackoffSchedule,
    [u64; 3],
    Option<u64>,
    &'a [u64],
    &'a [i64],
);

type HedgeRow = (
    WriteIdempotencyPolicy,
    u64,
    Option<u64>,
    u64,
    bool,
    i64,
    u64,
    bool,
    i64,
);

fn check_retry_suites(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let p_no = WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE;
    let p_key = p_no.with_idempotency_key();
    let p_id = WriteIdempotencyPolicy::IDEMPOTENT_WRITE;
    let p_pu = WriteIdempotencyPolicy::PURE;
    let c0 = BackoffSchedule::Constant { delay_ns: 10 };
    let c40 = BackoffSchedule::Constant { delay_ns: 40 };
    let lin = BackoffSchedule::Linear {
        base_ns: 10,
        step_ns: 5,
        max_ns: 50,
    };
    let exp = BackoffSchedule::Exponential {
        base_ns: 10,
        max_ns: 25,
    };
    let rows: &[RetryRow<'_>] = &[
        (p_no, 2, 0, c0, [10, 0, 100], Some(100), &[5], &[0]),
        (p_key, 2, 0, c0, [10, 0, 100], Some(100), &[5, 5], &[1, 0]),
        (
            p_id,
            3,
            1,
            lin,
            [10, 5, 50],
            Some(200),
            &[5, 5, 5],
            &[1, 1, 0],
        ),
        (
            p_pu,
            3,
            2,
            exp,
            [10, 0, 25],
            Some(200),
            &[5, 5, 5],
            &[1, 1, 0],
        ),
        (p_id, 3, 0, c40, [40, 0, 40], Some(50), &[15, 15], &[1, 0]),
    ];
    for &(pol, max_r, bo_k, sched, [base, step, cap], dl, durs, stats) in rows {
        eval_retry_case(
            host,
            rt,
            &RetryCase {
                pol,
                max_r,
                bo_k,
                sched,
                base,
                step,
                cap,
                dl,
                durs,
                stats,
            },
        )?;
    }
    Ok(())
}

fn check_hedge_suites(host: &JitHost, rt: &mut RtContext) -> TestRes {
    let p_no = WriteIdempotencyPolicy::NON_IDEMPOTENT_WRITE;
    let p_key = p_no.with_idempotency_key();
    let p_id = WriteIdempotencyPolicy::IDEMPOTENT_WRITE;
    let p_pu = WriteIdempotencyPolicy::PURE;
    let rows: &[HedgeRow] = &[
        (p_no, 10, Some(100), 5, true, 1, 5, true, 2),
        (p_id, 50, Some(100), 12, true, 33, 5, true, 44),
        (p_id, 10, Some(100), 80, true, 11, 20, true, 22),
        (p_pu, 10, Some(100), 200, false, 1, 500, true, 2),
        (p_pu, 10, Some(100), 30, true, 7, 50, false, 9),
        (p_key, 10, Some(100), 5, false, 1, 25, true, 88),
        (p_pu, 10, Some(100), 20, false, 1, 15, false, 2),
    ];
    for &(pol, ha, dl, p_dur, p_ok, p_val, s_dur, s_ok, s_val) in rows {
        eval_hedge_case(
            host,
            rt,
            &HedgeCase {
                pol,
                ha,
                dl,
                p_dur,
                p_ok,
                p_ret: true,
                p_val,
                s_dur,
                s_ok,
                s_val,
            },
        )?;
    }
    Ok(())
}

fn check_retry_and_hedge_suites(host: &JitHost, rt: &mut RtContext) -> TestRes {
    check_retry_suites(host, rt)?;
    check_hedge_suites(host, rt)
}

#[test]
fn r9_vfs_live_rust_vs_libzed_resource_and_policy_parity() -> TestRes {
    let tracker = ResourceTracker::new();
    let parent =
        ManagedResource::acquire_with_deps::<_, _, DemoSpec>(1u64, vec![], Some(tracker.clone()))
            .map_err(|()| "parent init failed")?;
    let child = ManagedResource::acquire_with_deps::<_, _, DemoSpec>(
        2u64,
        vec![parent.erase()],
        Some(tracker.clone()),
    )
    .map_err(|()| "child init failed")?;
    let closing = ManagedResource::acquire_with_deps::<_, _, ClosingSpec>(
        3u64,
        vec![],
        Some(tracker.clone()),
    )
    .map_err(|()| "closing init failed")?;
    assert!(!parent.notify_error(FailureAtom::timeout()));
    assert!(!parent.is_closed());
    assert!(closing.notify_error(FailureAtom::io_lost()));
    assert!(closing.is_closed());
    assert!(!closing.close());
    drop(closing);
    drop(parent);
    assert!(!child.is_closed());
    drop(child);
    assert!(tracker.is_conserved());
    assert_eq!(tracker.open_resources(), 0);
    assert_eq!(tracker.physical_close_count(), tracker.init_count());

    let libzed = discover_libzed_root()?;
    let linked =
        link_entry_with_suffix(&libzed.join("tests/vfs_test.zed"), "main() -> int = 1;\n")?;
    let host = JitHost::compile("vfs_res_policy_parity", &linked)?;
    let mut rt = RtContext::new(DEFAULT_STACK_LIMIT);
    check_retry_and_hedge_suites(&host, &mut rt)?;
    assert_eq!(
        rt.heap.live_objects(),
        0,
        "res_policy_parity leaked objects"
    );
    Ok(())
}

#[test]
fn r9_vfs_4way_differential_parity_and_stripped_elf_audit() -> TestRes {
    let libzed = discover_libzed_root()?;
    for &(tag, rel, suffix, expected) in FOUR_WAY_CASES {
        let linked = link_entry_with_suffix(&libzed.join(rel), suffix)?;
        let elf_sz = verify_4way_and_elf(tag, &linked, expected)?;
        println!("[r9_libzed_vfs] 4-way OK: {tag} ({rel}) stripped ELF = {elf_sz} B");
    }

    let linked_facade =
        link_entry_with_suffix(&libzed.join("tests/vfs_test.zed"), FACADE_3WAY_SUFFIX)?;
    let mut unit = compile_source(
        "vfs_facade_3way.zed",
        &linked_facade,
        CompileConfig::default(),
    )?;
    assert!(
        !unit.has_errors() && unit.diagnostics.is_empty(),
        "vfs facade diagnostics:\n{}",
        unit.render_diagnostics(zed_driver::DiagFormat::Plain)
    );
    let main_sym = unit.interner.get("main").ok_or("missing main")?;
    let elab = unit
        .staged
        .elaborated
        .as_ref()
        .ok_or("missing elaborated kernel")?;
    let k_val = elab.kernel.eval_call(main_sym, &[], &mut unit.interner)?;
    let k_canon = match &k_val {
        Value::Int(n) => format!("int:{n}"),
        other => return Err(format!("vfs facade unexpected kernel value {other:?}").into()),
    };
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: false,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        enable_proof_opts: true,
        use_residual: true,
        ..RunConfig::default()
    };
    let pre = run_jit(&unit, &pre_cfg, None)?;
    let post = run_jit(&unit, &post_cfg, None)?;
    assert_eq!(k_canon, "int:107");
    assert_eq!(pre.canonical, "int:107");
    assert_eq!(post.canonical, "int:107");
    Ok(())
}
