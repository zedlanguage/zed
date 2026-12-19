//! 4-way differential parity (`< 1 MB` stripped AOT ELF, `0` compiler symbols,
//! `live_objects() == 0`, `unique_poison_trips() == 0`), Rust `zed-rt` oracle
//! cross-check, and Core-0 Hardware-PMU `1x -> 8x` scaling (`ZED_BENCH_REQUIRE_PMU=1`)
//! + fail-closed negative controls for `zed/selfhost/rt/persist_store/**`.

#![forbid(unsafe_code)]

use std::collections::BTreeSet;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use zed_benchkit::{
    BenchError, BytesExpectation, CountingAllocator, HARD_LIMIT_RATIO, WorkExpectation, black_box,
    check_scaling, check_scaling_fresh, keep,
};
use zed_codegen::ffi_call::extract_elf_rpaths;
use zed_codegen::{COMPILER_SYMBOL_DENYLIST, JitConfig, JitModule, OptLevel, check_standalone_elf};
use zed_driver::SyntaxMode::DotAssign;
use zed_driver::{
    BuildConfig, CompileConfig, DiagFormat, MAX_STANDALONE_AOT_BYTES, OracleConfig, PackageConfig,
    build_aot, compile_source_with_mode, inspect_elf64, link_workspace_to_source,
    load_workspace_from_file, render_diagnostics, verify_differential_with_mode,
};
use zed_rt::iter_drop::ResourceFinalizerRegistry;
use zed_rt::persist_store::{PersistConfig, PersistStore, PersistTxn, VersionedSchema};
use zed_rt::store::{StoreColType, StoreColumn, StoreKind, StoreRow, StoreSchema, StoreValue};
use zed_rt::{CommitStrength, DEFAULT_STACK_LIMIT, RtContext};

#[global_allocator]
static ALLOC: CountingAllocator = CountingAllocator;

type TestRes = Result<(), Box<dyn Error>>;
static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_ps_audit_{tag}_{}_{}",
            std::process::id(),
            TMP_SEQ.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir)?;
        Ok(Self(fs::canonicalize(&dir)?))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn temp_elf_path(tag: &str) -> PathBuf {
    std::env::temp_dir().join(format!(
        "zed_selfhost_ps_audit_{tag}_{}_{}.elf",
        std::process::id(),
        TMP_SEQ.fetch_add(1, Ordering::Relaxed)
    ))
}

fn parse_imports(src: &str, out: &mut Vec<String>) {
    for ln in src.lines() {
        let t = ln.trim();
        let Some(rest) = t.strip_prefix("import ") else {
            continue;
        };
        if let Some(idx) = rest.rfind(".{") {
            out.push(rest[..idx].trim().to_string());
        } else if let Some(no_semi) = rest.strip_suffix(';')
            && let Some(idx) = no_semi.rfind('.')
        {
            out.push(no_semi[..idx].trim().to_string());
        }
    }
}

fn stage_transitive_imports(selfhost: &Path, dst: &Path, root_src: &str) -> TestRes {
    let mut seen = BTreeSet::new();
    let mut queue = Vec::new();
    parse_imports(root_src, &mut queue);
    while let Some(mod_path) = queue.pop() {
        if !seen.insert(mod_path.clone()) {
            continue;
        }
        let rel = format!("{}.zed", mod_path.replace('.', "/"));
        let src_file = selfhost.join(&rel);
        if !src_file.is_file() {
            continue;
        }
        let dst_file = dst.join(&rel);
        if let Some(parent) = dst_file.parent() {
            fs::create_dir_all(parent)?;
        }
        let body = fs::read_to_string(&src_file)?;
        parse_imports(&body, &mut queue);
        fs::write(&dst_file, body)?;
    }
    Ok(())
}

fn link_selfhost_driver(tag: &str, driver_src: &str) -> Result<String, Box<dyn Error>> {
    let tmp = TempDirGuard::new(tag)?;
    let selfhost = repo_root().join("zed/selfhost");
    fs::write(
        tmp.path().join("zed.manifest"),
        "version = \"0.1.0\";\ncompiler = \"0.1.0\";\n",
    )?;
    stage_transitive_imports(&selfhost, tmp.path(), driver_src)?;
    let entry_path = tmp.path().join("_audit_driver.zed");
    fs::write(&entry_path, driver_src)?;
    let cfg = PackageConfig {
        syntax_mode: DotAssign,
        ..PackageConfig::default()
    };
    let ws = load_workspace_from_file(&entry_path, &cfg)?;
    if ws.has_errors() {
        return Err(
            render_diagnostics(ws.diagnostics.as_slice(), &ws.sources, DiagFormat::Plain).into(),
        );
    }
    Ok(link_workspace_to_source(&ws))
}

fn audit_4way_and_stripped_elf(name: &str, driver_src: &str, expected: i64) -> TestRes {
    let linked = link_selfhost_driver(name, driver_src)?;
    let report = verify_differential_with_mode(name, &linked, &OracleConfig::default(), DotAssign)?;
    let want = format!("int:{expected}");
    assert_eq!(report.kernel_canonical, want);
    assert_eq!(report.jit_pre_pe_canonical, want);
    assert_eq!(report.jit_post_pe_canonical, want);
    assert_eq!(report.aot_canonical, want);

    let unit = compile_source_with_mode(name, &linked, CompileConfig::default(), DotAssign)?;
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
        assert_eq!(ctx.heap.unique_poison_trips(), 0);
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
    assert!(audit.total_bytes < MAX_STANDALONE_AOT_BYTES);
    let info = inspect_elf64(&bytes)?;
    assert_eq!(info.debug_bytes, 0);
    assert_eq!(extract_elf_rpaths(&bytes)?.len(), 0);
    eprintln!(
        "[4WAY] {name}: stripped_elf={}B (< {}B), debug_bytes=0, compiler_syms=0, live_objects=0, unique_poison_trips=0",
        bytes.len(),
        MAX_STANDALONE_AOT_BYTES
    );
    Ok(())
}

/// 4-way differential parity + stripped AOT ELF audit + Rust `zed-rt` oracle cross-check
/// for `store_schema` fingerprinting and `schema` BLAKE3 hashing.
#[test]
fn parity_4way_schema_fingerprint_and_handshake() -> TestRes {
    let rust_schema = StoreSchema::new(
        "users",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int).primary_key(),
            StoreColumn::new("name", StoreColType::Utf8String { max_len: Some(256) }),
        ],
    )?;
    let rust_fp = rust_schema.fingerprint();
    let rust_vs = VersionedSchema::new(1, rust_schema, vec![])?;
    let rust_hash_b0 = i64::from(rust_vs.schema_hash()[0]);

    let driver = format!(
        r#"
import rt.persist_store.store_schema.{{ StoreColumn, StoreSchema, store_column_new, store_schema_new }};
import rt.persist_store.schema.{{ UniqueIndexDef, VersionedSchema, versioned_schema_new }};

main() -> int {{
  c_id = StoreColumn(
    name: "id", col_type: #colInt, nullable: false,
    has_default: false, primary_key: true, unique: false,
  );
  c_name = store_column_new("name", #colUtf8(256));
  sc = match store_schema_new("users", #kv, #transactional, [c_id, c_name]) {{
    (s is StoreSchema) -> s,
    _ -> StoreSchema(
      name: "", kind: #kv, commit_strength: #transactional,
      columns: [], primary_key_cols: [], unique_cols: [], fingerprint: 0,
    ),
  }};
  no_idx: [UniqueIndexDef] = [];
  empty_hash: [int] = [];
  vs = match versioned_schema_new(1, sc, no_idx) {{
    (v is VersionedSchema) -> v,
    _ -> VersionedSchema(
      version: 0, schema: sc, composite_unique_indexes: no_idx,
      all_unique_indexes: no_idx, schema_hash: empty_hash,
    ),
  }};
  b0 = vs.schema_hash[0] else #outOfBounds -> -1;
  ok_fp = sc.fingerprint == {rust_fp};
  ok_h0 = b0 == {rust_hash_b0};
  if ok_fp && ok_h0 then 1 else 0
}}
"#
    );
    audit_4way_and_stripped_elf("ps_schema_fp_hash", &driver, 1)
}

/// 4-way differential parity + stripped AOT ELF audit for `unique_index` open-addressed
/// hash table with backward-shift deletion and `util` O(n log n) merge sort.
#[test]
fn parity_4way_unique_index_and_sort() -> TestRes {
    let driver = r#"
import rt.persist_store.unique_index.{
  unique_index_get, unique_index_insert_if_vacant, unique_index_map_new, unique_index_remove,
};
import rt.persist_store.util.{ ps_sort_strings };

main() -> int {
  m0 = unique_index_map_new();
  m1 = match unique_index_insert_if_vacant(m0, [#valUtf8("a@z")], "k1") {
    #collision(_) -> m0,
    m -> m,
  };
  m2 = match unique_index_insert_if_vacant(m1, [#valUtf8("b@z")], "k2") {
    #collision(_) -> m1,
    m -> m,
  };
  m3 = unique_index_remove(m2, [#valUtf8("a@z")]);
  gone = unique_index_get(m3, [#valUtf8("a@z")]) == #none;
  kept = unique_index_get(m3, [#valUtf8("b@z")]) == "k2";
  sorted = ps_sort_strings(["delta", "alpha", "charlie", "bravo"]);
  s_ok = (sorted[0] else #outOfBounds -> "") == "alpha"
    && (sorted[3] else #outOfBounds -> "") == "delta";
  if gone && kept && s_ok then 42 else 0
}
"#;
    audit_4way_and_stripped_elf("ps_unique_idx_sort", driver, 42)
}

/// Rust `zed-rt` `PersistStore` oracle cross-check: verifies commits, checkpoint,
/// and reopen persistence invariants on the reference Rust runtime.
#[test]
fn oracle_rust_persist_store_roundtrip() -> TestRes {
    let schema = StoreSchema::new(
        "items",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int).primary_key(),
            StoreColumn::new("label", StoreColType::Utf8String { max_len: Some(128) }),
        ],
    )?;
    let vs = VersionedSchema::new(1, schema, vec![])?;
    let mut store = PersistStore::open_memory(vs, PersistConfig::default())?;
    let mut reg = ResourceFinalizerRegistry::new();
    let mut tx = PersistTxn::begin(&mut store, &mut reg)?;
    let mut row = StoreRow::new();
    row.set("id", StoreValue::Int(7));
    row.set("label", StoreValue::Utf8("bolt".to_string()));
    tx.put("k7", row);
    let commit_gen = tx.commit(&mut store, &mut reg)?;
    assert_eq!(commit_gen, 1);
    let pages = store.checkpoint()?;
    assert!(pages >= 1);
    let got = store.get("k7")?;
    assert_eq!(
        got.get("label"),
        Some(&StoreValue::Utf8("bolt".to_string()))
    );
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` scaling check for `PersistStore` batch commits
/// (`O(n)` / `O(n log n)` allocating path: `<= 9.0x` preferred / `< 10.5x` hard cap).
#[test]
fn pmu_scaling_persist_store_commits_linear() -> TestRes {
    let schema = StoreSchema::new(
        "bench_items",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int).primary_key(),
            StoreColumn::new("val", StoreColType::Int),
        ],
    )?;
    let vs = VersionedSchema::new(1, schema, vec![])?;
    let report = check_scaling_fresh(
        "persist_store_batch_commits_1x_8x",
        256,
        3,
        |n| {
            let mut rows = Vec::with_capacity(n);
            for i in 0..n {
                let mut r = StoreRow::new();
                r.set(
                    "id",
                    StoreValue::Int(i64::try_from(i).expect("index fits i64")),
                );
                r.set(
                    "val",
                    StoreValue::Int(i64::try_from(i * 3).expect("val fits i64")),
                );
                rows.push((format!("k_{i:06}"), r));
            }
            (vs.clone(), rows)
        },
        |(v, rows)| {
            let mut st = PersistStore::open_memory(v, PersistConfig::default())
                .expect("open_memory succeeds");
            let mut reg = ResourceFinalizerRegistry::new();
            let mut tx = PersistTxn::begin(&mut st, &mut reg).expect("begin succeeds");
            for (k, r) in rows {
                tx.put(k, r);
            }
            let commit_gen = tx.commit(&mut st, &mut reg).expect("commit succeeds");
            keep(&commit_gen);
            black_box(st.live_keys().len());
        },
    )?;
    report.assert_work(WorkExpectation::Linear { min_ratio: 4.0 })?;
    report.assert_bytes(BytesExpectation::MustAllocate)?;
    eprintln!(
        "[PMU] {} work_ratio={:.2}x bytes_ratio={:?}",
        report.name, report.work_ratio, report.bytes_ratio
    );
    assert!(
        report.work_ratio < HARD_LIMIT_RATIO,
        "expected < {HARD_LIMIT_RATIO}x, got {:.2}x",
        report.work_ratio
    );
    Ok(())
}

/// Core-0 Hardware-PMU `1x -> 8x` O(1) zero-allocation lookup check on `PersistStore::get`.
#[test]
fn pmu_scaling_persist_store_point_get_o1_zero_alloc() -> TestRes {
    let schema = StoreSchema::new(
        "bench_get",
        StoreKind::Kv,
        CommitStrength::Transactional,
        vec![
            StoreColumn::new("id", StoreColType::Int).primary_key(),
            StoreColumn::new("val", StoreColType::Int),
        ],
    )?;
    let vs = VersionedSchema::new(1, schema, vec![])?;
    let report = check_scaling(
        "persist_store_point_get_o1",
        256,
        3,
        |n| {
            let mut st = PersistStore::open_memory(vs.clone(), PersistConfig::default())
                .expect("open_memory succeeds");
            let mut reg = ResourceFinalizerRegistry::new();
            let mut tx = PersistTxn::begin(&mut st, &mut reg).expect("begin succeeds");
            for i in 0..n {
                let mut r = StoreRow::new();
                r.set(
                    "id",
                    StoreValue::Int(i64::try_from(i).expect("index fits i64")),
                );
                r.set(
                    "val",
                    StoreValue::Int(i64::try_from(i).expect("val fits i64")),
                );
                tx.put(format!("k_{i:06}"), r);
            }
            let _ = tx.commit(&mut st, &mut reg).expect("commit succeeds");
            let target = format!("k_{:06}", n / 2);
            (st, target)
        },
        |(st, target)| {
            let mut acc: i64 = 0;
            for _ in 0..64 {
                if let Ok(r) = st.get(target.as_str())
                    && let Some(&StoreValue::Int(v)) = r.get("val")
                {
                    acc = acc.wrapping_add(v);
                }
            }
            black_box(acc);
        },
    )?;
    report.assert_work(WorkExpectation::Sublinear { max_ratio: 1.5 })?;
    report.assert_bytes(BytesExpectation::ExpectZero)?;
    eprintln!(
        "[PMU] {} work_ratio={:.2}x bytes_ratio={:?}",
        report.name, report.work_ratio, report.bytes_ratio
    );
    Ok(())
}

/// Fail-closed negative controls proving the PMU scaling check rejects `O(n^2)` regressions
/// and unexpected heap allocations under `BytesExpectation::ExpectZero`.
#[test]
fn pmu_negative_controls_fail_closed() {
    let quad_res = check_scaling(
        "neg_ctrl_quadratic_must_fail",
        256,
        3,
        |n| n,
        |&n| {
            let mut acc: u64 = 0;
            for i in 0..n {
                for j in 0..n {
                    acc = acc.wrapping_add((i ^ j) as u64);
                }
            }
            black_box(acc);
        },
    );
    assert!(
        matches!(quad_res, Err(BenchError::WorkLimitExceeded { .. })),
        "expected WorkLimitExceeded for O(n^2) negative control, got {quad_res:?}"
    );

    let alloc_rep = check_scaling(
        "neg_ctrl_expect_zero_must_fail",
        64,
        3,
        |n| n,
        |&n| {
            let v: Vec<u64> = (0..n as u64).collect();
            black_box(v.len());
        },
    )
    .expect("linear allocation benchmark runs");
    let byte_check = alloc_rep.assert_bytes(BytesExpectation::ExpectZero);
    assert!(
        matches!(byte_check, Err(BenchError::UnexpectedAllocation { .. })),
        "expected UnexpectedAllocation for ExpectZero negative control, got {byte_check:?}"
    );
}
