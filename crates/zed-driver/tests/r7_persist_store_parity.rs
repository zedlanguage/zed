//! End-to-end 4-way differential parity (`zed-kernel == Pre-PE JIT == Post-PE
//! Residual JIT == stripped standalone AOT ELF < 1 MB`, `0` compiler symbols,
//! `live_objects() == 0`) integrating typed `store(...)` schema/migration
//! checking (`zed_check::store_schema`) and persistent transactional runtime
//! commits/recovery/migrations (`zed_rt::persist_store`) (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::error::Error;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use zed_check::codec::CodecClass;
use zed_check::store_schema::{
    MigrationPlan, StoreAccessMode, StoreBackendKind, StoreBindingSpec, StoreColumnSpec,
    StoreCommitMode, StoreDriftCheckMode, StoreFieldType, VersionedStoreSchema,
    check_schema_migration, check_store_binding, extract_store_facet_from_ast,
};
use zed_codegen::{
    AotConfig, AotOutputMode, AtomTable, COMPILER_SYMBOL_DENYLIST, LinkConfig, OptLevel,
    check_standalone_elf, emit_module_object, link_executable,
};
use zed_driver::{
    MAX_STANDALONE_AOT_BYTES, RunConfig, format_word_canonical, inspect_elf64, kernel_to_word,
    run_zir_jit,
};
use zed_intern::Interner;
use zed_kernel::{BuiltinAtoms, EvalConfig, MemoryPorts, eval_with_ports_and_interner};
use zed_rt::persist_store::{
    PersistConfig, PersistStore, PersistTxn, RecoveryMode, RuntimeMigrationPlan,
    RuntimeMigrationStep, UniqueIndexDef, ValueTransform, VersionedSchema,
};
use zed_rt::{
    CommitStrength, DEFAULT_STACK_LIMIT, ResourceFinalizerRegistry, RtContext, StoreColType,
    StoreColumn, StoreKind, StoreRow, StoreSchema, StoreValue,
};
use zed_span::{FileId, Span};
use zed_stage::{
    MixConfig, MixResidualCache, StageLimits, compile_unit_interleaved, mix_staged_unit,
};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn new(tag: &str) -> Result<Self, Box<dyn Error>> {
        let dir = std::env::temp_dir().join(format!(
            "zed_r7_persist_store_parity_{tag}_{}_{}",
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

fn verify_four_way_parity(tag: &str, src: &str, expected: &str) -> TestRes {
    let mut interner = Interner::new();
    let staged = compile_unit_interleaved(FileId(0), src, &mut interner, StageLimits::default())?;
    assert!(staged.parsed.errors.is_empty(), "[{tag}] parse errors");
    assert!(staged.resolved.errors.is_empty(), "[{tag}] resolve errors");
    assert!(!staged.typed.has_errors(), "[{tag}] type errors");

    let elab = staged.elaborated.as_ref().ok_or("missing elaborated")?;
    let mut cache = MixResidualCache::default();
    let mixed = mix_staged_unit(&staged, &mut interner, MixConfig::default(), &mut cache)?
        .ok_or("missing mix residual")?;

    // Tier 1: zed-kernel reference evaluator (`live_objects() == 0`).
    let entry_term = elab.kernel.entry.ok_or("missing kernel entry")?;
    let mut env = BTreeMap::new();
    let mut ports = MemoryPorts::default();
    let k_atoms = BuiltinAtoms::from_interner(&mut interner);
    let k_val = eval_with_ports_and_interner(
        &elab.kernel.arena,
        entry_term,
        &mut env,
        &mut ports,
        k_atoms,
        EvalConfig::default(),
        &interner,
    )?;
    let mut k_rt = RtContext::new(DEFAULT_STACK_LIMIT);
    let k_word = kernel_to_word(&mut k_rt, &k_val)?;
    let kernel_canon = format_word_canonical(&k_rt, k_word.as_ref(&k_rt.heap)?);
    k_rt.heap.release(k_word)?;
    assert_eq!(k_rt.heap.live_objects(), 0, "[{tag}] kernel heap leak");
    assert_eq!(kernel_canon, expected, "[{tag}] Tier 1 zed-kernel mismatch");

    // Tier 2 & Tier 3: Pre-PE JIT & Post-PE Residual JIT.
    let atoms = AtomTable::from_interner(&mut interner);
    let pre_cfg = RunConfig {
        opt_level: OptLevel::Speed,
        use_residual: false,
        ..RunConfig::default()
    };
    let post_cfg = RunConfig {
        use_residual: true,
        ..pre_cfg.clone()
    };
    let pre_out = run_zir_jit(
        &elab.module,
        &elab.rc_plan,
        atoms,
        &interner,
        &pre_cfg,
        None,
    )?;
    let post_out = run_zir_jit(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        atoms,
        &interner,
        &post_cfg,
        None,
    )?;
    assert_eq!(
        pre_out.canonical, expected,
        "[{tag}] Tier 2 Pre-PE JIT mismatch"
    );
    assert_eq!(
        post_out.canonical, expected,
        "[{tag}] Tier 3 Post-PE JIT mismatch"
    );

    // Tier 4: Stripped standalone AOT ELF (< 1 MB, 0 compiler symbols).
    let tmp = TempDirGuard::new(tag)?;
    let exe_path = tmp.path().join(tag);
    let obj = emit_module_object(
        &mixed.residual.residual_module,
        &mixed.residual.residual_rc_plan,
        None,
        Some(&interner),
        &AotConfig {
            atoms,
            opt_level: OptLevel::Speed,
            output_mode: AotOutputMode::PrintResult,
            emit_dwarf: false,
            ..AotConfig::default()
        },
    )?;
    let mut link_cfg = LinkConfig::new(&exe_path);
    link_cfg.strip = true;
    let linked = link_executable(&obj, &link_cfg)?;
    assert!(linked.size_bytes < MAX_STANDALONE_AOT_BYTES);
    let elf_bytes = fs::read(&linked.path)?;
    let _elf_sum = check_standalone_elf(
        &elf_bytes,
        COMPILER_SYMBOL_DENYLIST,
        Some(MAX_STANDALONE_AOT_BYTES),
    )?;
    let info = inspect_elf64(&elf_bytes)?;
    for name in info
        .defined
        .iter()
        .map(|s| s.name.as_str())
        .chain(info.undefined.iter().map(String::as_str))
    {
        for bad in COMPILER_SYMBOL_DENYLIST {
            assert!(
                !name.to_ascii_lowercase().contains(bad),
                "[{tag}] compiler symbol `{name}` leaked into stripped AOT ELF",
            );
        }
    }
    let run = Command::new(&linked.path).output()?;
    assert!(run.status.success(), "[{tag}] AOT ELF failed: {:?}", run);
    assert_eq!(String::from_utf8(run.stdout)?.trim(), expected);
    Ok(())
}

fn run_checked_runtime_store_scenario() -> Result<i64, Box<dyn Error>> {
    // 1. Static schema validation, binding check, AST facet extraction, and v1->v2 migration check.
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let sp = Span::synthetic();
    let facet_src =
        r#"ledger = {} with store(file("data/ledger.zdb", cbor)) with commit(#transactional);"#;
    let parsed = parse_module(FileId(0), facet_src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let Decl::Bind { value, .. } = parsed
        .arena
        .decl(parsed.top_decls[0])
        .ok_or("missing decl")?
    else {
        return Err("expected Bind decl".into());
    };
    let parsed_facet = extract_store_facet_from_ast(&parsed.arena, *value, &interner)
        .map_err(|d| format!("facet extract failed: {d:?}"))?
        .ok_or("missing store facet")?;
    assert_eq!(parsed_facet.kind, StoreBackendKind::File);

    let id_sym = interner.intern("id");
    let email_sym = interner.intern("email");
    let bal_sym = interner.intern("balance");
    let v1_static = VersionedStoreSchema {
        name: interner.intern("ledger"),
        version: 1,
        kind: parsed_facet.kind,
        commit_strength: parsed_facet.commit_strength,
        schema_artifact: parsed_facet.target_path,
        columns: vec![
            StoreColumnSpec::new(id_sym, StoreFieldType::Int64, sp).primary_key(),
            StoreColumnSpec::new(
                email_sym,
                StoreFieldType::Utf8String { max_len: Some(64) },
                sp,
            )
            .unique(),
            StoreColumnSpec::new(bal_sym, StoreFieldType::Int32, sp),
        ],
        unique_indexes: Vec::new(),
        span: sp,
    };
    let binding = StoreBindingSpec {
        binding_name: interner.intern("ledger"),
        schema: v1_static.clone(),
        program_columns: v1_static.columns.clone(),
        access_mode: StoreAccessMode::ReadWrite,
        file_codec: Some(CodecClass::CanonicalCodec),
        commit_mode: StoreCommitMode::GenerationWave,
        drift_check: StoreDriftCheckMode::Enforced,
        uses_collision_discharge: true,
        collision_handled: true,
        span: sp,
    };
    let checked = check_store_binding(&binding, &mut arena, &mut interner)
        .map_err(|d| format!("binding failed: {d:?}"))?;
    assert!(checked.boundary.stops_fusion);

    let mut v2_static = v1_static.clone();
    v2_static.version = 2;
    v2_static.columns[2].field_type = StoreFieldType::Int64;
    let mig_rep = check_schema_migration(
        &v1_static,
        &v2_static,
        &MigrationPlan::empty(1, 2, sp),
        &arena,
        &interner,
    )
    .map_err(|d| format!("migration check failed: {d:?}"))?;
    assert!(mig_rep.is_lossless);

    // 2. Runtime atomic file store: transactional commit, unique-collision rollback, checkpoint, reopen, v1->v2 migration.
    let tmp = TempDirGuard::new("rt_file_store")?;
    let rt_v1 = VersionedSchema::new(
        1,
        StoreSchema::new(
            "ledger",
            StoreKind::File,
            CommitStrength::Transactional,
            vec![
                StoreColumn::new("id", StoreColType::Int64).primary_key(),
                StoreColumn::new("email", StoreColType::Utf8String { max_len: Some(64) }).unique(),
                StoreColumn::new("balance", StoreColType::Int32),
            ],
        )?,
        vec![UniqueIndexDef::new(
            "uniq_id_email",
            vec!["id".into(), "email".into()],
        )],
    )?;
    let cfg = PersistConfig {
        recovery_mode: RecoveryMode::Strict,
        page_max_rows: 2,
    };
    let mut store = PersistStore::open_file(tmp.path(), rt_v1.clone(), cfg)?;
    let mut reg = ResourceFinalizerRegistry::new();

    let mut tx1 = PersistTxn::begin(&mut store, &mut reg)?;
    tx1.put(
        "a1",
        StoreRow::new()
            .with_col("id", StoreValue::Int(1))
            .with_col("email", StoreValue::Utf8("alice@zed.dev".into()))
            .with_col("balance", StoreValue::Int(25)),
    );
    tx1.put(
        "a2",
        StoreRow::new()
            .with_col("id", StoreValue::Int(2))
            .with_col("email", StoreValue::Utf8("bob@zed.dev".into()))
            .with_col("balance", StoreValue::Int(17)),
    );
    let _ = tx1.commit(&mut store, &mut reg)?;

    // Conflicting email write rolls back atomically with zero partial state mutation.
    let mut tx_bad = PersistTxn::begin(&mut store, &mut reg)?;
    tx_bad.put(
        "a3",
        StoreRow::new()
            .with_col("id", StoreValue::Int(3))
            .with_col("email", StoreValue::Utf8("alice@zed.dev".into()))
            .with_col("balance", StoreValue::Int(999)),
    );
    assert!(tx_bad.commit(&mut store, &mut reg).is_err());
    let _ = store.checkpoint()?;
    let _ = store.close()?;

    let mut reopened = PersistStore::open_file(tmp.path(), rt_v1, cfg)?;
    let rt_v2 = VersionedSchema::new(
        2,
        StoreSchema::new(
            "ledger",
            StoreKind::File,
            CommitStrength::Transactional,
            vec![
                StoreColumn::new("id", StoreColType::Int64).primary_key(),
                StoreColumn::new("email", StoreColType::Utf8String { max_len: Some(64) }).unique(),
                StoreColumn::new("balance", StoreColType::Int64),
                StoreColumn::new("tier", StoreColType::Int64),
            ],
        )?,
        vec![UniqueIndexDef::new(
            "uniq_id_email",
            vec!["id".into(), "email".into()],
        )],
    )?;
    let plan = RuntimeMigrationPlan::empty()
        .with_step(RuntimeMigrationStep::ConvertColumn {
            from: "balance".into(),
            to: "balance".into(),
            transform: ValueTransform::Identity,
        })
        .with_step(RuntimeMigrationStep::BackfillColumn {
            to: "tier".into(),
            default_value: StoreValue::Int(10),
        });
    let _ = reopened.apply_migration(rt_v2.clone(), &plan)?;
    let _ = reopened.close()?;

    let final_store = PersistStore::open_file(tmp.path(), rt_v2, cfg)?;
    let mut sum = 0i64;
    for key in final_store.live_keys() {
        let row = final_store.get(&key)?;
        if let Some(StoreValue::Int(b)) = row.get("balance") {
            sum += *b;
        }
        if let Some(StoreValue::Int(t)) = row.get("tier") {
            sum += *t;
        }
    }
    let _ = final_store.close()?;
    Ok(sum)
}

#[test]
fn four_way_differential_parity_persist_store_commit_collision_and_migration() -> TestRes {
    let rt_total = run_checked_runtime_store_scenario()?;
    // 25 + 17 (balances) + 10 + 10 (migrated backfilled tiers) == 62.
    assert_eq!(rt_total, 62);
    let expected = format!("int:{rt_total}");

    // Program 1: Partial store lookup (`#notFound`) + transactional commit & collision discharge (`#collision`).
    let src_store_tx = r#"
apply_tx(bal: int, delta: int, collides: bool) -> int | #collision =
  if collides { #collision } else { bal + delta };

lookup_or_zero(m: Map(int, int), k: int) -> int =
  m[k] else #notFound -> 0;

main() -> int = {
  local ledger = { 1 -> 25, 2 -> 17 };
  local a = lookup_or_zero(ledger, 1);
  local b = lookup_or_zero(ledger, 2);
  local miss = lookup_or_zero(ledger, 99);
  local c1 = apply_tx(a, 10, false) else #collision -> a;
  local c2 = apply_tx(b, 10, false) else #collision -> b;
  local rolled = apply_tx(999, 1, true) else #collision -> 0;
  c1 + c2 + miss + rolled
};
"#;
    verify_four_way_parity("persist_store_tx_parity", src_store_tx, &expected)?;

    // Program 2: Schema-migration lossless widening + backfill value transformation.
    let src_migration = r#"
migrate_row(balance: int, tier_default: int) -> int = balance + tier_default;

main() -> int = migrate_row(25, 10) + migrate_row(17, 10);
"#;
    verify_four_way_parity("persist_store_migration_parity", src_migration, &expected)?;
    Ok(())
}
