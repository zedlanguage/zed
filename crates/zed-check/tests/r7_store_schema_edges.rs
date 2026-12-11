//! Targeted regression tests for static migration overwrite/archive/unique
//! guards (`P0-3`) and AST facet arity/duplicate + case-insensitive live-URI
//! rejection (`P0-4`) (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::ports::PortCommitStrength;
use zed_check::store_schema::{
    E_STORE_BINDING_CONTRACT, E_STORE_MIGRATION_BREAKING, E_STORE_MIGRATION_LOSSY,
    E_STORE_SCHEMA_INVALID, MigrationMode, MigrationPlan, MigrationStep, MigrationTransformKind,
    StoreBackendKind, StoreColumnSpec, StoreFieldType, VersionedStoreSchema,
    check_schema_migration, extract_store_facet_from_ast, validate_store_schema,
};
use zed_check::{CheckConfig, check_module_source_with_config};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::TypeArena;

type TestRes = Result<(), Box<dyn Error>>;

fn mk_col(interner: &mut Interner, name: &str, ty: StoreFieldType) -> StoreColumnSpec {
    StoreColumnSpec {
        name: interner.intern(name),
        field_type: ty,
        primary_key: false,
        unique: false,
        nullable: false,
        has_default: false,
        span: Span::synthetic(),
    }
}

fn mk_schema(
    interner: &mut Interner,
    version: u64,
    artifact: &str,
    columns: Vec<StoreColumnSpec>,
) -> VersionedStoreSchema {
    VersionedStoreSchema {
        name: interner.intern("orders"),
        version,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: artifact.to_owned(),
        columns,
        unique_indexes: vec![],
        span: Span::synthetic(),
    }
}

fn step(kind: MigrationTransformKind) -> MigrationStep {
    MigrationStep {
        kind,
        span: Span::synthetic(),
    }
}

fn mk_plan(mode: MigrationMode, steps: Vec<MigrationStep>) -> MigrationPlan {
    MigrationPlan {
        from_version: 1,
        to_version: 2,
        steps,
        mode,
        span: Span::synthetic(),
    }
}

#[test]
fn static_migration_rejects_column_overwrites_duplicate_sources_new_uniques_and_checks_archive()
-> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let mut id_col = mk_col(&mut interner, "id", StoreFieldType::Int64);
    id_col.primary_key = true;
    let a_col = mk_col(&mut interner, "a", StoreFieldType::Int64);
    let b_col = mk_col(&mut interner, "b", StoreFieldType::Int64);

    let from = mk_schema(&mut interner, 1, "db/v1.sql", vec![id_col, a_col, b_col]);
    let to_ab_to_b = mk_schema(&mut interner, 2, "db/v2.sql", vec![id_col, b_col]);
    let a_sym = interner.intern("a");
    let b_sym = interner.intern("b");
    let tf = interner.intern("migrate_fn");

    // 1. Silent overwrite of existing column `b` rejected across all 4 writers!
    for bad_steps in [
        vec![step(MigrationTransformKind::Rename {
            from_col: a_sym,
            to_col: b_sym,
        })],
        vec![step(MigrationTransformKind::ConvertType {
            from_col: a_sym,
            to_col: b_sym,
            lossless: true,
            transform_name: tf,
        })],
        vec![step(MigrationTransformKind::DropWithTransform {
            from_col: a_sym,
            archive_col: Some(b_sym),
            lossless: true,
            transform_name: tf,
        })],
        vec![
            step(MigrationTransformKind::DropWithTransform {
                from_col: a_sym,
                archive_col: None,
                lossless: false,
                transform_name: tf,
            }),
            step(MigrationTransformKind::BackfillRequired {
                to_col: b_sym,
                source_cols: vec![],
                transform_name: tf,
            }),
        ],
    ] {
        let plan = mk_plan(MigrationMode::AllowExplicitLossy, bad_steps);
        let err = check_schema_migration(&from, &to_ab_to_b, &plan, &arena, &interner)
            .err()
            .ok_or("expected silent overwrite rejection")?;
        assert!(
            err.iter().any(|d| d.code == E_STORE_MIGRATION_LOSSY),
            "expected E_STORE_MIGRATION_LOSSY, got {err:?}"
        );
    }

    // 2. Duplicate source steps & duplicate RebuildPrimaryKey rejected!
    for bad_steps in [
        vec![
            step(MigrationTransformKind::Rename {
                from_col: a_sym,
                to_col: b_sym,
            }),
            step(MigrationTransformKind::ConvertType {
                from_col: a_sym,
                to_col: b_sym,
                lossless: true,
                transform_name: tf,
            }),
        ],
        vec![
            step(MigrationTransformKind::DropWithTransform {
                from_col: a_sym,
                archive_col: None,
                lossless: false,
                transform_name: tf,
            }),
            step(MigrationTransformKind::ConvertType {
                from_col: a_sym,
                to_col: b_sym,
                lossless: true,
                transform_name: tf,
            }),
        ],
        vec![
            step(MigrationTransformKind::RebuildPrimaryKey {
                transform_name: tf,
                injective: true,
            }),
            step(MigrationTransformKind::RebuildPrimaryKey {
                transform_name: tf,
                injective: true,
            }),
        ],
    ] {
        let plan = mk_plan(MigrationMode::AllowExplicitLossy, bad_steps);
        let err = check_schema_migration(&from, &to_ab_to_b, &plan, &arena, &interner)
            .err()
            .ok_or("expected duplicate step rejection")?;
        assert!(err.iter().any(|d| d.code == E_STORE_MIGRATION_BREAKING));
    }

    // 3. New UNIQUE column added in `to` without DeduplicateUnique rejected, accepted with it!
    let mut new_uniq = mk_col(&mut interner, "sku", StoreFieldType::Int64);
    new_uniq.nullable = true;
    new_uniq.unique = true;
    let sku_sym = new_uniq.name;
    let to_new_uniq = mk_schema(
        &mut interner,
        2,
        "db/v2.sql",
        vec![id_col, a_col, b_col, new_uniq],
    );
    let err_u = check_schema_migration(
        &from,
        &to_new_uniq,
        &MigrationPlan::empty(1, 2, Span::synthetic()),
        &arena,
        &interner,
    )
    .err()
    .ok_or("expected new UNIQUE column rejection")?;
    assert!(err_u.iter().any(|d| d.code == E_STORE_MIGRATION_BREAKING));

    let dedup_plan = mk_plan(
        MigrationMode::StrictLossless,
        vec![step(MigrationTransformKind::DeduplicateUnique {
            index_name: sku_sym,
            transform_name: tf,
        })],
    );
    let rep_u = check_schema_migration(&from, &to_new_uniq, &dedup_plan, &arena, &interner)
        .map_err(|d| format!("expected deduped new UNIQUE to pass: {d:?}"))?;
    assert!(rep_u.is_lossless);

    // 4. Positive lossless DropWithTransform(archive_col: Some(new_not_null_archive_col)) passes,
    //    while narrowing archive_col (Int64 -> Int32) fails!
    let arch_ok = mk_col(&mut interner, "archived_a", StoreFieldType::Int64);
    let arch_sym = arch_ok.name;
    let to_arch_ok = mk_schema(&mut interner, 2, "db/v2.sql", vec![id_col, b_col, arch_ok]);
    let arch_plan = mk_plan(
        MigrationMode::StrictLossless,
        vec![step(MigrationTransformKind::DropWithTransform {
            from_col: a_sym,
            archive_col: Some(arch_sym),
            lossless: true,
            transform_name: tf,
        })],
    );
    let rep_arch = check_schema_migration(&from, &to_arch_ok, &arch_plan, &arena, &interner)
        .map_err(|d| format!("expected lossless archive into NOT NULL col to pass: {d:?}"))?;
    assert!(rep_arch.is_lossless);

    let arch_narrow = mk_col(&mut interner, "archived_a", StoreFieldType::Int32);
    let to_arch_narrow = mk_schema(
        &mut interner,
        2,
        "db/v2.sql",
        vec![id_col, b_col, arch_narrow],
    );
    let err_arch = check_schema_migration(&from, &to_arch_narrow, &arch_plan, &arena, &interner)
        .err()
        .ok_or("expected narrowing archive_col rejection")?;
    assert!(err_arch.iter().any(|d| d.code == E_STORE_MIGRATION_LOSSY));
    Ok(())
}

#[test]
fn ast_extract_rejects_duplicate_facets_and_extra_args_and_validate_blocks_case_live_uris()
-> TestRes {
    let mut interner = Interner::new();
    for bad_src in [
        // Duplicate commit / commitMode / check facets
        r#"s = {} with store(kv("local://x")) with commit(#raw) with commit(#transactional);"#,
        r#"s = {} with store(kv("local://x")) with commitMode(#wave) with commitMode(#perWrite);"#,
        r#"s = {} with store(kv("local://x")) with check(#on) with check(#off);"#,
        // Extra trailing args on every facet / backend
        r#"s = {} with store(postgres(sql("db/a.sql"), "extra"));"#,
        r#"s = {} with store(postgres(sql("db/a.sql", "extra")));"#,
        r#"s = {} with store(file("data/a.bin", cbor, extra));"#,
        r#"s = {} with store(kv("local://x", "extra"));"#,
        r#"s = {} with store(kv("local://x")) with commit(#raw, #transactional);"#,
        r#"s = {} with store(kv("local://x")) with commitMode(#wave, #perWrite);"#,
        r#"s = {} with store(kv("local://x")) with check(#off, #on);"#,
    ] {
        let parsed = parse_module(FileId(0), bad_src, &mut interner);
        assert!(
            parsed.errors.is_empty(),
            "parse failed on {bad_src}: {:?}",
            parsed.errors
        );
        let Decl::Bind { value, .. } = parsed
            .arena
            .decl(parsed.top_decls[0])
            .ok_or("missing decl")?
        else {
            return Err("expected Bind decl".into());
        };
        let err = extract_store_facet_from_ast(&parsed.arena, *value, &interner)
            .err()
            .ok_or_else(|| format!("expected facet error for `{bad_src}`"))?;
        assert_eq!(err.code, E_STORE_BINDING_CONTRACT);
    }

    // Case-insensitive live-URI rejection (plus redis://, mongodb://, ws://, wss://) while local:// passes.
    let arena = TypeArena::new();
    let mut id_col = mk_col(&mut interner, "id", StoreFieldType::Int64);
    id_col.primary_key = true;
    for bad_uri in [
        "POSTGRES://prod.db/orders",
        "PostgreSQL://prod.db/orders",
        "REDIS://cache.internal:6379/0",
        "MongoDB://cluster.local/orders",
        "WS://stream.local/events",
        "WSS://stream.local/events",
    ] {
        let s = mk_schema(&mut interner, 1, bad_uri, vec![id_col]);
        let err = validate_store_schema(&s, &arena, &interner)
            .err()
            .ok_or_else(|| format!("expected live-URI error for `{bad_uri}`"))?;
        assert!(err.iter().any(|d| d.code == E_STORE_SCHEMA_INVALID));
    }

    let ok_local = mk_schema(&mut interner, 1, "local://sessions", vec![id_col]);
    assert!(validate_store_schema(&ok_local, &arena, &interner).is_ok());
    Ok(())
}

#[test]
fn non_store_facet_tags_do_not_trigger_persist_store_binding_contract() -> TestRes {
    for facet_src in [
        r#"f(x: int) -> int = { local y = x with store("kv"); y };"#,
        r#"f(x: int) -> int = { local y = x with store(); y };"#,
    ] {
        let mut interner = Interner::new();
        let (_, _, typed) = check_module_source_with_config(
            FileId(0),
            facet_src,
            &mut interner,
            CheckConfig::default(),
        );
        let codes: Vec<&str> = typed.diags.as_slice().iter().map(|d| d.code.0).collect();
        assert!(
            !codes.contains(&E_STORE_BINDING_CONTRACT) && !codes.contains(&E_STORE_SCHEMA_INVALID),
            "ordinary R6 facet `{facet_src}` must not fire persistent-store diagnostics: {codes:?}"
        );
    }

    for (bad_src, expected) in [
        (
            r#"bad = {} with store(file("data/bad.zdb", lossy));"#,
            E_STORE_BINDING_CONTRACT,
        ),
        (
            r#"bad = {} with store(postgres("postgres://prod.db/orders"));"#,
            E_STORE_SCHEMA_INVALID,
        ),
        (
            r#"bad = {} with store(kv("local://x"), "extra");"#,
            E_STORE_BINDING_CONTRACT,
        ),
    ] {
        let mut interner = Interner::new();
        let (_, _, typed) = check_module_source_with_config(
            FileId(0),
            bad_src,
            &mut interner,
            CheckConfig::default(),
        );
        let codes: Vec<&str> = typed.diags.as_slice().iter().map(|d| d.code.0).collect();
        assert!(
            codes.contains(&expected),
            "expected `{expected}` for `{bad_src}`, got {codes:?}"
        );
    }
    Ok(())
}
