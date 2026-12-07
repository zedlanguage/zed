//! Comprehensive unit and integration tests for `crates/zed-check/src/store_schema`
//! (`design/03-06 §6.8`, `R7-03b/persist-store`).
//!
//! Covers:
//! - Pinned schema validation (valid schemas, composite PKs, composite unique indexes,
//!   header errors, live DB URI rejection, NaN float & Fn key-type rejection, width=0,
//!   nullable PK, missing PK, duplicate cols/indexes, unknown index cols).
//! - Typed `with store(...)` binding checks (bidirectional `StoreRow <: ProgramRow` &
//!   `ProgramRow <: StoreRequiredCols`, read-only projection, read-write required columns,
//!   file store lossless `Codec` requirement, `#transactional`-only `#collision` discharge,
//!   `check: #off` `ProofGrade::Assumed`, boundary metadata, partial morphism `K ->? V`,
//!   and `check_store_no_propagation`).
//! - Versioned schema evolution & lossless migration verification (safe additive cols,
//!   type widening, nullability widening, `Rename`, `BackfillRequired`, `ConvertType`,
//!   `CoalesceNull`, `DropWithTransform`, `DeduplicateUnique`, `RebuildPrimaryKey`,
//!   strict-lossless vs explicit-lossy mode, multi-version chains, and every breaking/lossy
//!   rejection case).
//! - Iterative AST `with store(...)` facet extraction across `postgres`, `file`, and `kv`.

#![forbid(unsafe_code)]

use std::error::Error;

use zed_check::codec::CodecClass;
use zed_check::facet::ProofGrade;
use zed_check::ports::{Commutes, PortCommitStrength};
use zed_check::store_schema::{
    E_STORE_BINDING_CONTRACT, E_STORE_COLLISION_DISALLOWED, E_STORE_MIGRATION_BREAKING,
    E_STORE_MIGRATION_LOSSY, E_STORE_SCHEMA_INVALID, E_STORE_SUBTYPE_MISMATCH, MigrationChangeKind,
    MigrationMode, MigrationPlan, MigrationStep, MigrationTransformKind, StoreAccessMode,
    StoreBackendKind, StoreBindingSpec, StoreColumnSpec, StoreCommitMode, StoreDriftCheckMode,
    StoreFieldType, UniqueIndexSpec, VersionedStoreSchema, check_migration_chain,
    check_schema_migration, check_store_binding, check_store_no_propagation,
    extract_store_facet_from_ast, validate_store_schema,
};
use zed_intern::Interner;
use zed_span::{FileId, Span};
use zed_syntax::ast::Decl;
use zed_syntax::parse_module;
use zed_types::{TypeArena, TypeNode};

type TestRes = Result<(), Box<dyn Error>>;

fn sp() -> Span {
    Span::synthetic()
}

fn col(sym: zed_intern::SymId, ty: StoreFieldType) -> StoreColumnSpec {
    StoreColumnSpec::new(sym, ty, sp())
}

fn has_change(
    changes: &[zed_check::store_schema::MigrationChange],
    k: MigrationChangeKind,
) -> bool {
    changes.iter().any(|c| c.kind == k)
}

fn orders_v1(interner: &mut Interner) -> VersionedStoreSchema {
    let id = interner.intern("id");
    let email = interner.intern("email");
    let total = interner.intern("total");
    let note = interner.intern("note");
    let tenant = interner.intern("tenant");
    let code = interner.intern("code");
    let idx_tc = interner.intern("uniq_tenant_code");
    VersionedStoreSchema {
        name: interner.intern("orders"),
        version: 1,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/orders.sql".to_owned(),
        columns: vec![
            StoreColumnSpec::new(id, StoreFieldType::Int64, sp()).primary_key(),
            StoreColumnSpec::new(
                email,
                StoreFieldType::Utf8String { max_len: Some(120) },
                sp(),
            )
            .unique(),
            StoreColumnSpec::new(total, StoreFieldType::Int32, sp()),
            StoreColumnSpec::new(note, StoreFieldType::Utf8String { max_len: Some(80) }, sp())
                .nullable(),
            StoreColumnSpec::new(tenant, StoreFieldType::Int32, sp()),
            StoreColumnSpec::new(code, StoreFieldType::Utf8String { max_len: Some(32) }, sp())
                .with_default(),
        ],
        unique_indexes: vec![UniqueIndexSpec {
            name: idx_tc,
            columns: vec![tenant, code],
            span: sp(),
        }],
        span: sp(),
    }
}

#[test]
fn validate_schema_valid_and_query_surface() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let schema = orders_v1(&mut interner);
    let validated = validate_store_schema(&schema, &arena, &interner)
        .map_err(|d| format!("expected valid schema, got {d:?}"))?;

    assert_eq!(validated.version(), 1);
    assert_eq!(validated.column_count(), 6);
    assert_eq!(validated.unique_index_count(), 1);
    assert_eq!(validated.primary_key_indices().len(), 1);
    assert_eq!(validated.unique_column_indices().len(), 1);
    assert!(validated.allows_collision_discharge());
    assert!(validated.is_primary_key(interner.intern("id")));
    assert!(!validated.is_primary_key(interner.intern("email")));
    assert!(validated.is_unique_column(interner.intern("email")));
    assert!(!validated.is_unique_column(interner.intern("total")));
    assert!(
        validated
            .unique_index(interner.intern("uniq_tenant_code"))
            .is_some()
    );
    assert!(validated.unique_index(interner.intern("missing")).is_none());

    // Fingerprint must be column-order and unique-index-order independent.
    let mut with_two_idx = schema.clone();
    with_two_idx.unique_indexes.push(UniqueIndexSpec {
        name: interner.intern("uniq_email_total"),
        columns: vec![interner.intern("email"), interner.intern("total")],
        span: sp(),
    });
    let mut reordered = with_two_idx.clone();
    reordered.columns.reverse();
    reordered.unique_indexes.reverse();
    let v_two = validate_store_schema(&with_two_idx, &arena, &interner)
        .map_err(|d| format!("two-idx schema failed: {d:?}"))?;
    let val_reordered = validate_store_schema(&reordered, &arena, &interner)
        .map_err(|d| format!("reordered schema failed: {d:?}"))?;
    assert_eq!(v_two.fingerprint(), val_reordered.fingerprint());
    assert_eq!(validated.schema().name, schema.name);

    // Exhaustive StoreBackendKind::as_name + StoreFieldType subtype/key/lowering checks.
    assert_eq!(StoreBackendKind::Postgres.as_name(), "postgres");
    assert_eq!(StoreBackendKind::File.as_name(), "file");
    assert_eq!(StoreBackendKind::Kv.as_name(), "kv");
    let mut ty_arena = TypeArena::new();
    let int_sub = StoreFieldType::Semantic(ty_arena.int_ty);
    let any_sup = StoreFieldType::Semantic(ty_arena.any);
    assert!(StoreFieldType::Bool.is_subtype_of(StoreFieldType::Bool, &ty_arena));
    assert!(StoreFieldType::F64.is_subtype_of(StoreFieldType::F64, &ty_arena));
    assert!(StoreFieldType::Timestamp.is_subtype_of(StoreFieldType::Timestamp, &ty_arena));
    assert!(
        StoreFieldType::Bytes { max_len: Some(8) }
            .is_subtype_of(StoreFieldType::Bytes { max_len: Some(16) }, &ty_arena)
    );
    assert!(
        StoreFieldType::Bytes { max_len: Some(8) }
            .is_subtype_of(StoreFieldType::Bytes { max_len: None }, &ty_arena)
    );
    assert!(
        !StoreFieldType::Bytes { max_len: None }
            .is_subtype_of(StoreFieldType::Bytes { max_len: Some(8) }, &ty_arena)
    );
    assert!(int_sub.is_subtype_of(any_sup, &ty_arena));
    assert!(!StoreFieldType::Bool.is_subtype_of(StoreFieldType::Int, &ty_arena));
    for ft in [
        StoreFieldType::Bool,
        StoreFieldType::Int,
        StoreFieldType::Int32,
        StoreFieldType::Int64,
        StoreFieldType::F64,
        StoreFieldType::Utf8String { max_len: None },
        StoreFieldType::Utf8String { max_len: Some(16) },
        StoreFieldType::Bytes { max_len: None },
        StoreFieldType::Bytes { max_len: Some(16) },
        StoreFieldType::Timestamp,
        int_sub,
    ] {
        let _ = ft.lower_to_type_id(&mut ty_arena);
    }
    Ok(())
}

#[test]
fn validate_schema_rejects_malformed_headers_keys_and_indexes() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let fn_ty = arena.func([arena.int_ty], arena.int_ty);

    // 1. Empty name, version 0, empty artifact, missing PK.
    let bad_hdr = VersionedStoreSchema {
        name: interner.intern("   "),
        version: 0,
        kind: StoreBackendKind::Kv,
        commit_strength: PortCommitStrength::Raw,
        schema_artifact: String::new(),
        columns: vec![StoreColumnSpec::new(
            interner.intern("v"),
            StoreFieldType::Bool,
            sp(),
        )],
        unique_indexes: Vec::new(),
        span: sp(),
    };
    let errs = validate_store_schema(&bad_hdr, &arena, &interner)
        .err()
        .ok_or("expected header errors")?;
    assert!(errs.len() >= 4);
    assert!(errs.iter().all(|d| d.code == E_STORE_SCHEMA_INVALID));

    // 2. Live DB URI artifact rejected at compile time.
    let mut live_uri = orders_v1(&mut interner);
    live_uri.schema_artifact = "postgres://prod-db.internal/orders".to_owned();
    let uri_errs = validate_store_schema(&live_uri, &arena, &interner)
        .err()
        .ok_or("expected live URI error")?;
    assert!(
        uri_errs
            .iter()
            .any(|d| d.headline.contains("live database URI"))
    );

    // 3. Duplicate column, empty column, width=0, nullable PK, NaN f64 PK, Fn unique key.
    let c_dup = interner.intern("dup");
    let c_empty = interner.intern("");
    let c_f64 = interner.intern("score");
    let c_fn = interner.intern("cb");
    let c_zero = interner.intern("bad_len");
    let c_zero_b = interner.intern("bad_bytes");
    let bad_cols = VersionedStoreSchema {
        name: interner.intern("broken"),
        version: 1,
        kind: StoreBackendKind::File,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "schemas/broken.zed".to_owned(),
        columns: vec![
            StoreColumnSpec::new(c_empty, StoreFieldType::Int64, sp()),
            StoreColumnSpec::new(c_dup, StoreFieldType::Int64, sp()).primary_key(),
            StoreColumnSpec::new(c_dup, StoreFieldType::Int64, sp()),
            StoreColumnSpec::new(c_f64, StoreFieldType::F64, sp())
                .primary_key()
                .nullable(),
            StoreColumnSpec::new(c_fn, StoreFieldType::Semantic(fn_ty), sp()).unique(),
            StoreColumnSpec::new(
                c_zero,
                StoreFieldType::Utf8String { max_len: Some(0) },
                sp(),
            ),
            StoreColumnSpec::new(c_zero_b, StoreFieldType::Bytes { max_len: Some(0) }, sp()),
        ],
        unique_indexes: vec![
            UniqueIndexSpec {
                name: interner.intern(""),
                columns: vec![c_dup],
                span: sp(),
            },
            UniqueIndexSpec {
                name: interner.intern("idx_a"),
                columns: vec![],
                span: sp(),
            },
            UniqueIndexSpec {
                name: interner.intern("idx_a"),
                columns: vec![c_dup],
                span: sp(),
            },
            UniqueIndexSpec {
                name: interner.intern("idx_bad"),
                columns: vec![c_dup, c_dup, interner.intern("ghost"), c_f64],
                span: sp(),
            },
        ],
        span: sp(),
    };
    let col_errs = validate_store_schema(&bad_cols, &arena, &interner)
        .err()
        .ok_or("expected malformed column/index errors")?;
    assert!(col_errs.len() >= 10);
    assert!(col_errs.iter().any(|d| d.headline.contains("NaN-capable")));
    assert!(col_errs.iter().any(|d| d.headline.contains("non-keyable")));
    assert!(
        col_errs
            .iter()
            .any(|d| d.headline.contains("zero maximum length"))
    );
    assert!(
        col_errs
            .iter()
            .any(|d| d.headline.contains("unknown column"))
    );
    Ok(())
}

#[test]
fn store_binding_subtyping_codecs_collision_and_non_propagation() -> TestRes {
    let mut interner = Interner::new();
    let mut arena = TypeArena::new();
    let schema = orders_v1(&mut interner);

    // 1. Read-only projection: width subtyping + type widening (Int32 -> Int64, varchar(80) -> text).
    let ro_binding = StoreBindingSpec {
        binding_name: interner.intern("orders_ro"),
        schema: schema.clone(),
        program_columns: vec![
            StoreColumnSpec::new(interner.intern("id"), StoreFieldType::Int, sp()).primary_key(),
            StoreColumnSpec::new(interner.intern("total"), StoreFieldType::Int64, sp()),
            StoreColumnSpec::new(
                interner.intern("note"),
                StoreFieldType::Utf8String { max_len: None },
                sp(),
            )
            .nullable(),
        ],
        access_mode: StoreAccessMode::ReadOnly,
        file_codec: None,
        commit_mode: StoreCommitMode::GenerationWave,
        drift_check: StoreDriftCheckMode::OffAssumed,
        uses_collision_discharge: true,
        collision_handled: true,
        span: sp(),
    };
    let checked_ro = check_store_binding(&ro_binding, &mut arena, &mut interner)
        .map_err(|d| format!("ro binding failed: {d:?}"))?;
    assert!(checked_ro.has_assumed_drift_check());
    assert_eq!(checked_ro.drift_check_grade, ProofGrade::Assumed);
    assert!(checked_ro.boundary.stops_fusion);
    assert!(checked_ro.boundary.stops_erasure);
    assert!(checked_ro.boundary.stops_retention);
    assert!(!checked_ro.boundary.propagates_to_derived);
    assert_eq!(checked_ro.boundary.commutes, Commutes::DistinctKeys);
    assert!(checked_ro.column(interner.intern("id")).is_some());
    assert!(matches!(
        arena.get(checked_ro.elaborated_type),
        Some(TypeNode::Morphism { guarantee, .. }) if *guarantee == arena.never
    ));

    // Non-propagation rule: derived collection cannot inherit store facet.
    let derived = interner.intern("filtered_orders");
    check_store_no_propagation(&checked_ro, derived, false, sp(), &interner)
        .map_err(|d| format!("unexpected propagation error: {d:?}"))?;
    let prop_err = check_store_no_propagation(&checked_ro, derived, true, sp(), &interner)
        .err()
        .ok_or("expected propagation error")?;
    assert_eq!(prop_err.code, E_STORE_BINDING_CONTRACT);

    // 2. Read-write file store with lossless CanonicalCodec succeeds (covering required cols, omitting defaulted `code` and nullable `note`).
    let mut file_schema = orders_v1(&mut interner);
    file_schema.kind = StoreBackendKind::File;
    file_schema.schema_artifact = "data/orders.bin".to_owned();
    let rw_file = StoreBindingSpec {
        binding_name: interner.intern("orders_file"),
        schema: file_schema.clone(),
        program_columns: vec![
            StoreColumnSpec::new(interner.intern("id"), StoreFieldType::Int64, sp()).primary_key(),
            StoreColumnSpec::new(
                interner.intern("email"),
                StoreFieldType::Utf8String { max_len: Some(120) },
                sp(),
            )
            .unique(),
            StoreColumnSpec::new(interner.intern("total"), StoreFieldType::Int32, sp()),
            StoreColumnSpec::new(interner.intern("tenant"), StoreFieldType::Int32, sp()),
        ],
        access_mode: StoreAccessMode::ReadWrite,
        file_codec: Some(CodecClass::CanonicalCodec),
        commit_mode: StoreCommitMode::PerWrite,
        drift_check: StoreDriftCheckMode::Enforced,
        uses_collision_discharge: true,
        collision_handled: true,
        span: sp(),
    };
    let checked_rw = check_store_binding(&rw_file, &mut arena, &mut interner)
        .map_err(|d| format!("rw file binding failed: {d:?}"))?;
    assert!(!checked_rw.has_assumed_drift_check());

    // 3. File read-write missing codec and lossy codec both rejected.
    let mut missing_codec = rw_file.clone();
    missing_codec.file_codec = None;
    let err_mc = check_store_binding(&missing_codec, &mut arena, &mut interner)
        .err()
        .ok_or("expected missing codec error")?;
    assert!(err_mc.iter().any(|d| d.code == E_STORE_BINDING_CONTRACT));

    let mut lossy_codec = rw_file.clone();
    lossy_codec.file_codec = Some(CodecClass::LossyCodec);
    let err_lc = check_store_binding(&lossy_codec, &mut arena, &mut interner)
        .err()
        .ok_or("expected lossy codec error")?;
    assert!(err_lc.iter().any(|d| d.code == E_STORE_BINDING_CONTRACT));

    // 4. `#collision` discharge disallowed on `#raw` and unhandled `#collision` rejected on `#transactional`.
    let mut raw_collision = rw_file.clone();
    raw_collision.schema.commit_strength = PortCommitStrength::Raw;
    let err_raw = check_store_binding(&raw_collision, &mut arena, &mut interner)
        .err()
        .ok_or("expected raw collision rejection")?;
    assert!(
        err_raw
            .iter()
            .any(|d| d.code == E_STORE_COLLISION_DISALLOWED)
    );

    let mut unhandled_coll = rw_file.clone();
    unhandled_coll.collision_handled = false;
    let err_uc = check_store_binding(&unhandled_coll, &mut arena, &mut interner)
        .err()
        .ok_or("expected unhandled collision rejection")?;
    assert!(
        err_uc
            .iter()
            .any(|d| d.code == E_STORE_COLLISION_DISALLOWED)
    );

    // 5. Bidirectional subtyping mismatches (unknown col, dup col, read narrowing, write widening,
    //    nullability mismatch, unique mismatch, omitted required NOT NULL col).
    let bad_sub = StoreBindingSpec {
        binding_name: interner.intern("bad_rw"),
        schema: orders_v1(&mut interner),
        program_columns: vec![
            StoreColumnSpec::new(interner.intern("id"), StoreFieldType::Int32, sp()).primary_key(),
            StoreColumnSpec::new(interner.intern("id"), StoreFieldType::Int32, sp()),
            StoreColumnSpec::new(interner.intern("ghost"), StoreFieldType::Bool, sp()),
            StoreColumnSpec::new(
                interner.intern("email"),
                StoreFieldType::Utf8String { max_len: None },
                sp(),
            )
            .nullable(),
            StoreColumnSpec::new(
                interner.intern("note"),
                StoreFieldType::Utf8String { max_len: Some(80) },
                sp(),
            )
            .unique(),
            StoreColumnSpec::new(interner.intern("total"), StoreFieldType::Int32, sp())
                .with_default(),
        ],
        access_mode: StoreAccessMode::ReadWrite,
        file_codec: None,
        commit_mode: StoreCommitMode::GenerationWave,
        drift_check: StoreDriftCheckMode::Enforced,
        uses_collision_discharge: false,
        collision_handled: false,
        span: sp(),
    };
    let sub_errs = check_store_binding(&bad_sub, &mut arena, &mut interner)
        .err()
        .ok_or("expected subtype mismatches")?;
    assert!(sub_errs.len() >= 7);
    assert!(sub_errs.iter().all(|d| d.code == E_STORE_SUBTYPE_MISMATCH));

    // 6. Composite PK elaboration produces tuple key type.
    let mut comp_pk = orders_v1(&mut interner);
    comp_pk.columns[4].primary_key = true;
    let comp_bind = StoreBindingSpec {
        binding_name: interner.intern("comp"),
        schema: comp_pk,
        program_columns: Vec::new(),
        access_mode: StoreAccessMode::ReadOnly,
        file_codec: None,
        commit_mode: StoreCommitMode::GenerationWave,
        drift_check: StoreDriftCheckMode::Enforced,
        uses_collision_discharge: false,
        collision_handled: false,
        span: sp(),
    };
    let checked_comp = check_store_binding(&comp_bind, &mut arena, &mut interner)
        .map_err(|d| format!("composite pk binding failed: {d:?}"))?;
    assert!(matches!(
        arena.get(checked_comp.key_type),
        Some(TypeNode::Tuple(elems)) if elems.len() == 2
    ));
    Ok(())
}

#[test]
fn schema_migration_lossless_evolution_and_chain() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let v1 = orders_v1(&mut interner);

    // v1 -> v2: automatic lossless changes (widen total Int32 -> Int64, widen note varchar(80) -> text,
    // widen tenant NOT NULL -> NULL, add nullable col `memo`, add defaulted col `currency`, drop unique index).
    let mut v2 = v1.clone();
    v2.version = 2;
    v2.columns[2].field_type = StoreFieldType::Int64;
    v2.columns[3].field_type = StoreFieldType::Utf8String { max_len: None };
    v2.columns[4].nullable = true;
    v2.columns[1].unique = false;
    v2.unique_indexes.clear();
    v2.columns.push(
        StoreColumnSpec::new(
            interner.intern("memo"),
            StoreFieldType::Bytes { max_len: Some(256) },
            sp(),
        )
        .nullable(),
    );
    v2.columns.push(
        StoreColumnSpec::new(
            interner.intern("currency"),
            StoreFieldType::Utf8String { max_len: Some(3) },
            sp(),
        )
        .with_default(),
    );

    let plan12 = MigrationPlan::empty(1, 2, sp());
    let rep12 = check_schema_migration(&v1, &v2, &plan12, &arena, &interner)
        .map_err(|d| format!("v1->v2 failed: {d:?}"))?;
    assert!(rep12.is_lossless && rep12.from_version == 1 && rep12.to_version == 2);
    for k in [
        MigrationChangeKind::ColumnWidened,
        MigrationChangeKind::ColumnAddedSafe,
        MigrationChangeKind::ColumnNullabilityWidened,
        MigrationChangeKind::UniqueConstraintDropped,
    ] {
        assert!(has_change(&rep12.changes, k));
    }

    // v2 -> v3: explicit transforms covering Rename, BackfillRequired, ConvertType,
    // CoalesceNull, DropWithTransform (archived), and DeduplicateUnique.
    let id = interner.intern("id");
    let email = interner.intern("email");
    let total_str = interner.intern("total_str");
    let note = interner.intern("note");
    let tenant = interner.intern("tenant");
    let payload = interner.intern("payload");
    let currency = interner.intern("currency");
    let region = interner.intern("region");
    let archive_code = interner.intern("archive_code");
    let idx_er = interner.intern("uniq_email_region");

    let v3 = VersionedStoreSchema {
        name: v2.name,
        version: 3,
        kind: StoreBackendKind::Postgres,
        commit_strength: PortCommitStrength::Transactional,
        schema_artifact: "db/orders_v3.sql".to_owned(),
        columns: vec![
            col(id, StoreFieldType::Int64).primary_key(),
            col(email, StoreFieldType::Utf8String { max_len: Some(120) }).unique(),
            col(total_str, StoreFieldType::Utf8String { max_len: None }),
            col(note, StoreFieldType::Utf8String { max_len: None }).nullable(),
            col(tenant, StoreFieldType::Int32),
            col(payload, StoreFieldType::Bytes { max_len: None }).nullable(),
            col(currency, StoreFieldType::Utf8String { max_len: Some(3) }).with_default(),
            col(region, StoreFieldType::Utf8String { max_len: Some(16) }),
            col(
                archive_code,
                StoreFieldType::Utf8String { max_len: Some(32) },
            )
            .nullable(),
        ],
        unique_indexes: vec![UniqueIndexSpec {
            name: idx_er,
            columns: vec![email, region],
            span: sp(),
        }],
        span: sp(),
    };

    let plan23 = MigrationPlan {
        from_version: 2,
        to_version: 3,
        mode: MigrationMode::StrictLossless,
        span: sp(),
        steps: vec![
            MigrationStep {
                kind: MigrationTransformKind::Rename {
                    from_col: interner.intern("memo"),
                    to_col: payload,
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::BackfillRequired {
                    to_col: region,
                    source_cols: vec![tenant],
                    transform_name: interner.intern("backfill_region"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::ConvertType {
                    from_col: interner.intern("total"),
                    to_col: total_str,
                    lossless: true,
                    transform_name: interner.intern("int_to_decimal"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::CoalesceNull {
                    column: tenant,
                    transform_name: interner.intern("default_tenant_zero"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::DropWithTransform {
                    from_col: interner.intern("code"),
                    archive_col: Some(archive_code),
                    lossless: true,
                    transform_name: interner.intern("archive_code_col"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::DeduplicateUnique {
                    index_name: email,
                    transform_name: interner.intern("dedup_email"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::DeduplicateUnique {
                    index_name: idx_er,
                    transform_name: interner.intern("dedup_email_region"),
                },
                span: sp(),
            },
        ],
    };

    let chain = check_migration_chain(&[v1, v2, v3], &[plan12, plan23], &arena, &interner)
        .map_err(|d| format!("migration chain failed: {d:?}"))?;
    assert_eq!(chain.len(), 2);
    assert!(chain[1].is_lossless);
    for k in [
        MigrationChangeKind::ColumnRenamed,
        MigrationChangeKind::ColumnAddedBackfilled,
        MigrationChangeKind::ColumnConverted,
        MigrationChangeKind::ColumnNullsCoalesced,
        MigrationChangeKind::ColumnDroppedWithTransform,
        MigrationChangeKind::UniqueConstraintAdded,
    ] {
        assert!(has_change(&chain[1].changes, k));
    }
    Ok(())
}

#[test]
fn schema_migration_rejects_breaking_and_lossy_changes_without_transform() -> TestRes {
    let mut interner = Interner::new();
    let arena = TypeArena::new();
    let v1 = orders_v1(&mut interner);

    // 1. Silent drop + type narrowing + NULL->NOT NULL + new required col + new unique + PK change.
    let mut bad_v2 = v1.clone();
    bad_v2.version = 2;
    bad_v2.columns.remove(5); // silent drop of `code`
    bad_v2.columns[0].field_type = StoreFieldType::Int32; // narrowing Int64 -> Int32
    bad_v2.columns[3].nullable = false; // NULL -> NOT NULL
    bad_v2.columns[2].unique = true; // new unique constraint on `total`
    bad_v2.columns[1].primary_key = true; // PK changed!
    bad_v2.columns.push(StoreColumnSpec::new(
        interner.intern("must_have"),
        StoreFieldType::Timestamp,
        sp(),
    ));
    bad_v2.unique_indexes = vec![UniqueIndexSpec {
        name: interner.intern("idx_new"),
        columns: vec![interner.intern("total")],
        span: sp(),
    }];

    let errs = check_schema_migration(
        &v1,
        &bad_v2,
        &MigrationPlan::empty(1, 2, sp()),
        &arena,
        &interner,
    )
    .err()
    .ok_or("expected breaking/lossy migration errors")?;
    assert!(
        errs.iter()
            .any(|d| d.code == E_STORE_MIGRATION_LOSSY && d.headline.contains("dropped"))
    );
    assert!(
        errs.iter()
            .any(|d| d.code == E_STORE_MIGRATION_LOSSY && d.headline.contains("narrowing"))
    );
    assert!(
        errs.iter()
            .any(|d| d.code == E_STORE_MIGRATION_LOSSY && d.headline.contains("NOT NULL"))
    );
    assert!(
        errs.iter()
            .any(|d| d.code == E_STORE_MIGRATION_BREAKING && d.headline.contains("primary key"))
    );
    assert!(
        errs.iter().any(
            |d| d.code == E_STORE_MIGRATION_BREAKING && d.headline.contains("BackfillRequired")
        )
    );
    assert!(
        errs.iter()
            .any(|d| d.code == E_STORE_MIGRATION_BREAKING
                && d.headline.contains("DeduplicateUnique"))
    );

    // 2. Version rollback, plan version mismatch, kind change, commit strength downgrade (incl. Idempotent -> Raw).
    let mut v1_idem = v1.clone();
    v1_idem.commit_strength = PortCommitStrength::Idempotent;
    let mut v2_raw = v1.clone();
    v2_raw.version = 2;
    v2_raw.commit_strength = PortCommitStrength::Raw;
    assert!(
        check_schema_migration(
            &v1_idem,
            &v2_raw,
            &MigrationPlan::empty(1, 2, sp()),
            &arena,
            &interner
        )
        .is_err()
    );

    let mut bad_hdr = v1.clone();
    bad_hdr.version = 1;
    bad_hdr.kind = StoreBackendKind::Kv;
    bad_hdr.commit_strength = PortCommitStrength::Raw;
    let hdr_errs = check_schema_migration(
        &v1,
        &bad_hdr,
        &MigrationPlan::empty(1, 9, sp()),
        &arena,
        &interner,
    )
    .err()
    .ok_or("expected header migration errors")?;
    assert!(hdr_errs.len() >= 4);
    assert!(
        hdr_errs
            .iter()
            .all(|d| d.code == E_STORE_MIGRATION_BREAKING)
    );

    // 3. StrictLossless rejects explicit lossy drop/convert while AllowExplicitLossy accepts
    //    them with `is_lossless == false`; RebuildPrimaryKey is rejected in BOTH modes because
    //    the runtime migration runner forbids primary-key rebuilds.
    let mut v2_lossy = v1.clone();
    v2_lossy.version = 2;
    v2_lossy.columns.remove(3); // drop `note`
    v2_lossy.columns[0].field_type = StoreFieldType::Int32;
    let lossy_steps = vec![
        MigrationStep {
            kind: MigrationTransformKind::DropWithTransform {
                from_col: interner.intern("note"),
                archive_col: None,
                lossless: false,
                transform_name: interner.intern("drop_note"),
            },
            span: sp(),
        },
        MigrationStep {
            kind: MigrationTransformKind::ConvertType {
                from_col: interner.intern("id"),
                to_col: interner.intern("id"),
                lossless: false,
                transform_name: interner.intern("clamp_id"),
            },
            span: sp(),
        },
    ];
    let strict_plan = MigrationPlan {
        from_version: 1,
        to_version: 2,
        steps: lossy_steps.clone(),
        mode: MigrationMode::StrictLossless,
        span: sp(),
    };
    let strict_errs = check_schema_migration(&v1, &v2_lossy, &strict_plan, &arena, &interner)
        .err()
        .ok_or("expected StrictLossless rejection")?;
    assert!(
        strict_errs
            .iter()
            .all(|d| d.code == E_STORE_MIGRATION_LOSSY)
    );

    let allow_lossy = MigrationPlan {
        from_version: 1,
        to_version: 2,
        steps: lossy_steps,
        mode: MigrationMode::AllowExplicitLossy,
        span: sp(),
    };
    let lossy_rep = check_schema_migration(&v1, &v2_lossy, &allow_lossy, &arena, &interner)
        .map_err(|d| format!("AllowExplicitLossy failed: {d:?}"))?;
    assert!(!lossy_rep.is_lossless);

    let mut v2_rekey = v1.clone();
    v2_rekey.version = 2;
    v2_rekey.columns[1].primary_key = true;
    for (mode, injective) in [
        (MigrationMode::StrictLossless, true),
        (MigrationMode::AllowExplicitLossy, false),
    ] {
        let rekey_plan = MigrationPlan {
            from_version: 1,
            to_version: 2,
            steps: vec![MigrationStep {
                kind: MigrationTransformKind::RebuildPrimaryKey {
                    transform_name: interner.intern("rekey"),
                    injective,
                },
                span: sp(),
            }],
            mode,
            span: sp(),
        };
        let rekey_errs = check_schema_migration(&v1, &v2_rekey, &rekey_plan, &arena, &interner)
            .err()
            .ok_or("expected RebuildPrimaryKey rejection")?;
        assert!(
            rekey_errs
                .iter()
                .any(|d| d.code == E_STORE_MIGRATION_BREAKING)
        );
    }

    // 4. Invalid plan step targets: duplicate rename, conflicting target writers, unknown cols, empty transform.
    let mut v2_same = v1.clone();
    v2_same.version = 2;
    let bad_steps = MigrationPlan {
        from_version: 1,
        to_version: 2,
        mode: MigrationMode::StrictLossless,
        span: sp(),
        steps: vec![
            MigrationStep {
                kind: MigrationTransformKind::Rename {
                    from_col: interner.intern("note"),
                    to_col: interner.intern("total"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::Rename {
                    from_col: interner.intern("note"),
                    to_col: interner.intern("total"),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::DeduplicateUnique {
                    index_name: interner.intern("nonexistent_idx"),
                    transform_name: interner.intern(""),
                },
                span: sp(),
            },
            MigrationStep {
                kind: MigrationTransformKind::BackfillRequired {
                    to_col: interner.intern("no_such_target"),
                    source_cols: vec![interner.intern("no_such_source")],
                    transform_name: interner.intern("bf"),
                },
                span: sp(),
            },
        ],
    };
    let step_errs = check_schema_migration(&v1, &v2_same, &bad_steps, &arena, &interner)
        .err()
        .ok_or("expected invalid step errors")?;
    assert!(step_errs.len() >= 6);

    // Unchanged composite unique index across versions succeeds cleanly.
    let unchanged_rep = check_schema_migration(
        &v1,
        &v2_same,
        &MigrationPlan::empty(1, 2, sp()),
        &arena,
        &interner,
    )
    .map_err(|d| format!("unchanged v1->v2 failed: {d:?}"))?;
    assert!(unchanged_rep.is_lossless);
    assert!(unchanged_rep.changes.is_empty());

    // 5. Chain length errors.
    assert!(check_migration_chain(std::slice::from_ref(&v1), &[], &arena, &interner).is_err());
    assert!(check_migration_chain(&[v1, v2_same], &[], &arena, &interner).is_err());
    Ok(())
}

#[test]
fn ast_extract_store_facets_all_backends_and_rejections() -> TestRes {
    let mut interner = Interner::new();
    let src = r#"
orders = {} with store(postgres(sql("db/orders.sql"))) with commit(#transactional) with check(#off) with commitMode(#perWrite);
pg_lit = {} with store(postgres("db/direct.sql")) with bound(16);
cache  = {} with store(file("data/cache.bin", cbor)) with commit(#idempotent);
f_ro   = {} with store(file("data/ro.bin"));
sess   = {} with store(kv("local://sessions")) with commit(#raw) with check(#on) with commitMode(#wave);
plain  = {};
"#;
    let parsed = parse_module(FileId(0), src, &mut interner);
    assert!(parsed.errors.is_empty(), "{:?}", parsed.errors);
    let mut extracted = Vec::new();
    for &decl_id in &parsed.top_decls {
        if let Some(Decl::Bind { value, .. }) = parsed.arena.decl(decl_id) {
            let facet = extract_store_facet_from_ast(&parsed.arena, *value, &interner)
                .map_err(|d| format!("unexpected facet extract error: {d:?}"))?;
            extracted.push(facet);
        }
    }
    assert_eq!(extracted.len(), 6);
    let f0 = extracted[0].as_ref().ok_or("missing orders facet")?;
    assert_eq!(
        (
            f0.kind,
            f0.target_path.as_str(),
            f0.commit_strength,
            f0.drift_check,
            f0.commit_mode
        ),
        (
            StoreBackendKind::Postgres,
            "db/orders.sql",
            PortCommitStrength::Transactional,
            StoreDriftCheckMode::OffAssumed,
            StoreCommitMode::PerWrite
        )
    );
    assert_eq!(
        extracted[1].as_ref().ok_or("pg_lit")?.target_path,
        "db/direct.sql"
    );
    let f1 = extracted[2].as_ref().ok_or("missing cache facet")?;
    assert_eq!(
        (
            f1.kind,
            f1.target_path.as_str(),
            f1.file_codec_name,
            f1.commit_strength
        ),
        (
            StoreBackendKind::File,
            "data/cache.bin",
            Some(interner.intern("cbor")),
            PortCommitStrength::Idempotent
        )
    );
    assert_eq!(extracted[3].as_ref().ok_or("f_ro")?.file_codec_name, None);
    let f2 = extracted[4].as_ref().ok_or("missing sess facet")?;
    assert_eq!(
        (
            f2.kind,
            f2.target_path.as_str(),
            f2.commit_strength,
            f2.drift_check,
            f2.commit_mode
        ),
        (
            StoreBackendKind::Kv,
            "local://sessions",
            PortCommitStrength::Raw,
            StoreDriftCheckMode::Enforced,
            StoreCommitMode::GenerationWave
        )
    );
    assert!(extracted[5].is_none());

    // Malformed store facets rejected cleanly.
    let bad_src = r#"
b1 = {} with store(mysql("x.sql"));
b2 = {} with store(postgres(sql("a.sql"))) with store(kv("b"));
b3 = {} with store(postgres(other("a.sql")));
b4 = {} with store(file("a.bin", 123));
b5 = {} with store(kv(""));
b6 = {} with store(kv("ok")) with commit(#unknown);
b7 = {} with store(kv("ok")) with check(#maybe);
b8 = {} with store(kv("ok")) with commitMode(#bogus);
b9 = {} with store();
b10 = {} with store(42);
b11 = {} with store(postgres(42));
b12 = {} with store(kv(42));
b13 = {} with store(postgres());
b14 = {} with store((f)(1));
b15 = {} with store(kv("ok")) with commit(123);
b16 = {} with store(a:);
"#;
    let bad_parsed = parse_module(FileId(1), bad_src, &mut interner);
    assert!(bad_parsed.errors.is_empty(), "{:?}", bad_parsed.errors);
    for &decl_id in &bad_parsed.top_decls {
        if let Some(Decl::Bind { value, .. }) = bad_parsed.arena.decl(decl_id) {
            let err = extract_store_facet_from_ast(&bad_parsed.arena, *value, &interner)
                .err()
                .ok_or("expected malformed store facet error")?;
            assert_eq!(err.code, E_STORE_BINDING_CONTRACT);
        }
    }
    Ok(())
}
