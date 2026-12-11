//! Unit tests covering schema field types (`i32`, `bytes`), uninterned index
//! column skipping, and lossless/lossy migration `convert:` steps in [`super`].

use zed_intern::Interner;
use zed_span::Span;

use crate::store_schema::{MigrationTransformKind, StoreFieldType};

use super::{parse_migration_plan_static, parse_schema_spec_str, parse_schema_spec_str_mut};

#[test]
fn parse_schema_and_migration_cover_i32_bytes_uninterned_and_convert() {
    let mut interner = Interner::new();
    let sp = Span::synthetic();

    // Parse with `i32`, `bytes`, and unique index via mutable interner.
    let s1 = parse_schema_spec_str_mut(
        "v1:items:kv:idempotent:id=i32!pk,raw=bytes,tag=str|uniq:u_id=id+raw",
        sp,
        &mut interner,
    )
    .expect("mut schema");
    assert_eq!(s1.columns[0].field_type, StoreFieldType::Int32);
    assert_eq!(
        s1.columns[1].field_type,
        StoreFieldType::Bytes { max_len: None }
    );
    assert_eq!(s1.unique_indexes.len(), 1);

    // Read-only parse with an uninterned column inside a unique index skips it cleanly.
    let s2 = parse_schema_spec_str(
        "v1:items:kv:idempotent:id=int32!pk|uniq:u_id=id+never_interned_col",
        sp,
        &interner,
    )
    .expect("ro schema");
    assert_eq!(s2.unique_indexes[0].columns.len(), 1);

    // Non-coalesce `convert:` migration step (lossless `int_to_utf8` and lossy custom).
    let plan = parse_migration_plan_static(
        1,
        2,
        "convert:a->b:int_to_utf8;convert:c->d:custom_lossy",
        sp,
        &mut interner,
    )
    .expect("migration plan");
    assert_eq!(plan.steps.len(), 2);
    assert!(matches!(
        plan.steps[0].kind,
        MigrationTransformKind::ConvertType { lossless: true, .. }
    ));
    assert!(matches!(
        plan.steps[1].kind,
        MigrationTransformKind::ConvertType {
            lossless: false,
            ..
        }
    ));
}
