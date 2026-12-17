//! Targeted unit coverage for `persist_store_host` and `persist_store_host::parse`.

use super::parse::{map_persist_err, record_to_store_row, store_row_to_record};
use super::{
    PersistOpCode, PersistStoreRegistry, RtStoreVal, StoreAtomKind, StoreSymTable, ZST1_MAGIC,
    parse_migration_plan_spec, parse_versioned_schema_spec,
};
use crate::persist_store::PersistError;
use crate::port_cap::PortCaps;
use crate::store_schema::{StoreError, StoreRow, StoreValue};

type TestResult = Result<(), Box<dyn std::error::Error>>;

fn build_zst1(entries: &[(u32, &str)]) -> Vec<u8> {
    let mut out = Vec::new();
    out.extend_from_slice(ZST1_MAGIC);
    out.extend_from_slice(&1u32.to_le_bytes());
    out.extend_from_slice(&2u32.to_le_bytes());
    out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for &(id, name) in entries {
        out.extend_from_slice(&id.to_le_bytes());
        out.extend_from_slice(&(name.len() as u16).to_le_bytes());
        out.extend_from_slice(name.as_bytes());
    }
    out
}

#[test]
fn cov_opcode_from_u8_and_sym_table_edges() {
    for raw in 1u8..=11u8 {
        assert!(PersistOpCode::from_u8(raw).is_some());
    }
    assert!(PersistOpCode::from_u8(0).is_none());
    assert!(PersistOpCode::from_u8(12).is_none());

    let empty = StoreSymTable::decode(&[]);
    assert!(empty.is_some());
    let def = StoreSymTable::default();
    assert!(def.name_of(999).is_none());
    assert!(def.sym_of("missing").is_none());

    assert!(StoreSymTable::decode(b"BAD!012345678901").is_none());
    assert!(StoreSymTable::decode(b"ZST1").is_none());

    let mut trunc = build_zst1(&[(10, "id")]);
    trunc.pop();
    assert!(StoreSymTable::decode(&trunc).is_none());

    let mut trailing = build_zst1(&[(10, "id")]);
    trailing.push(0x99);
    assert!(StoreSymTable::decode(&trailing).is_none());

    let mut bad_utf8 = Vec::new();
    bad_utf8.extend_from_slice(ZST1_MAGIC);
    bad_utf8.extend_from_slice(&1u32.to_le_bytes());
    bad_utf8.extend_from_slice(&2u32.to_le_bytes());
    bad_utf8.extend_from_slice(&1u32.to_le_bytes());
    bad_utf8.extend_from_slice(&10u32.to_le_bytes());
    bad_utf8.extend_from_slice(&2u16.to_le_bytes());
    bad_utf8.extend_from_slice(&[0xff, 0xfe]);
    assert!(StoreSymTable::decode(&bad_utf8).is_none());
}

#[test]
fn cov_schema_and_migration_parsers_all_arms() {
    let spec = concat!(
        "v1:users:file:transactional:",
        "id=int!pk,b=bool!default,i32c=i32,i64c=i64,fc=f64,",
        "s=str(32)!uniq,s2=utf8!null,raw=bytes(16),raw2=bytes,ts=timestamp,",
        "|uniq:idx_ab=s+i32c;"
    );
    assert!(parse_versioned_schema_spec(spec).is_ok());
    assert!(parse_versioned_schema_spec("2:kv_tbl:kv:idempotent:k=str!pk").is_ok());
    assert!(parse_versioned_schema_spec("3:pg:postgres:raw:k=int32!pk,v=int64!unique").is_ok());

    for bad in [
        "badver:t:file:raw:id=int!pk",
        "v1",
        "v1:t",
        "v1:t:file",
        "v1:t:bogus:raw:id=int!pk",
        "v1:t:file:bogus:id=int!pk",
        "v1:t:file:raw",
        "v1:t:file:raw:noequals",
        "v1:t:file:raw:id=unknown_ty",
        "v1:t:file:raw:s=str(abc)",
        "v1:t:file:raw:b=bytes(abc)",
        "v1:t:file:raw:id=int!bogusflag",
        "v1:t:file:raw:id=int!pk|baduniq",
        "v1:t:file:raw:id=int!pk|uniq:noeq",
    ] {
        assert!(parse_versioned_schema_spec(bad).is_err(), "{bad}");
    }

    let plan_spec = concat!(
        "convert:a->a2:identity;",
        "convert:b->b2:int_to_utf8;",
        "convert:c->c2:bool_to_int;",
        "convert:d->d2:clamp_i32;",
        "convert:e->e2:truncate(8);",
        "convert:f->f2:coalesce(42);",
        "backfill:g=null;",
        "backfill:h=#none;",
        "backfill:i=true;",
        "backfill:j=false;",
        "backfill:k=\"quoted\";",
        "backfill:l=bare_str;",
        "rename:m->m2;",
        "drop:n;",
        "drop:o->o_arch;",
        "unique:u_idx;"
    );
    assert!(parse_migration_plan_spec(plan_spec).is_ok());

    for bad in [
        "convert:nocolon",
        "convert:noarrow:identity",
        "convert:a->b:truncate(bad)",
        "convert:a->b:unknown_tf",
        "backfill:noeq",
        "rename:noarrow",
        "unknown:step",
    ] {
        assert!(parse_migration_plan_spec(bad).is_err(), "{bad}");
    }
}

#[test]
fn cov_row_conversion_and_error_mapping() -> TestResult {
    let blob = build_zst1(&[
        (1, "id"),
        (2, "name"),
        (3, "ok"),
        (4, "score"),
        (5, "raw"),
        (6, "opt"),
    ]);
    let syms = StoreSymTable::decode(&blob).ok_or("valid ZST1")?;
    let rec = vec![
        (1, RtStoreVal::Int(7)),
        (2, RtStoreVal::Str("alice".to_owned())),
        (3, RtStoreVal::Bool(true)),
        (4, RtStoreVal::F64(3.5)),
        (5, RtStoreVal::Bytes(vec![1, 2])),
        (6, RtStoreVal::Atom(StoreAtomKind::NoneAtom)),
    ];
    let row = record_to_store_row(&syms, &rec).ok_or("valid row")?;
    let back = store_row_to_record(&syms, &row);
    assert_eq!(back, RtStoreVal::Record(rec));

    // Unknown column in row is skipped on store_row_to_record.
    let mut extra = StoreRow::new();
    extra.set("unmapped", StoreValue::Int(1));
    extra.set("id", StoreValue::Timestamp(99));
    assert_eq!(
        store_row_to_record(&syms, &extra),
        RtStoreVal::Record(vec![(1, RtStoreVal::Int(99))])
    );

    // Invalid atom / unknown sym rejected on record_to_store_row.
    assert!(record_to_store_row(&syms, &[(999, RtStoreVal::Int(1))]).is_none());
    assert!(record_to_store_row(&syms, &[(1, RtStoreVal::Atom(StoreAtomKind::Ok))]).is_none());

    assert_eq!(
        map_persist_err(&PersistError::Store(StoreError::NotFound {
            key: "k".to_owned()
        })),
        RtStoreVal::Atom(StoreAtomKind::NotFound)
    );
    assert_eq!(
        map_persist_err(&PersistError::UniqueCollision {
            index_name: "idx".to_owned(),
            key: "k".to_owned(),
            detail: "dup".to_owned(),
        }),
        RtStoreVal::Atom(StoreAtomKind::Collision)
    );
    assert_eq!(
        map_persist_err(&PersistError::InvalidSchema {
            detail: "bad".to_owned()
        }),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        map_persist_err(&PersistError::Io {
            op: "op".to_owned(),
            path: "/tmp/x".to_owned(),
            detail: "err".to_owned(),
        }),
        RtStoreVal::Atom(StoreAtomKind::IoError)
    );
    Ok(())
}

#[test]
fn cov_registry_execute_all_ops_and_errors() -> TestResult {
    let blob = build_zst1(&[(1, "id"), (2, "val"), (3, "tag")]);
    let syms = StoreSymTable::decode(&blob).ok_or("valid ZST1")?;
    let mut reg = PersistStoreRegistry::new();
    let dbg_str = format!("{reg:?}");
    assert!(dbg_str.contains("open_stores: 0"));

    // Invalid args across all ops.
    for op in [
        PersistOpCode::Open,
        PersistOpCode::Begin,
        PersistOpCode::Put,
        PersistOpCode::Delete,
        PersistOpCode::TxnGet,
        PersistOpCode::Commit,
        PersistOpCode::Rollback,
        PersistOpCode::Get,
        PersistOpCode::Checkpoint,
        PersistOpCode::Migrate,
        PersistOpCode::Close,
    ] {
        assert_eq!(
            reg.execute(op, &syms, &[]),
            RtStoreVal::Atom(StoreAtomKind::Invalid)
        );
    }

    // Bad schema spec on Open.
    assert_eq!(
        reg.execute(
            PersistOpCode::Open,
            &syms,
            &[
                RtStoreVal::Str("bad".to_owned()),
                RtStoreVal::Str(":memory:".to_owned())
            ],
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );

    // Open memory store.
    let v1 = "v1:items:kv:transactional:id=int!pk,val=str";
    let RtStoreVal::Int(sid) = reg.execute(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(v1.to_owned()),
            RtStoreVal::Str(":memory:".to_owned()),
        ],
    ) else {
        return Err("open memory failed".into());
    };

    // Begin, Put, TxnGet, Delete, Rollback.
    let RtStoreVal::Int(t1) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("begin failed".into());
    };
    let row = RtStoreVal::Record(vec![
        (1, RtStoreVal::Int(1)),
        (2, RtStoreVal::Str("hello".to_owned())),
    ]);
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[
                RtStoreVal::Int(t1),
                RtStoreVal::Str("k1".to_owned()),
                row.clone()
            ],
        ),
        RtStoreVal::Int(t1)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("k1".to_owned())],
        ),
        row
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("k1".to_owned())],
        ),
        RtStoreVal::Int(t1)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("k1".to_owned())],
        ),
        RtStoreVal::Atom(StoreAtomKind::NotFound)
    );
    // Close while txn open -> ContractMismatch.
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Rollback, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Atom(StoreAtomKind::Ok)
    );
    // Double rollback / double commit -> ContractMismatch.
    assert_eq!(
        reg.execute(PersistOpCode::Rollback, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );

    // Begin + Put + Commit + Get + Checkpoint + Migrate + Close.
    let RtStoreVal::Int(t2) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("begin t2 failed".into());
    };
    let _ = reg.execute(
        PersistOpCode::Put,
        &syms,
        &[
            RtStoreVal::Int(t2),
            RtStoreVal::Str("k1".to_owned()),
            row.clone(),
        ],
    );
    assert!(matches!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t2)]),
        RtStoreVal::Int(_)
    ));
    assert_eq!(
        reg.execute(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Int(sid), RtStoreVal::Str("k1".to_owned())],
        ),
        row
    );
    assert!(matches!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Int(_)
    ));

    let v2 = "v2:items:kv:transactional:id=int!pk,val=str,tag=str";
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str(v2.to_owned()),
                RtStoreVal::Str("backfill:tag=\"default\"".to_owned()),
            ],
        ),
        RtStoreVal::Int(1)
    );
    // Bad migrate schema & plan.
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str("bad".to_owned()),
                RtStoreVal::Str(String::new()),
            ],
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str(v2.to_owned()),
                RtStoreVal::Str("badstep".to_owned()),
            ],
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );

    // Invalid slot indices.
    assert_eq!(
        reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(999)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(999 << 32), RtStoreVal::Str("k".to_owned())],
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(999 << 32), RtStoreVal::Str("k".to_owned())],
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Int(999), RtStoreVal::Str("k".to_owned())],
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[RtStoreVal::Int(999)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(999),
                RtStoreVal::Str(v2.to_owned()),
                RtStoreVal::Str(String::new()),
            ],
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(999)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );

    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Int(1)
    );
    // Re-allocating reuses freed slot + file open with recover: prefix + Drop with open txn.
    let dir = std::env::temp_dir().join(format!("zed_r2a_psh_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let _ = std::fs::create_dir_all(&dir);
    let rec_path = format!("recover:{}", dir.display());
    let caps = PortCaps::default().allow_write(dir.to_string_lossy().as_ref())?;
    assert_eq!(
        reg.execute_with_caps(
            PersistOpCode::Open,
            &syms,
            &[
                RtStoreVal::Str(v1.to_owned()),
                RtStoreVal::Str(rec_path.clone()),
            ],
            None,
        ),
        RtStoreVal::Atom(StoreAtomKind::PermissionDenied)
    );
    let RtStoreVal::Int(f_sid) = reg.execute_with_caps(
        PersistOpCode::Open,
        &syms,
        &[RtStoreVal::Str(v1.to_owned()), RtStoreVal::Str(rec_path)],
        Some(&caps),
    ) else {
        return Err("sandboxed recover open failed".into());
    };
    let _ = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(f_sid)]);
    drop(reg);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}
