#![expect(
    unsafe_code,
    reason = "testing C-ABI zed_rt_persist_store_op entrypoint and PersistStoreRegistry"
)]

use std::sync::atomic::{AtomicU64, Ordering};

use zed_rt::abi_persist_store::zed_rt_persist_store_op;
use zed_rt::{
    OwnedWord, PersistOpCode, PersistStoreRegistry, RtContext, RtStoreVal, StoreAtomKind,
    StoreSymTable, Word, ZST1_MAGIC, builtin_atom, parse_migration_plan_spec,
    parse_versioned_schema_spec,
};

type TestRes = Result<(), Box<dyn std::error::Error>>;

const NONE_ATOM: u32 = 0x5555;

static TMP_SEQ: AtomicU64 = AtomicU64::new(1);

fn temp_store_dir(tag: &str) -> std::path::PathBuf {
    let seq = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("zed_w2_ps_{tag}_{}_{seq}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    dir
}

fn encode_zst1(ok_sym: u32, cm_sym: u32, entries: &[(u32, &str)]) -> Vec<u8> {
    let mut buf = Vec::new();
    buf.extend_from_slice(ZST1_MAGIC);
    buf.extend_from_slice(&ok_sym.to_le_bytes());
    buf.extend_from_slice(&cm_sym.to_le_bytes());
    buf.extend_from_slice(&(entries.len() as u32).to_le_bytes());
    for &(id, name) in entries {
        buf.extend_from_slice(&id.to_le_bytes());
        buf.extend_from_slice(&(name.len() as u16).to_le_bytes());
        buf.extend_from_slice(name.as_bytes());
    }
    buf
}

fn pack_atoms() -> (u64, u64, u64) {
    let p0 = u64::from(builtin_atom::NOT_FOUND) | (u64::from(builtin_atom::COLLISION) << 32);
    let p1 = u64::from(builtin_atom::IO_ERROR) | (u64::from(builtin_atom::INVALID_LIMIT) << 32);
    let p2 = u64::from(NONE_ATOM) | (u64::from(builtin_atom::ALLOC_FAILED) << 32);
    (p0, p1, p2)
}

unsafe fn call_store_op(
    ctx: *mut RtContext,
    p0: u64,
    p1: u64,
    p2: u64,
    args_ptr: *const Word,
    args_len: usize,
) -> Word {
    let p3 = u64::from(builtin_atom::PERMISSION_DENIED);
    // SAFETY: Forwarded with caller's C-ABI preconditions.
    unsafe { zed_rt_persist_store_op(ctx, p0, p1, p2, p3, args_ptr, args_len) }
}

#[test]
fn persist_parse_sym_table_schema_and_migration_specs() -> TestRes {
    assert_eq!(PersistOpCode::from_u8(0), None);
    for raw in 1u8..=11 {
        assert!(PersistOpCode::from_u8(raw).is_some());
    }
    assert_eq!(PersistOpCode::from_u8(12), None);

    // StoreSymTable::decode edge cases
    let empty_syms = StoreSymTable::decode(&[]).ok_or("empty decode")?;
    assert_eq!(empty_syms.ok_sym, builtin_atom::OK);
    assert_eq!(empty_syms.name_of(1), None);
    assert_eq!(empty_syms.sym_of("x"), None);

    assert!(StoreSymTable::decode(b"short").is_none());
    assert!(StoreSymTable::decode(b"BAD!000011112222").is_none());

    let mut bad_hdr = encode_zst1(10, 11, &[]);
    bad_hdr[12..16].copy_from_slice(&1u32.to_le_bytes());
    assert!(StoreSymTable::decode(&bad_hdr).is_none());

    let mut bad_payload = bad_hdr.clone();
    bad_payload.extend_from_slice(&1u32.to_le_bytes());
    bad_payload.extend_from_slice(&5u16.to_le_bytes());
    bad_payload.extend_from_slice(b"ab");
    assert!(StoreSymTable::decode(&bad_payload).is_none());

    let mut bad_utf8 = bad_hdr;
    bad_utf8.extend_from_slice(&1u32.to_le_bytes());
    bad_utf8.extend_from_slice(&2u16.to_le_bytes());
    bad_utf8.extend_from_slice(&[0xff, 0xfe]);
    assert!(StoreSymTable::decode(&bad_utf8).is_none());

    let mut trailing = encode_zst1(10, 11, &[(2, "b"), (1, "a")]);
    trailing.push(0);
    assert!(StoreSymTable::decode(&trailing).is_none());

    let good_blob = encode_zst1(10, 11, &[(2, "b"), (1, "a")]);
    let syms = StoreSymTable::decode(&good_blob).ok_or("good decode")?;
    assert_eq!(syms.name_of(1), Some("a"));
    assert_eq!(syms.name_of(2), Some("b"));
    assert_eq!(syms.sym_of("a"), Some(1));
    assert_eq!(syms.sym_of("missing"), None);

    // Schema parser: all store kinds, commit strengths, column types, flags, unique indexes
    let s1 = parse_versioned_schema_spec(
        "v1:users:file:transactional:id=int!pk, flag=bool, i32c=i32, i64c=int64, \
         fc=f64, sc=str!uniq, snc=str(16)!null!default, bc=bytes, bnc=bytes(8), \
         tc=ts, , |uniq:u_idx=sc+i32c; ;",
    )?;
    assert_eq!(s1.version(), 1);

    let s2 = parse_versioned_schema_spec("2:kv_tbl:kv:idempotent:k=utf8!pk, v=int32!unique")?;
    assert_eq!(s2.version(), 2);

    let s3 = parse_versioned_schema_spec("v3:pg_tbl:postgres:raw:k=timestamp!pk, v=bool!nullable")?;
    assert_eq!(s3.version(), 3);

    for bad in [
        "vx:a:file:raw:id=int!pk",
        "v1",
        "v1:a",
        "v1:a:unknown:raw:id=int!pk",
        "v1:a:file",
        "v1:a:file:unknown:id=int!pk",
        "v1:a:file:raw",
        "v1:a:file:raw:badcol",
        "v1:a:file:raw:id=int!bogusflag",
        "v1:a:file:raw:id=str(nope)",
        "v1:a:file:raw:id=bytes(nope)",
        "v1:a:file:raw:id=mystery",
        "v1:a:file:raw:id=int!pk|baduniq",
        "v1:a:file:raw:id=int!pk|uniq:noeq",
    ] {
        assert!(
            parse_versioned_schema_spec(bad).is_err(),
            "should fail: {bad}"
        );
    }

    let plan = parse_migration_plan_spec(
        " ; convert:a->a2:identity; convert:b->b2:int_to_utf8; convert:c->c2:bool_to_int; \
         convert:d->d2:clamp_i32; convert:e->e2:truncate(12); \
         convert:f->f2:coalesce(null); convert:g->g2:coalesce(#none); \
         convert:h->h2:coalesce(true); convert:i->i2:coalesce(false); \
         convert:j->j2:coalesce(\"hi\"); convert:k->k2:coalesce(42); \
         convert:l->l2:coalesce(bareword); \
         backfill:m=7; rename:old->new; drop:gone; drop:old2->arch; unique:u1",
    )?;
    assert!(!plan.steps.is_empty());

    for bad in [
        "convert:missingcolon",
        "convert:noarrow:identity",
        "convert:a->b:truncate(bad)",
        "convert:a->b:unknown_tf",
        "backfill:noeq",
        "rename:noarrow",
        "bogus:xyz",
    ] {
        assert!(
            parse_migration_plan_spec(bad).is_err(),
            "should fail: {bad}"
        );
    }
    Ok(())
}

#[test]
fn persist_registry_direct_lifecycle_and_errors() -> TestRes {
    let mut reg = PersistStoreRegistry::new();
    let dbg_str = format!("{reg:?}");
    assert!(dbg_str.contains("open_stores: 0"));

    let blob = encode_zst1(
        builtin_atom::OK,
        builtin_atom::CONTRACT_MISMATCH,
        &[
            (1, "id"),
            (2, "name"),
            (3, "ok"),
            (4, "score"),
            (5, "raw"),
            (6, "note"),
            (7, "extra"),
        ],
    );
    let syms = StoreSymTable::decode(&blob).ok_or("decode")?;
    let schema =
        "v1:items:file:transactional:id=int!pk,name=str,ok=bool,score=f64,raw=bytes,note=str!null";

    assert_eq!(
        reg.execute(PersistOpCode::Open, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Open,
            &syms,
            &[
                RtStoreVal::Str("bad".into()),
                RtStoreVal::Str(":memory:".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Begin, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(99)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Put, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[
                RtStoreVal::Int(99i64 << 32),
                RtStoreVal::Str("k".into()),
                RtStoreVal::Record(vec![])
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Delete, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(99i64 << 32), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::TxnGet, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(99i64 << 32), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Commit, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Commit,
            &syms,
            &[RtStoreVal::Int(99i64 << 32)]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Rollback, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Rollback,
            &syms,
            &[RtStoreVal::Int(99i64 << 32)]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Get, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Str("x".into()), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Int(99), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[RtStoreVal::Int(99)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Migrate, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Str("x".into()),
                RtStoreVal::Str("a".into()),
                RtStoreVal::Str("b".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(99),
                RtStoreVal::Str("a".into()),
                RtStoreVal::Str("b".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(99)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );

    let RtStoreVal::Int(sid) = reg.execute(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema.into()),
            RtStoreVal::Str(":memory:".into()),
        ],
    ) else {
        return Err("expected store id".into());
    };
    assert!(format!("{reg:?}").contains("open_stores: 1"));
    // Open error on impossible file path (L204)
    assert_eq!(
        reg.execute(
            PersistOpCode::Open,
            &syms,
            &[
                RtStoreVal::Str(schema.into()),
                RtStoreVal::Str("/dev/null/impossible_zed_dir".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::IoError)
    );

    assert_eq!(
        reg.execute(
            PersistOpCode::Get,
            &syms,
            &[RtStoreVal::Int(sid), RtStoreVal::Str("k1".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::NotFound)
    );

    let RtStoreVal::Int(t1) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("expected txn token".into());
    };
    let bad_txn_tok = (sid << 32) | 99;
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[
                RtStoreVal::Int(bad_txn_tok),
                RtStoreVal::Str("k".into()),
                RtStoreVal::Record(vec![])
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(bad_txn_tok), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(bad_txn_tok), RtStoreVal::Str("k".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[
                RtStoreVal::Int(t1),
                RtStoreVal::Str("k1".into()),
                RtStoreVal::Record(vec![(999, RtStoreVal::Int(1))])
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[
                RtStoreVal::Int(t1),
                RtStoreVal::Str("k1".into()),
                RtStoreVal::Record(vec![(1, RtStoreVal::Atom(StoreAtomKind::Ok))])
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );

    let full_row = RtStoreVal::Record(vec![
        (1, RtStoreVal::Int(7)),
        (2, RtStoreVal::Str("alice".into())),
        (3, RtStoreVal::Bool(true)),
        (4, RtStoreVal::F64(1.5)),
        (5, RtStoreVal::Bytes(vec![1, 2, 3])),
        (6, RtStoreVal::Atom(StoreAtomKind::NoneAtom)),
    ]);
    assert_eq!(
        reg.execute(
            PersistOpCode::Put,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("k1".into()), full_row]
        ),
        RtStoreVal::Int(t1)
    );
    assert!(matches!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("k1".into())]
        ),
        RtStoreVal::Record(_)
    ));
    assert_eq!(
        reg.execute(
            PersistOpCode::TxnGet,
            &syms,
            &[RtStoreVal::Int(t1), RtStoreVal::Str("nope".into())]
        ),
        RtStoreVal::Atom(StoreAtomKind::NotFound)
    );
    // Close, Checkpoint, and Migrate while txn open -> ContractMismatch (hits L368, L400)
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    let v2_early = "v2:items:file:transactional:id=int!pk,name=str,ok=bool,score=f64,raw=bytes,note=str!null,extra=int!default";
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str(v2_early.into()),
                RtStoreVal::Str("backfill:extra=1".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert!(matches!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Int(_)
    ));
    assert_eq!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Rollback, &syms, &[RtStoreVal::Int(t1)]),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );

    let partial_blob = encode_zst1(
        builtin_atom::OK,
        builtin_atom::CONTRACT_MISMATCH,
        &[(1, "id")],
    );
    let partial_syms = StoreSymTable::decode(&partial_blob).ok_or("partial")?;
    assert!(matches!(
        reg.execute(PersistOpCode::Get, &partial_syms, &[RtStoreVal::Int(sid), RtStoreVal::Str("k1".into())]),
        RtStoreVal::Record(fs) if fs.len() == 1
    ));

    let RtStoreVal::Int(t2) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("t2".into());
    };
    let RtStoreVal::Int(t3) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("t3".into());
    };
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(t2), RtStoreVal::Str("k1".into())]
        ),
        RtStoreVal::Int(t2)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Rollback, &syms, &[RtStoreVal::Int(t2)]),
        RtStoreVal::Atom(StoreAtomKind::Ok)
    );
    let RtStoreVal::Int(t4) = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(sid)])
    else {
        return Err("t4".into());
    };
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(t3), RtStoreVal::Str("k1".into())]
        ),
        RtStoreVal::Int(t3)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Delete,
            &syms,
            &[RtStoreVal::Int(t4), RtStoreVal::Str("k1".into())]
        ),
        RtStoreVal::Int(t4)
    );
    assert!(matches!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t3)]),
        RtStoreVal::Int(_)
    ));
    assert_eq!(
        reg.execute(PersistOpCode::Commit, &syms, &[RtStoreVal::Int(t4)]),
        RtStoreVal::Atom(StoreAtomKind::Collision)
    );

    assert!(matches!(
        reg.execute(PersistOpCode::Checkpoint, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Int(_)
    ));
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str("bad".into()),
                RtStoreVal::Str(String::new())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str(schema.into()),
                RtStoreVal::Str("badstep".into())
            ]
        ),
        RtStoreVal::Atom(StoreAtomKind::ContractMismatch)
    );
    let v2 = "v2:items:file:transactional:id=int!pk,name=str,ok=bool,score=f64,raw=bytes,note=str!null,extra=int!default";
    assert_eq!(
        reg.execute(
            PersistOpCode::Migrate,
            &syms,
            &[
                RtStoreVal::Int(sid),
                RtStoreVal::Str(v2.into()),
                RtStoreVal::Str("backfill:extra=9".into())
            ]
        ),
        RtStoreVal::Int(0)
    );

    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Int(0)
    );
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(sid)]),
        RtStoreVal::Atom(StoreAtomKind::Invalid)
    );

    let dir = temp_store_dir("file");
    let dir_s = dir.to_string_lossy().into_owned();
    let RtStoreVal::Int(fsid) = reg.execute(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema.into()),
            RtStoreVal::Str(dir_s.clone()),
        ],
    ) else {
        return Err("file open".into());
    };
    assert_eq!(fsid, 0);
    assert_eq!(
        reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(fsid)]),
        RtStoreVal::Int(0)
    );

    // Close error (L425): remove store dir and replace with a file so cleanup_stale_temps fails
    let dir_err = temp_store_dir("close_err");
    let dir_err_s = dir_err.to_string_lossy().into_owned();
    let RtStoreVal::Int(esid) = reg.execute(
        PersistOpCode::Open,
        &syms,
        &[RtStoreVal::Str(schema.into()), RtStoreVal::Str(dir_err_s)],
    ) else {
        return Err("file open close_err".into());
    };
    let _ = std::fs::remove_dir_all(&dir_err);
    std::fs::write(&dir_err, b"not a dir")?;
    let _ = reg.execute(PersistOpCode::Close, &syms, &[RtStoreVal::Int(esid)]);
    let _ = std::fs::remove_file(&dir_err);

    let recover_path = format!("recover:{dir_s}");
    let RtStoreVal::Int(rsid) = reg.execute(
        PersistOpCode::Open,
        &syms,
        &[
            RtStoreVal::Str(schema.into()),
            RtStoreVal::Str(recover_path),
        ],
    ) else {
        return Err("recover open".into());
    };
    let _ = reg.execute(PersistOpCode::Begin, &syms, &[RtStoreVal::Int(rsid)]);
    drop(reg);
    let _ = std::fs::remove_dir_all(&dir);
    Ok(())
}

#[test]
fn persist_store_cabi_all_types_and_errors() -> TestRes {
    let (p0, p1, p2) = pack_atoms();
    // SAFETY: Null ctx is explicitly handled fail-closed by `zed_rt_persist_store_op`.
    let r_null = unsafe { call_store_op(std::ptr::null_mut(), p0, p1, p2, std::ptr::null(), 0) };
    assert_eq!(r_null.as_atom(), Some(builtin_atom::TYPE_MISMATCH));

    let mut ctx = RtContext::new(256);
    let ctx_ptr = std::ptr::from_mut(&mut ctx);

    let one_arg = [Word::int(1)];
    // SAFETY: Valid `ctx_ptr` and stack slice.
    let r_short = unsafe { call_store_op(ctx_ptr, p0, p1, p2, one_arg.as_ptr(), one_arg.len()) };
    assert_eq!(r_short.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let bad_op = [Word::int(99), Word::int(0)];
    // SAFETY: Valid `ctx_ptr` and stack slice.
    let r_bad_op = unsafe { call_store_op(ctx_ptr, p0, p1, p2, bad_op.as_ptr(), bad_op.len()) };
    assert_eq!(r_bad_op.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let non_bytes_sym = [Word::int(1), Word::int(5)];
    // SAFETY: Valid `ctx_ptr` and stack slice.
    let r_non_bytes = unsafe {
        call_store_op(
            ctx_ptr,
            p0,
            p1,
            p2,
            non_bytes_sym.as_ptr(),
            non_bytes_sym.len(),
        )
    };
    assert_eq!(r_non_bytes.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let bad_blob_w = ctx.heap.alloc_bytes_owned(b"BAD!")?;
    let bad_sym_args = [Word::int(1), bad_blob_w.as_raw_word()];
    // SAFETY: Valid `ctx_ptr` and live heap words.
    let r_bad_sym = unsafe {
        call_store_op(
            ctx_ptr,
            p0,
            p1,
            p2,
            bad_sym_args.as_ptr(),
            bad_sym_args.len(),
        )
    };
    assert_eq!(r_bad_sym.as_atom(), Some(builtin_atom::INVALID_LIMIT));
    ctx.heap.release(bad_blob_w)?;

    let sym_bytes = encode_zst1(
        builtin_atom::OK,
        builtin_atom::CONTRACT_MISMATCH,
        &[
            (1, "id"),
            (2, "name"),
            (3, "ok"),
            (4, "score"),
            (5, "raw"),
            (6, "note"),
        ],
    );
    let sym_w = ctx.heap.alloc_bytes_owned(&sym_bytes)?;

    let tup_w = ctx.heap.alloc_tuple_owned(&[])?;
    let bad_arg_atom = [
        Word::int(8),
        sym_w.as_raw_word(),
        Word::atom(builtin_atom::OK),
    ];
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_ba = unsafe {
        call_store_op(
            ctx_ptr,
            p0,
            p1,
            p2,
            bad_arg_atom.as_ptr(),
            bad_arg_atom.len(),
        )
    };
    assert_eq!(r_ba.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let bad_arg_tup = [Word::int(8), sym_w.as_raw_word(), tup_w.as_raw_word()];
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_bt =
        unsafe { call_store_op(ctx_ptr, p0, p1, p2, bad_arg_tup.as_ptr(), bad_arg_tup.len()) };
    assert_eq!(r_bt.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let bad_rec = ctx.heap.alloc_record_owned(&[(1, &tup_w)])?;
    let bad_rec_args = [Word::int(3), sym_w.as_raw_word(), bad_rec.as_raw_word()];
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_br = unsafe {
        call_store_op(
            ctx_ptr,
            p0,
            p1,
            p2,
            bad_rec_args.as_ptr(),
            bad_rec_args.len(),
        )
    };
    assert_eq!(r_br.as_atom(), Some(builtin_atom::INVALID_LIMIT));
    ctx.heap.release(bad_rec)?;
    ctx.heap.release(tup_w)?;

    let payload_b = ctx.heap.alloc_bytes_owned(b"xy")?;
    let scalar_probe = [
        Word::int(8),
        sym_w.as_raw_word(),
        Word::bool(true),
        Word::f64(2.5),
        Word::atom(NONE_ATOM),
        payload_b.as_raw_word(),
    ];
    // SAFETY: Valid `ctx_ptr` and live words.
    let r_sp = unsafe {
        call_store_op(
            ctx_ptr,
            p0,
            p1,
            p2,
            scalar_probe.as_ptr(),
            scalar_probe.len(),
        )
    };
    assert_eq!(r_sp.as_atom(), Some(builtin_atom::INVALID_LIMIT));

    let schema_w = ctx.heap.alloc_rope_str_owned(
        "v1:abi:file:transactional:id=int!pk,name=str,ok=bool,score=f64,raw=bytes,note=str!null",
    )?;
    let path_w = ctx.heap.alloc_rope_str_owned(":memory:")?;
    let key_w = ctx.heap.alloc_rope_str_owned("row1")?;
    let name_w = ctx.heap.alloc_rope_str_owned("bob")?;
    let int_w = OwnedWord::int(11);
    let bool_w = OwnedWord::bool(false);
    let f64_w = OwnedWord::f64(3.25);
    let none_w = OwnedWord::atom(NONE_ATOM);
    let rec_w = ctx.heap.alloc_record_owned(&[
        (1, &int_w),
        (2, &name_w),
        (3, &bool_w),
        (4, &f64_w),
        (5, &payload_b),
        (6, &none_w),
    ])?;

    let open_args = [
        Word::int(1),
        sym_w.as_raw_word(),
        schema_w.as_raw_word(),
        path_w.as_raw_word(),
    ];
    // SAFETY: Valid `ctx_ptr` and live words.
    let sid = unsafe { call_store_op(ctx_ptr, p0, p1, p2, open_args.as_ptr(), open_args.len()) };
    assert_eq!(sid.as_int(), Some(0));

    let begin_args = [Word::int(2), sym_w.as_raw_word(), sid];
    // SAFETY: Valid `ctx_ptr` and live words.
    let tok = unsafe { call_store_op(ctx_ptr, p0, p1, p2, begin_args.as_ptr(), begin_args.len()) };
    assert!(tok.as_int().is_some());

    let put_args = [
        Word::int(3),
        sym_w.as_raw_word(),
        tok,
        key_w.as_raw_word(),
        rec_w.as_raw_word(),
    ];
    // SAFETY: Valid `ctx_ptr` and live words.
    let put_r = unsafe { call_store_op(ctx_ptr, p0, p1, p2, put_args.as_ptr(), put_args.len()) };
    assert_eq!(put_r, tok);

    let commit_args = [Word::int(6), sym_w.as_raw_word(), tok];
    // SAFETY: Valid `ctx_ptr` and live words.
    let commit_gen =
        unsafe { call_store_op(ctx_ptr, p0, p1, p2, commit_args.as_ptr(), commit_args.len()) };
    assert!(commit_gen.as_int().is_some());

    let get_args = [Word::int(8), sym_w.as_raw_word(), sid, key_w.as_raw_word()];
    // SAFETY: Valid `ctx_ptr` and live words.
    let got = unsafe { call_store_op(ctx_ptr, p0, p1, p2, get_args.as_ptr(), get_args.len()) };
    assert!(got.is_heap_ptr());
    // SAFETY: `got` is a newly owned heap word returned by `zed_rt_persist_store_op`.
    let got_ow = unsafe { OwnedWord::from_raw_word(&ctx.heap, got)? };
    ctx.heap.release(got_ow)?;

    // OOM on write_store_val -> ALLOC_FAILED
    let mut oom_ctx = RtContext::with_limits(256, 16_384);
    let oom_ptr = std::ptr::from_mut(&mut oom_ctx);
    let oom_sym = oom_ctx.heap.alloc_bytes_owned(&sym_bytes)?;
    let oom_schema = oom_ctx
        .heap
        .alloc_rope_str_owned("v1:o:file:transactional:id=int!pk,name=str")?;
    let oom_path = oom_ctx.heap.alloc_rope_str_owned(":memory:")?;
    let oom_key = oom_ctx.heap.alloc_rope_str_owned("k")?;
    let oom_val = oom_ctx.heap.alloc_rope_str_owned(&"x".repeat(4096))?;
    let oom_rec = oom_ctx
        .heap
        .alloc_record_owned(&[(1, &int_w), (2, &oom_val)])?;
    let o1 = [
        Word::int(1),
        oom_sym.as_raw_word(),
        oom_schema.as_raw_word(),
        oom_path.as_raw_word(),
    ];
    // SAFETY: Valid `oom_ptr` and live words.
    let osid = unsafe { call_store_op(oom_ptr, p0, p1, p2, o1.as_ptr(), o1.len()) };
    let o2 = [Word::int(2), oom_sym.as_raw_word(), osid];
    // SAFETY: Valid `oom_ptr` and live words.
    let otok = unsafe { call_store_op(oom_ptr, p0, p1, p2, o2.as_ptr(), o2.len()) };
    let o3 = [
        Word::int(3),
        oom_sym.as_raw_word(),
        otok,
        oom_key.as_raw_word(),
        oom_rec.as_raw_word(),
    ];
    // SAFETY: Valid `oom_ptr` and live words.
    let _ = unsafe { call_store_op(oom_ptr, p0, p1, p2, o3.as_ptr(), o3.len()) };
    let o6 = [Word::int(6), oom_sym.as_raw_word(), otok];
    // SAFETY: Valid `oom_ptr` and live words.
    let _ = unsafe { call_store_op(oom_ptr, p0, p1, p2, o6.as_ptr(), o6.len()) };
    let mut fillers = Vec::new();
    while let Ok(f) = oom_ctx.heap.alloc_bytes_owned(&[0u8; 512]) {
        fillers.push(f);
    }
    let o8 = [
        Word::int(8),
        oom_sym.as_raw_word(),
        osid,
        oom_key.as_raw_word(),
    ];
    // SAFETY: Valid `oom_ptr` and live words.
    let oom_res = unsafe { call_store_op(oom_ptr, p0, p1, p2, o8.as_ptr(), o8.len()) };
    assert_eq!(oom_res.as_atom(), Some(builtin_atom::ALLOC_FAILED));
    for f in fillers {
        oom_ctx.heap.release(f)?;
    }
    let o11 = [Word::int(11), oom_sym.as_raw_word(), osid];
    // SAFETY: Valid `oom_ptr` and live words.
    let _ = unsafe { call_store_op(oom_ptr, p0, p1, p2, o11.as_ptr(), o11.len()) };
    oom_ctx.heap.release(oom_rec)?;
    oom_ctx.heap.release(oom_val)?;
    oom_ctx.heap.release(oom_key)?;
    oom_ctx.heap.release(oom_path)?;
    oom_ctx.heap.release(oom_schema)?;
    oom_ctx.heap.release(oom_sym)?;
    assert_eq!(oom_ctx.heap.live_objects(), 0);

    // Exercise all StoreAtomKind variants & null_heap_word through C-ABI zed_rt_persist_store_op
    let miss_k = ctx.heap.alloc_rope_str_owned("missing_k")?;
    let bad_path = ctx
        .heap
        .alloc_rope_str_owned("/dev/null/impossible_zed_abi")?;
    let io_grant_dir = temp_store_dir("cabi_io_grant");
    std::fs::create_dir_all(&io_grant_dir)?;
    let blocker_file = io_grant_dir.join("blocker_file");
    std::fs::write(&blocker_file, b"not a dir")?;
    let io_grant_s = io_grant_dir.to_string_lossy().into_owned();
    let blocker_child_s = blocker_file.join("sub").to_string_lossy().into_owned();
    let blocker_w = ctx.heap.alloc_rope_str_owned(&blocker_child_s)?;
    // SAFETY: Null heap word returns NotHeapPtr cleanly without deref.
    let nhw = unsafe { Word::from_raw_parts(zed_rt::tag::HEAP_PTR, 0) };
    // SAFETY: Valid `ctx_ptr` and live words.
    unsafe {
        // read_store_word header_inner error
        let nh_args = [Word::int(8), sym_w.as_raw_word(), nhw];
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, nh_args.as_ptr(), nh_args.len()).as_atom(),
            Some(builtin_atom::INVALID_LIMIT)
        );
        // PermissionDenied atom when no PortCaps grant exists (including p3 == 0 fallback)
        let denied_args = [
            Word::int(1),
            sym_w.as_raw_word(),
            schema_w.as_raw_word(),
            bad_path.as_raw_word(),
        ];
        assert_eq!(
            zed_rt_persist_store_op(
                ctx_ptr,
                p0,
                p1,
                p2,
                0,
                denied_args.as_ptr(),
                denied_args.len()
            )
            .as_atom(),
            Some(builtin_atom::PERMISSION_DENIED)
        );
        // IoError atom when PortCaps explicitly grants root but child traverses a regular file
        let caps = zed_rt::PortCaps::deny_all().allow_write(&io_grant_s)?;
        (*ctx_ptr).set_ports(Box::new(zed_rt::StdPortHost::new(caps)));
        let io_args = [
            Word::int(1),
            sym_w.as_raw_word(),
            schema_w.as_raw_word(),
            blocker_w.as_raw_word(),
        ];
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, io_args.as_ptr(), io_args.len()).as_atom(),
            Some(builtin_atom::IO_ERROR)
        );
        // NotFound atom
        let nf_args = [Word::int(8), sym_w.as_raw_word(), sid, miss_k.as_raw_word()];
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, nf_args.as_ptr(), nf_args.len()).as_atom(),
            Some(builtin_atom::NOT_FOUND)
        );
        // Rollback -> Ok atom, Close with active txn -> ContractMismatch, Collision
        let tb1 = call_store_op(ctx_ptr, p0, p1, p2, begin_args.as_ptr(), begin_args.len());
        let tb2 = call_store_op(ctx_ptr, p0, p1, p2, begin_args.as_ptr(), begin_args.len());
        let tb3 = call_store_op(ctx_ptr, p0, p1, p2, begin_args.as_ptr(), begin_args.len());
        let cl_open = [Word::int(11), sym_w.as_raw_word(), sid];
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, cl_open.as_ptr(), cl_open.len()).as_atom(),
            Some(builtin_atom::CONTRACT_MISMATCH)
        );
        let rb_args = [Word::int(7), sym_w.as_raw_word(), tb1];
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, rb_args.as_ptr(), rb_args.len()).as_atom(),
            Some(builtin_atom::OK)
        );
        let d2 = [Word::int(4), sym_w.as_raw_word(), tb2, key_w.as_raw_word()];
        let d3 = [Word::int(4), sym_w.as_raw_word(), tb3, key_w.as_raw_word()];
        let _ = call_store_op(ctx_ptr, p0, p1, p2, d2.as_ptr(), d2.len());
        let _ = call_store_op(ctx_ptr, p0, p1, p2, d3.as_ptr(), d3.len());
        let c2 = [Word::int(6), sym_w.as_raw_word(), tb2];
        let c3 = [Word::int(6), sym_w.as_raw_word(), tb3];
        let _ = call_store_op(ctx_ptr, p0, p1, p2, c2.as_ptr(), c2.len());
        assert_eq!(
            call_store_op(ctx_ptr, p0, p1, p2, c3.as_ptr(), c3.len()).as_atom(),
            Some(builtin_atom::COLLISION)
        );
    }
    let _ = std::fs::remove_dir_all(&io_grant_dir);
    ctx.heap.release(blocker_w)?;
    ctx.heap.release(bad_path)?;
    ctx.heap.release(miss_k)?;

    let close_args = [Word::int(11), sym_w.as_raw_word(), sid];
    // SAFETY: Valid `ctx_ptr` and live words.
    let closed =
        unsafe { call_store_op(ctx_ptr, p0, p1, p2, close_args.as_ptr(), close_args.len()) };
    assert_eq!(closed.as_int(), Some(0));

    ctx.heap.release(rec_w)?;
    ctx.heap.release(name_w)?;
    ctx.heap.release(key_w)?;
    ctx.heap.release(path_w)?;
    ctx.heap.release(schema_w)?;
    ctx.heap.release(payload_b)?;
    ctx.heap.release(sym_w)?;
    assert_eq!(ctx.heap.live_objects(), 0);
    Ok(())
}
