//! Per-execution persistent transactional store handle table owned explicitly by
//! [`crate::RtContext`] (zero hidden global state, safe non-panicking `Drop`
//! unwinding active transactions via Step-2 `onAbort(rollback)`) (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

#[cfg(test)]
mod cov_tests;
mod parse;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};

use crate::iter_drop::ResourceFinalizerRegistry;
use crate::persist_store::{
    PersistConfig, PersistStore, PersistTxn, RecoveryMode, StoreOpenCapError,
};
use crate::port_cap::{PortCaps, pre_canonicalize_grants};

pub use self::parse::{
    StoreSymTable, ZST1_MAGIC, parse_migration_plan_spec, parse_versioned_schema_spec,
};
use self::parse::{map_persist_err, record_to_store_row, store_row_to_record};

/// Numeric opcode dispatched through `PrimOp::StoreOp` and `zed_rt_persist_store_op`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum PersistOpCode {
    /// Open memory or file persistent store: `(schema_spec, path) -> store_id | #atom`.
    Open = 1,
    /// Begin linear transaction: `(store_id) -> txn_token | #atom`.
    Begin = 2,
    /// Stage row put: `(txn_token, key, row_record) -> txn_token | #atom`.
    Put = 3,
    /// Stage row delete: `(txn_token, key) -> txn_token | #atom`.
    Delete = 4,
    /// Read from transaction MVCC snapshot: `(txn_token, key) -> row_record | #notFound`.
    TxnGet = 5,
    /// Atomically commit transaction to WAL: `(txn_token) -> new_gen | #collision | #ioError`.
    Commit = 6,
    /// Explicitly roll back transaction: `(txn_token) -> #ok | #invalid`.
    Rollback = 7,
    /// Read latest committed row from store: `(store_id, key) -> row_record | #notFound`.
    Get = 8,
    /// Compact live rows to BLAKE3-checksummed snapshot: `(store_id) -> page_count | #atom`.
    Checkpoint = 9,
    /// Transactionally migrate schema: `(store_id, v2_schema, plan) -> migrated_rows | #atom`.
    Migrate = 10,
    /// Close store cleanly (requires 0 open txns): `(store_id) -> live_rows | #atom`.
    Close = 11,
}

impl PersistOpCode {
    /// Decodes a raw `u8` opcode into [`PersistOpCode`].
    #[must_use]
    pub const fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            1 => Some(Self::Open),
            2 => Some(Self::Begin),
            3 => Some(Self::Put),
            4 => Some(Self::Delete),
            5 => Some(Self::TxnGet),
            6 => Some(Self::Commit),
            7 => Some(Self::Rollback),
            8 => Some(Self::Get),
            9 => Some(Self::Checkpoint),
            10 => Some(Self::Migrate),
            11 => Some(Self::Close),
            _ => None,
        }
    }
}

/// Canonical status/error atom kinds returned by [`PersistStoreRegistry::execute`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StoreAtomKind {
    /// `#ok`
    Ok,
    /// `#notFound`
    NotFound,
    /// `#collision`
    Collision,
    /// `#ioError`
    IoError,
    /// `#permissionDenied`
    PermissionDenied,
    /// `#contractMismatch`
    ContractMismatch,
    /// `#invalid`
    Invalid,
    /// `#none` (SQL `NULL`)
    NoneAtom,
}

/// Neutral runtime value exchanged across `zed-rt::abi_persist_store` and
/// `zed-driver`'s `zed-kernel` evaluator hook for guaranteed 4-way parity.
#[derive(Clone, Debug, PartialEq)]
pub enum RtStoreVal {
    /// Signed 64-bit integer (counts, generations, opaque handle tokens).
    Int(i64),
    /// UTF-8 string.
    Str(String),
    /// Boolean scalar.
    Bool(bool),
    /// Canonicalized `f64` scalar.
    F64(f64),
    /// Raw byte buffer.
    Bytes(Vec<u8>),
    /// Status or failure atom.
    Atom(StoreAtomKind),
    /// Structural record `(sym_id, value)` sorted by `sym_id`.
    Record(Vec<(u32, RtStoreVal)>),
}

struct ManagedStore {
    store: PersistStore,
    registry: ResourceFinalizerRegistry<PersistStore>,
    txns: Vec<Option<PersistTxn>>,
}

impl Drop for PersistStoreRegistry {
    fn drop(&mut self) {
        for mut entry in self.stores.drain(..).flatten() {
            let _ = entry.registry.release_all(&mut entry.store);
        }
    }
}

/// Explicit per-execution persistent store registry owned by [`crate::RtContext`]
/// or one `zed-kernel` evaluation session (zero global state).
#[derive(Default)]
pub struct PersistStoreRegistry {
    stores: Vec<Option<ManagedStore>>,
    pinned_write_grants: Option<(BTreeSet<String>, Vec<PathBuf>)>,
}

impl std::fmt::Debug for PersistStoreRegistry {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let open = self.stores.iter().filter(|s| s.is_some()).count();
        f.debug_struct("PersistStoreRegistry")
            .field("open_stores", &open)
            .finish()
    }
}

impl PersistStoreRegistry {
    /// Creates an empty store registry.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            stores: Vec::new(),
            pinned_write_grants: None,
        }
    }

    /// Executes one persistent store operation against this registry without a
    /// [`PortCaps`] sandbox restriction (for host-internal callers).
    pub fn execute(
        &mut self,
        op: PersistOpCode,
        syms: &StoreSymTable,
        args: &[RtStoreVal],
    ) -> RtStoreVal {
        self.execute_inner(op, syms, args, None)
    }

    /// Executes one persistent store operation while enforcing [`PortCaps`]
    /// write-grant confinement (`None` denies all file-backed store opens).
    pub fn execute_with_caps(
        &mut self,
        op: PersistOpCode,
        syms: &StoreSymTable,
        args: &[RtStoreVal],
        caps: Option<&PortCaps>,
    ) -> RtStoreVal {
        self.execute_inner(op, syms, args, Some(caps))
    }

    fn execute_inner(
        &mut self,
        op: PersistOpCode,
        syms: &StoreSymTable,
        args: &[RtStoreVal],
        enforced_caps: Option<Option<&PortCaps>>,
    ) -> RtStoreVal {
        match op {
            PersistOpCode::Open => self.op_open(args, enforced_caps),
            PersistOpCode::Begin => self.op_begin(args),
            PersistOpCode::Put => self.op_put(syms, args),
            PersistOpCode::Delete => self.op_delete(args),
            PersistOpCode::TxnGet => self.op_txn_get(syms, args),
            PersistOpCode::Commit => self.op_commit(args),
            PersistOpCode::Rollback => self.op_rollback(args),
            PersistOpCode::Get => self.op_get(syms, args),
            PersistOpCode::Checkpoint => self.op_checkpoint(args),
            PersistOpCode::Migrate => self.op_migrate(args),
            PersistOpCode::Close => self.op_close(args),
        }
    }

    fn op_open(
        &mut self,
        args: &[RtStoreVal],
        enforced_caps: Option<Option<&PortCaps>>,
    ) -> RtStoreVal {
        let [RtStoreVal::Str(schema_spec), RtStoreVal::Str(path)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let schema = match parse_versioned_schema_spec(schema_spec) {
            Ok(s) => s,
            Err(e) => return map_persist_err(&e),
        };
        let store = if path.is_empty() || path == ":memory:" {
            match PersistStore::open_memory(schema, PersistConfig::default()) {
                Ok(s) => s,
                Err(e) => return map_persist_err(&e),
            }
        } else {
            let (raw_dir, cfg) = match path.strip_prefix("recover:") {
                Some(dir_str) => (
                    dir_str,
                    PersistConfig {
                        recovery_mode: RecoveryMode::TruncateTornTail,
                        ..PersistConfig::default()
                    },
                ),
                None => (path.as_str(), PersistConfig::default()),
            };
            match enforced_caps {
                Some(None) => return RtStoreVal::Atom(StoreAtomKind::PermissionDenied),
                Some(Some(caps)) => match self.open_sandboxed(raw_dir, caps, schema, cfg) {
                    Ok(s) => s,
                    Err(StoreOpenCapError::PermissionDenied) => {
                        return RtStoreVal::Atom(StoreAtomKind::PermissionDenied);
                    }
                    Err(StoreOpenCapError::Persist(e)) => return map_persist_err(&e),
                },
                None => match PersistStore::open_file(Path::new(raw_dir), schema, cfg) {
                    Ok(s) => s,
                    Err(e) => return map_persist_err(&e),
                },
            }
        };
        let slot = self.alloc_store(ManagedStore {
            store,
            registry: ResourceFinalizerRegistry::new(),
            txns: Vec::new(),
        });
        RtStoreVal::Int(slot as i64)
    }

    fn open_sandboxed(
        &mut self,
        raw_dir: &str,
        caps: &PortCaps,
        schema: crate::persist_store::VersionedSchema,
        cfg: PersistConfig,
    ) -> Result<PersistStore, StoreOpenCapError> {
        if self
            .pinned_write_grants
            .as_ref()
            .is_none_or(|(set, _)| set != &caps.write_paths)
        {
            let roots = pre_canonicalize_grants(&caps.write_paths);
            self.pinned_write_grants = Some((caps.write_paths.clone(), roots));
        }
        let roots = self
            .pinned_write_grants
            .as_ref()
            .map_or(&[][..], |(_, r)| r.as_slice());
        PersistStore::open_file_sandboxed(raw_dir, caps, roots, schema, cfg)
    }

    fn op_begin(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let Some(store_idx) = as_slot_idx(args.first()) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let txn = match PersistTxn::begin(&mut entry.store, &mut entry.registry) {
            Ok(t) => t,
            Err(e) => return map_persist_err(&e),
        };
        let txn_idx = alloc_txn_slot(&mut entry.txns, txn);
        RtStoreVal::Int(pack_txn_token(store_idx, txn_idx))
    }

    fn op_put(&mut self, syms: &StoreSymTable, args: &[RtStoreVal]) -> RtStoreVal {
        let [
            RtStoreVal::Int(tok),
            RtStoreVal::Str(key),
            RtStoreVal::Record(fields),
        ] = args
        else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let (store_idx, txn_idx) = unpack_txn_token(*tok);
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(txn)) = entry.txns.get_mut(txn_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(row) = record_to_store_row(syms, fields) else {
            return RtStoreVal::Atom(StoreAtomKind::ContractMismatch);
        };
        txn.put(key.clone(), row);
        RtStoreVal::Int(*tok)
    }

    fn op_delete(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let [RtStoreVal::Int(tok), RtStoreVal::Str(key)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let (store_idx, txn_idx) = unpack_txn_token(*tok);
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(txn)) = entry.txns.get_mut(txn_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        txn.delete(key.clone());
        RtStoreVal::Int(*tok)
    }

    fn op_txn_get(&mut self, syms: &StoreSymTable, args: &[RtStoreVal]) -> RtStoreVal {
        let [RtStoreVal::Int(tok), RtStoreVal::Str(key)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let (store_idx, txn_idx) = unpack_txn_token(*tok);
        let Some(Some(entry)) = self.stores.get(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(txn)) = entry.txns.get(txn_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        match txn.get(&entry.store, key) {
            Ok(row) => store_row_to_record(syms, row),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_commit(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let [RtStoreVal::Int(tok)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let (store_idx, txn_idx) = unpack_txn_token(*tok);
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(txn) = entry.txns.get_mut(txn_idx).and_then(Option::take) else {
            return RtStoreVal::Atom(StoreAtomKind::ContractMismatch);
        };
        match txn.commit(&mut entry.store, &mut entry.registry) {
            Ok(new_gen) => RtStoreVal::Int(i64::try_from(new_gen).unwrap_or(i64::MAX)),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_rollback(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let [RtStoreVal::Int(tok)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let (store_idx, txn_idx) = unpack_txn_token(*tok);
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(txn) = entry.txns.get_mut(txn_idx).and_then(Option::take) else {
            return RtStoreVal::Atom(StoreAtomKind::ContractMismatch);
        };
        match txn.rollback(&mut entry.store, &mut entry.registry) {
            Ok(()) => RtStoreVal::Atom(StoreAtomKind::Ok),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_get(&self, syms: &StoreSymTable, args: &[RtStoreVal]) -> RtStoreVal {
        let [store_arg, RtStoreVal::Str(key)] = args else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(store_idx) = as_slot_idx(Some(store_arg)) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(entry)) = self.stores.get(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        match entry.store.get(key) {
            Ok(row) => store_row_to_record(syms, row),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_checkpoint(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let Some(store_idx) = as_slot_idx(args.first()) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        match entry.store.checkpoint() {
            Ok(pages) => RtStoreVal::Int(i64::from(pages)),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_migrate(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let [
            store_arg,
            RtStoreVal::Str(v2_spec),
            RtStoreVal::Str(plan_spec),
        ] = args
        else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(store_idx) = as_slot_idx(Some(store_arg)) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(Some(entry)) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let target = match parse_versioned_schema_spec(v2_spec) {
            Ok(s) => s,
            Err(e) => return map_persist_err(&e),
        };
        let plan = match parse_migration_plan_spec(plan_spec) {
            Ok(p) => p,
            Err(e) => return map_persist_err(&e),
        };
        match entry.store.apply_migration(target, &plan) {
            Ok(rep) => RtStoreVal::Int(i64::try_from(rep.migrated_rows).unwrap_or(i64::MAX)),
            Err(e) => map_persist_err(&e),
        }
    }

    fn op_close(&mut self, args: &[RtStoreVal]) -> RtStoreVal {
        let Some(store_idx) = as_slot_idx(args.first()) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(slot) = self.stores.get_mut(store_idx) else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        let Some(entry) = slot.as_ref() else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        if entry.store.active_txn_count() != 0 {
            return RtStoreVal::Atom(StoreAtomKind::ContractMismatch);
        }
        let Some(owned_entry) = slot.take() else {
            return RtStoreVal::Atom(StoreAtomKind::Invalid);
        };
        match owned_entry.store.close() {
            Ok(stats) => RtStoreVal::Int(i64::try_from(stats.live_rows).unwrap_or(i64::MAX)),
            Err(e) => map_persist_err(&e),
        }
    }

    fn alloc_store(&mut self, entry: ManagedStore) -> usize {
        if let Some((idx, slot)) = self
            .stores
            .iter_mut()
            .enumerate()
            .find(|(_, s)| s.is_none())
        {
            *slot = Some(entry);
            idx
        } else {
            let idx = self.stores.len();
            self.stores.push(Some(entry));
            idx
        }
    }
}

fn alloc_txn_slot(txns: &mut Vec<Option<PersistTxn>>, txn: PersistTxn) -> usize {
    if let Some((idx, slot)) = txns.iter_mut().enumerate().find(|(_, s)| s.is_none()) {
        *slot = Some(txn);
        idx
    } else {
        let idx = txns.len();
        txns.push(Some(txn));
        idx
    }
}

fn as_slot_idx(val: Option<&RtStoreVal>) -> Option<usize> {
    match val {
        Some(RtStoreVal::Int(n)) => usize::try_from(*n).ok(),
        _ => None,
    }
}

fn pack_txn_token(store_idx: usize, txn_idx: usize) -> i64 {
    (((store_idx as u64) << 32) | (txn_idx as u64 & 0xFFFF_FFFF)).cast_signed()
}

fn unpack_txn_token(tok: i64) -> (usize, usize) {
    let raw = tok.cast_unsigned();
    ((raw >> 32) as usize, (raw & 0xFFFF_FFFF) as usize)
}
