//! `ZST1` symbol table decoder and typed schema / migration plan parsers for
//! [`crate::persist_store_host`] (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use super::{RtStoreVal, StoreAtomKind};
use crate::persist_store::{
    PersistError, RuntimeMigrationPlan, RuntimeMigrationStep, UniqueIndexDef, ValueTransform,
    VersionedSchema,
};
use crate::port_types::CommitStrength;
use crate::store_schema::{
    StoreColType, StoreColumn, StoreKind, StoreRow, StoreSchema, StoreValue,
};
use crate::word::builtin_atom;

/// Four-byte magic prefix for compiled `ZST1` record-column symbol maps.
pub const ZST1_MAGIC: &[u8; 4] = b"ZST1";

/// Decoded bidirectional symbol map (`sym_id: u32 <-> col_name: &str`) plus
/// unit-interned `#ok` and `#contractMismatch` atom IDs for zero-compiler-dependency
/// conversion between Zed `Record`s and [`crate::StoreRow`]s.
#[derive(Clone, Debug)]
pub struct StoreSymTable {
    /// Interned `#ok` atom ID (`SymId.0`).
    pub ok_sym: u32,
    /// Interned `#contractMismatch` atom ID (`SymId.0`).
    pub contract_mismatch_sym: u32,
    entries: Vec<(u32, String)>,
}

impl Default for StoreSymTable {
    fn default() -> Self {
        Self {
            ok_sym: crate::word::builtin_atom::OK,
            contract_mismatch_sym: crate::word::builtin_atom::CONTRACT_MISMATCH,
            entries: Vec::new(),
        }
    }
}

impl StoreSymTable {
    /// Decodes a `ZST1` symbol map blob (header: `ZST1`, `ok_sym`, `contract_mismatch_sym`, `count`).
    #[must_use]
    pub fn decode(blob: &[u8]) -> Option<Self> {
        if blob.is_empty() {
            return Some(Self::default());
        }
        if blob.len() < 16 || &blob[0..4] != ZST1_MAGIC {
            return None;
        }
        let ok_sym = u32::from_le_bytes([blob[4], blob[5], blob[6], blob[7]]);
        let contract_mismatch_sym = u32::from_le_bytes([blob[8], blob[9], blob[10], blob[11]]);
        let count =
            usize::try_from(u32::from_le_bytes([blob[12], blob[13], blob[14], blob[15]])).ok()?;
        let mut pos = 16usize;
        let mut entries = Vec::with_capacity(count.min(4096));
        for _ in 0..count {
            let hdr = blob.get(pos..pos.checked_add(6)?)?;
            let sym_id = u32::from_le_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]);
            let len = usize::from(u16::from_le_bytes([hdr[4], hdr[5]]));
            pos += 6;
            let raw = blob.get(pos..pos.checked_add(len)?)?;
            pos += len;
            let name = std::str::from_utf8(raw).ok()?.to_owned();
            entries.push((sym_id, name));
        }
        if pos != blob.len() {
            return None;
        }
        entries.sort_by_key(|(id, _)| *id);
        Some(Self {
            ok_sym,
            contract_mismatch_sym,
            entries,
        })
    }

    /// Resolves `sym_id` to its column name in `O(log C)` via binary search.
    #[must_use]
    pub fn name_of(&self, sym_id: u32) -> Option<&str> {
        self.entries
            .binary_search_by_key(&sym_id, |(id, _)| *id)
            .ok()
            .map(|i| self.entries[i].1.as_str())
    }

    /// Resolves column `name` to its interned `sym_id` (`u32`).
    #[must_use]
    pub fn sym_of(&self, name: &str) -> Option<u32> {
        self.entries
            .iter()
            .find_map(|(id, n)| (n == name).then_some(*id))
    }
}

/// Parses a compact typed versioned store schema specification string:
/// `"v<ver>:<name>:<kind>:<strength>:<col_spec,...>[|uniq:<idx>=<c1>+<c2>;...]"`, where
/// `<kind>` is `file|kv|postgres` and `<strength>` is `transactional|idempotent|raw`.
///
/// Each `<col_spec>` is `<col_name>=<type>[!pk][!uniq][!null][!default]` where
/// `<type>` is `bool`, `int`, `i32`, `i64`, `f64`, `str`, `str(N)`, `bytes`, `bytes(N)`, `ts`.
pub fn parse_versioned_schema_spec(spec: &str) -> Result<VersionedSchema, PersistError> {
    let (main_part, uniq_part) = match spec.split_once('|') {
        Some((m, u)) => (m, Some(u)),
        None => (spec, None),
    };
    let mut parts = main_part.splitn(5, ':');
    let ver_raw = parts.next().ok_or_else(|| bad_schema("missing version"))?;
    let version = ver_raw
        .strip_prefix('v')
        .unwrap_or(ver_raw)
        .parse::<u64>()
        .map_err(|_| bad_schema("invalid schema version"))?;
    let name = parts
        .next()
        .ok_or_else(|| bad_schema("missing store name"))?;
    let kind = match parts.next().ok_or_else(|| bad_schema("missing kind"))? {
        "file" => StoreKind::File,
        "kv" => StoreKind::Kv,
        "postgres" => StoreKind::Postgres,
        other => return Err(bad_schema(&format!("unknown store kind `{other}`"))),
    };
    let strength = match parts
        .next()
        .ok_or_else(|| bad_schema("missing commit strength"))?
    {
        "transactional" => CommitStrength::Transactional,
        "idempotent" => CommitStrength::Idempotent,
        "raw" => CommitStrength::Raw,
        other => return Err(bad_schema(&format!("unknown commit strength `{other}`"))),
    };
    let cols_raw = parts.next().ok_or_else(|| bad_schema("missing columns"))?;
    let columns = parse_columns(cols_raw)?;
    let unique_indexes = uniq_part
        .map(parse_unique_indexes)
        .transpose()?
        .unwrap_or_default();
    let base = StoreSchema::new(name, kind, strength, columns)?;
    VersionedSchema::new(version, base, unique_indexes)
}

fn parse_columns(raw: &str) -> Result<Vec<StoreColumn>, PersistError> {
    let mut out = Vec::new();
    for item in raw.split(',') {
        let trimmed = item.trim();
        if trimmed.is_empty() {
            continue;
        }
        let (col_name, rest) = trimmed
            .split_once('=')
            .ok_or_else(|| bad_schema("column spec requires `name=type`"))?;
        let mut flags = rest.split('!');
        let ty_str = flags
            .next()
            .ok_or_else(|| bad_schema("missing column type"))?
            .trim();
        let col_ty = parse_col_type(ty_str)?;
        let mut col = StoreColumn::new(col_name.trim(), col_ty);
        for flag in flags {
            match flag.trim() {
                "pk" => col = col.primary_key(),
                "uniq" | "unique" => col = col.unique(),
                "null" | "nullable" => col = col.nullable(),
                "default" => col = col.with_default(),
                other => return Err(bad_schema(&format!("unknown column flag `{other}`"))),
            }
        }
        out.push(col);
    }
    Ok(out)
}

fn parse_col_type(s: &str) -> Result<StoreColType, PersistError> {
    match s {
        "bool" => Ok(StoreColType::Bool),
        "int" => Ok(StoreColType::Int),
        "i32" | "int32" => Ok(StoreColType::Int32),
        "i64" | "int64" => Ok(StoreColType::Int64),
        "f64" => Ok(StoreColType::F64),
        "str" | "utf8" => Ok(StoreColType::Utf8String { max_len: None }),
        "bytes" => Ok(StoreColType::Bytes { max_len: None }),
        "ts" | "timestamp" => Ok(StoreColType::Timestamp),
        _ => {
            if let Some(inner) = s.strip_prefix("str(").and_then(|r| r.strip_suffix(')')) {
                let n = inner
                    .parse::<u32>()
                    .map_err(|_| bad_schema("invalid str(N) length"))?;
                Ok(StoreColType::Utf8String { max_len: Some(n) })
            } else if let Some(inner) = s.strip_prefix("bytes(").and_then(|r| r.strip_suffix(')')) {
                let n = inner
                    .parse::<u32>()
                    .map_err(|_| bad_schema("invalid bytes(N) length"))?;
                Ok(StoreColType::Bytes { max_len: Some(n) })
            } else {
                Err(bad_schema(&format!("unknown column type `{s}`")))
            }
        }
    }
}

fn parse_unique_indexes(raw: &str) -> Result<Vec<UniqueIndexDef>, PersistError> {
    let mut out = Vec::new();
    for entry in raw.split(';') {
        let trimmed = entry.trim();
        if trimmed.is_empty() {
            continue;
        }
        let body = trimmed
            .strip_prefix("uniq:")
            .ok_or_else(|| bad_schema("expected `uniq:name=c1+c2`"))?;
        let (idx_name, cols_str) = body
            .split_once('=')
            .ok_or_else(|| bad_schema("unique index requires `name=c1+c2`"))?;
        let cols: Vec<String> = cols_str
            .split('+')
            .map(|c| c.trim().to_owned())
            .filter(|c| !c.is_empty())
            .collect();
        out.push(UniqueIndexDef::new(idx_name.trim(), cols));
    }
    Ok(out)
}

/// Parses a semicolon-separated runtime migration plan string:
/// - `"convert:<from>-><to>:<identity|int_to_utf8|bool_to_int|clamp_i32|truncate(N)|coalesce(V)>"`
/// - `"backfill:<col>=<val>"`
/// - `"rename:<from>-><to>"`
/// - `"drop:<col>[->archive]"`
/// - `"unique:<name>"`
pub fn parse_migration_plan_spec(spec: &str) -> Result<RuntimeMigrationPlan, PersistError> {
    let mut plan = RuntimeMigrationPlan::empty();
    for part in spec.split(';') {
        let trimmed = part.trim();
        if trimmed.is_empty() {
            continue;
        }
        let step = if let Some(rest) = trimmed.strip_prefix("convert:") {
            let (cols, tf_str) = rest
                .split_once(':')
                .ok_or_else(|| bad_mig("convert step requires `from->to:transform`"))?;
            let (from, to) = cols
                .split_once("->")
                .ok_or_else(|| bad_mig("convert step requires `from->to`"))?;
            RuntimeMigrationStep::ConvertColumn {
                from: from.trim().to_owned(),
                to: to.trim().to_owned(),
                transform: parse_transform(tf_str.trim())?,
            }
        } else if let Some(rest) = trimmed.strip_prefix("backfill:") {
            let (to, val_str) = rest
                .split_once('=')
                .ok_or_else(|| bad_mig("backfill step requires `col=value`"))?;
            RuntimeMigrationStep::BackfillColumn {
                to: to.trim().to_owned(),
                default_value: parse_store_literal(val_str.trim()),
            }
        } else if let Some(rest) = trimmed.strip_prefix("rename:") {
            let (from, to) = rest
                .split_once("->")
                .ok_or_else(|| bad_mig("rename step requires `from->to`"))?;
            RuntimeMigrationStep::RenameColumn {
                from: from.trim().to_owned(),
                to: to.trim().to_owned(),
            }
        } else if let Some(rest) = trimmed.strip_prefix("drop:") {
            let (col, archive) = match rest.split_once("->") {
                Some((c, a)) => (c.trim(), Some(a.trim().to_owned())),
                None => (rest.trim(), None),
            };
            RuntimeMigrationStep::DropColumn {
                column: col.to_owned(),
                archive_into: archive,
            }
        } else if let Some(rest) = trimmed.strip_prefix("unique:") {
            RuntimeMigrationStep::AuthorizeUniqueIndex {
                name: rest.trim().to_owned(),
            }
        } else {
            return Err(bad_mig(&format!("unknown migration step `{trimmed}`")));
        };
        plan = plan.with_step(step);
    }
    Ok(plan)
}

fn parse_transform(s: &str) -> Result<ValueTransform, PersistError> {
    match s {
        "identity" => Ok(ValueTransform::Identity),
        "int_to_utf8" => Ok(ValueTransform::IntToUtf8),
        "bool_to_int" => Ok(ValueTransform::BoolToInt),
        "clamp_i32" => Ok(ValueTransform::ClampInt32),
        _ => {
            if let Some(inner) = s
                .strip_prefix("truncate(")
                .and_then(|r| r.strip_suffix(')'))
            {
                let n = inner
                    .parse::<u32>()
                    .map_err(|_| bad_mig("invalid truncate(N) width"))?;
                Ok(ValueTransform::TruncateUtf8 { max_chars: n })
            } else if let Some(inner) = s
                .strip_prefix("coalesce(")
                .and_then(|r| r.strip_suffix(')'))
            {
                Ok(ValueTransform::CoalesceNull {
                    fallback: parse_store_literal(inner.trim()),
                })
            } else {
                Err(bad_mig(&format!("unknown value transform `{s}`")))
            }
        }
    }
}

fn parse_store_literal(s: &str) -> StoreValue {
    if s == "null" || s == "#none" {
        return StoreValue::Null;
    }
    if s == "true" {
        return StoreValue::Bool(true);
    }
    if s == "false" {
        return StoreValue::Bool(false);
    }
    if let Some(unq) = s.strip_prefix('"').and_then(|r| r.strip_suffix('"')) {
        return StoreValue::Utf8(unq.to_owned());
    }
    if let Ok(n) = s.parse::<i64>() {
        return StoreValue::Int(n);
    }
    StoreValue::Utf8(s.to_owned())
}

fn bad_schema(detail: &str) -> PersistError {
    PersistError::InvalidSchema {
        detail: detail.to_owned(),
    }
}

fn bad_mig(detail: &str) -> PersistError {
    PersistError::MigrationRejected {
        detail: detail.to_owned(),
    }
}

pub(super) fn map_persist_err(err: &PersistError) -> RtStoreVal {
    let atom = err
        .to_atom_word()
        .as_atom()
        .unwrap_or(builtin_atom::IO_ERROR);
    let kind = match atom {
        builtin_atom::NOT_FOUND => StoreAtomKind::NotFound,
        builtin_atom::COLLISION => StoreAtomKind::Collision,
        builtin_atom::CONTRACT_MISMATCH => StoreAtomKind::ContractMismatch,
        _ => StoreAtomKind::IoError,
    };
    RtStoreVal::Atom(kind)
}

pub(super) fn record_to_store_row(
    syms: &StoreSymTable,
    fields: &[(u32, RtStoreVal)],
) -> Option<StoreRow> {
    let mut row = StoreRow::new();
    for (sym, val) in fields {
        let col_name = syms.name_of(*sym)?;
        let sv = match val {
            RtStoreVal::Int(n) => StoreValue::Int(*n),
            RtStoreVal::Str(s) => StoreValue::Utf8(s.clone()),
            RtStoreVal::Bool(b) => StoreValue::Bool(*b),
            RtStoreVal::F64(f) => StoreValue::f64(*f),
            RtStoreVal::Bytes(b) => StoreValue::Bytes(b.clone()),
            RtStoreVal::Atom(StoreAtomKind::NoneAtom) => StoreValue::Null,
            _ => return None,
        };
        row.set(col_name, sv);
    }
    Some(row)
}

pub(super) fn store_row_to_record(syms: &StoreSymTable, row: &StoreRow) -> RtStoreVal {
    let mut fields = Vec::with_capacity(row.columns().len());
    for (col_name, sv) in row.columns() {
        let Some(sym) = syms.sym_of(col_name) else {
            continue;
        };
        let rv = match sv {
            StoreValue::Null => RtStoreVal::Atom(StoreAtomKind::NoneAtom),
            StoreValue::Bool(b) => RtStoreVal::Bool(*b),
            StoreValue::Int(n) | StoreValue::Timestamp(n) => RtStoreVal::Int(*n),
            StoreValue::F64(bits) => RtStoreVal::F64(f64::from_bits(*bits)),
            StoreValue::Utf8(s) => RtStoreVal::Str(s.clone()),
            StoreValue::Bytes(b) => RtStoreVal::Bytes(b.clone()),
        };
        fields.push((sym, rv));
    }
    fields.sort_by_key(|(k, _)| *k);
    RtStoreVal::Record(fields)
}
