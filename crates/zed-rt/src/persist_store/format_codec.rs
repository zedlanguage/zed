//! Bounds-checked binary encoders/decoders for [`VersionedSchema`], [`StoreRow`],
//! [`StoreValue`], and [`StoreColType`] (`R7-03b/persist-store`).

#![forbid(unsafe_code)]

use crate::port_types::CommitStrength;
use crate::store_schema::{
    StoreColType, StoreColumn, StoreKind, StoreRow, StoreSchema, StoreValue,
};
use crate::word::CANON_NAN_BITS;

use super::error::PersistError;
use super::schema::{UniqueIndexDef, VersionedSchema};

pub(crate) fn encode_versioned_schema(v: &VersionedSchema, out: &mut Vec<u8>) {
    let s = v.schema();
    out.extend_from_slice(&v.version().to_le_bytes());
    encode_str(s.name(), out);
    out.push(match s.kind() {
        StoreKind::Postgres => 1,
        StoreKind::File => 2,
        StoreKind::Kv => 3,
    });
    out.push(match s.commit_strength() {
        CommitStrength::Raw => 0,
        CommitStrength::Idempotent => 1,
        CommitStrength::Transactional => 2,
    });
    out.extend_from_slice(&(s.columns().len() as u32).to_le_bytes());
    for col in s.columns().values() {
        encode_str(&col.name, out);
        encode_col_type(col.col_type, out);
        let flags = u8::from(col.nullable)
            | (u8::from(col.has_default) << 1)
            | (u8::from(col.primary_key) << 2)
            | (u8::from(col.unique) << 3);
        out.push(flags);
    }
    out.extend_from_slice(&(v.composite_unique_indexes().len() as u32).to_le_bytes());
    for idx in v.composite_unique_indexes() {
        encode_str(&idx.name, out);
        out.extend_from_slice(&(idx.columns.len() as u32).to_le_bytes());
        for col in &idx.columns {
            encode_str(col, out);
        }
    }
}

pub(crate) fn decode_versioned_schema(bytes: &[u8]) -> Result<VersionedSchema, PersistError> {
    let mut cur = Cursor::new(bytes);
    let version = cur.read_u64("schema version")?;
    let name = cur.read_string("schema name")?;
    let kind = match cur.read_u8("store kind")? {
        1 => StoreKind::Postgres,
        2 => StoreKind::File,
        3 => StoreKind::Kv,
        other => {
            return Err(PersistError::CorruptHeader {
                detail: format!("unknown store kind tag {other}"),
            });
        }
    };
    let commit = match cur.read_u8("commit strength")? {
        0 => CommitStrength::Raw,
        1 => CommitStrength::Idempotent,
        2 => CommitStrength::Transactional,
        other => {
            return Err(PersistError::CorruptHeader {
                detail: format!("unknown commit strength tag {other}"),
            });
        }
    };
    let cols = decode_schema_columns(&mut cur)?;
    let composites = decode_composite_indexes(&mut cur)?;
    if cur.remaining() != 0 {
        return Err(PersistError::CorruptHeader {
            detail: "trailing bytes in schema blob".to_owned(),
        });
    }
    let base = StoreSchema::new(name, kind, commit, cols)?;
    VersionedSchema::new(version, base, composites)
}

fn decode_schema_columns(cur: &mut Cursor<'_>) -> Result<Vec<StoreColumn>, PersistError> {
    let col_count = cur.read_u32("column count")? as usize;
    if col_count > cur.remaining() {
        return Err(PersistError::CorruptHeader {
            detail: "impossible schema column count".to_owned(),
        });
    }
    let mut cols = Vec::with_capacity(col_count);
    for _ in 0..col_count {
        let col_name = cur.read_string("column name")?;
        let col_type = decode_col_type(cur)?;
        let flags = cur.read_u8("column flags")?;
        let mut col = StoreColumn::new(col_name, col_type);
        if (flags & 1) != 0 {
            col = col.nullable();
        }
        if (flags & 2) != 0 {
            col = col.with_default();
        }
        if (flags & 4) != 0 {
            col = col.primary_key();
        }
        if (flags & 8) != 0 {
            col = col.unique();
        }
        cols.push(col);
    }
    Ok(cols)
}

fn decode_composite_indexes(cur: &mut Cursor<'_>) -> Result<Vec<UniqueIndexDef>, PersistError> {
    let idx_count = cur.read_u32("unique index count")? as usize;
    if idx_count > cur.remaining() {
        return Err(PersistError::CorruptHeader {
            detail: "impossible schema unique index count".to_owned(),
        });
    }
    let mut composites = Vec::with_capacity(idx_count);
    for _ in 0..idx_count {
        let idx_name = cur.read_string("index name")?;
        let ccount = cur.read_u32("index col count")? as usize;
        if ccount > cur.remaining() {
            return Err(PersistError::CorruptHeader {
                detail: "impossible unique index column count".to_owned(),
            });
        }
        let mut icols = Vec::with_capacity(ccount);
        for _ in 0..ccount {
            icols.push(cur.read_string("index col")?);
        }
        composites.push(UniqueIndexDef::new(idx_name, icols));
    }
    Ok(composites)
}

fn encode_col_type(ty: StoreColType, out: &mut Vec<u8>) {
    match ty {
        StoreColType::Bool => out.push(1),
        StoreColType::Int => out.push(2),
        StoreColType::Int32 => out.push(3),
        StoreColType::Int64 => out.push(4),
        StoreColType::F64 => out.push(5),
        StoreColType::Utf8String { max_len: None } => out.push(6),
        StoreColType::Utf8String { max_len: Some(n) } => {
            out.push(7);
            out.extend_from_slice(&n.to_le_bytes());
        }
        StoreColType::Bytes { max_len: None } => out.push(8),
        StoreColType::Bytes { max_len: Some(n) } => {
            out.push(9);
            out.extend_from_slice(&n.to_le_bytes());
        }
        StoreColType::Timestamp => out.push(10),
    }
}

fn decode_col_type(cur: &mut Cursor<'_>) -> Result<StoreColType, PersistError> {
    match cur.read_u8("col_type")? {
        1 => Ok(StoreColType::Bool),
        2 => Ok(StoreColType::Int),
        3 => Ok(StoreColType::Int32),
        4 => Ok(StoreColType::Int64),
        5 => Ok(StoreColType::F64),
        6 => Ok(StoreColType::Utf8String { max_len: None }),
        7 => Ok(StoreColType::Utf8String {
            max_len: Some(cur.read_u32("utf8 max_len")?),
        }),
        8 => Ok(StoreColType::Bytes { max_len: None }),
        9 => Ok(StoreColType::Bytes {
            max_len: Some(cur.read_u32("bytes max_len")?),
        }),
        10 => Ok(StoreColType::Timestamp),
        other => Err(PersistError::CorruptHeader {
            detail: format!("unknown column type tag {other}"),
        }),
    }
}

pub(crate) fn encoded_row_len(row: &StoreRow) -> usize {
    let mut len = 4usize;
    for (col, val) in row.columns() {
        len += 4 + col.len() + encoded_value_len(val);
    }
    len
}

fn encoded_value_len(val: &StoreValue) -> usize {
    match val {
        StoreValue::Null => 1,
        StoreValue::Bool(_) => 2,
        StoreValue::Int(_) | StoreValue::F64(_) | StoreValue::Timestamp(_) => 9,
        StoreValue::Utf8(s) => 5 + s.len(),
        StoreValue::Bytes(b) => 5 + b.len(),
    }
}

pub(crate) fn encode_row(row: &StoreRow, out: &mut Vec<u8>) {
    out.extend_from_slice(&(row.columns().len() as u32).to_le_bytes());
    for (col, val) in row.columns() {
        encode_str(col, out);
        encode_value(val, out);
    }
}

pub(crate) fn decode_row(cur: &mut Cursor<'_>) -> Result<StoreRow, PersistError> {
    let count = cur.read_u32("row col count")? as usize;
    if count > cur.remaining() {
        return Err(PersistError::CorruptHeader {
            detail: "impossible row column count".to_owned(),
        });
    }
    let mut row = StoreRow::new();
    for _ in 0..count {
        let name = cur.read_string("row col name")?;
        let val = decode_value(cur)?;
        row.set(name, val);
    }
    Ok(row)
}

fn encode_value(val: &StoreValue, out: &mut Vec<u8>) {
    match val {
        StoreValue::Null => out.push(0),
        StoreValue::Bool(b) => {
            out.push(1);
            out.push(u8::from(*b));
        }
        StoreValue::Int(n) => {
            out.push(2);
            out.extend_from_slice(&n.to_le_bytes());
        }
        StoreValue::F64(bits) => {
            out.push(3);
            let canon = if f64::from_bits(*bits).is_nan() {
                CANON_NAN_BITS
            } else {
                *bits
            };
            out.extend_from_slice(&canon.to_le_bytes());
        }
        StoreValue::Utf8(s) => {
            out.push(4);
            encode_str(s, out);
        }
        StoreValue::Bytes(b) => {
            out.push(5);
            out.extend_from_slice(&(b.len() as u32).to_le_bytes());
            out.extend_from_slice(b);
        }
        StoreValue::Timestamp(ts) => {
            out.push(6);
            out.extend_from_slice(&ts.to_le_bytes());
        }
    }
}

fn decode_value(cur: &mut Cursor<'_>) -> Result<StoreValue, PersistError> {
    match cur.read_u8("value tag")? {
        0 => Ok(StoreValue::Null),
        1 => Ok(StoreValue::Bool(cur.read_u8("bool")? != 0)),
        2 => Ok(StoreValue::Int(cur.read_i64("int")?)),
        3 => {
            let bits = cur.read_u64("f64")?;
            let canon = if f64::from_bits(bits).is_nan() {
                CANON_NAN_BITS
            } else {
                bits
            };
            Ok(StoreValue::F64(canon))
        }
        4 => Ok(StoreValue::Utf8(cur.read_string("utf8 value")?)),
        5 => {
            let len = cur.read_u32("bytes len")? as usize;
            let slice = cur.take_slice(len, "bytes payload")?;
            Ok(StoreValue::Bytes(slice.to_vec()))
        }
        6 => Ok(StoreValue::Timestamp(cur.read_i64("timestamp")?)),
        other => Err(PersistError::CorruptHeader {
            detail: format!("unknown value tag {other}"),
        }),
    }
}

pub(crate) fn encode_str(s: &str, out: &mut Vec<u8>) {
    out.extend_from_slice(&(s.len() as u32).to_le_bytes());
    out.extend_from_slice(s.as_bytes());
}

pub(crate) struct Cursor<'a> {
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> Cursor<'a> {
    pub(crate) const fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, pos: 0 }
    }

    pub(crate) const fn pos(&self) -> usize {
        self.pos
    }

    pub(crate) const fn remaining(&self) -> usize {
        self.bytes.len().saturating_sub(self.pos)
    }

    pub(crate) fn take_slice(&mut self, len: usize, label: &str) -> Result<&'a [u8], PersistError> {
        let Some(end) = self.pos.checked_add(len) else {
            return Err(PersistError::CorruptHeader {
                detail: format!("length overflow reading {label}"),
            });
        };
        if end > self.bytes.len() {
            return Err(PersistError::CorruptHeader {
                detail: format!("unexpected EOF reading {label}"),
            });
        }
        let slice = &self.bytes[self.pos..end];
        self.pos = end;
        Ok(slice)
    }

    pub(crate) fn take_array<const N: usize>(
        &mut self,
        label: &str,
    ) -> Result<[u8; N], PersistError> {
        let slice = self.take_slice(N, label)?;
        let mut arr = [0u8; N];
        arr.copy_from_slice(slice);
        Ok(arr)
    }

    pub(crate) fn read_u8(&mut self, label: &str) -> Result<u8, PersistError> {
        Ok(self.take_array::<1>(label)?[0])
    }

    pub(crate) fn read_u32(&mut self, label: &str) -> Result<u32, PersistError> {
        Ok(u32::from_le_bytes(self.take_array::<4>(label)?))
    }

    pub(crate) fn read_u64(&mut self, label: &str) -> Result<u64, PersistError> {
        Ok(u64::from_le_bytes(self.take_array::<8>(label)?))
    }

    pub(crate) fn read_i64(&mut self, label: &str) -> Result<i64, PersistError> {
        Ok(i64::from_le_bytes(self.take_array::<8>(label)?))
    }

    pub(crate) fn read_string(&mut self, label: &str) -> Result<String, PersistError> {
        let len = self.read_u32(label)? as usize;
        let slice = self.take_slice(len, label)?;
        let text = std::str::from_utf8(slice).map_err(|_| PersistError::CorruptHeader {
            detail: format!("invalid UTF-8 while reading {label}"),
        })?;
        Ok(text.to_owned())
    }
}
