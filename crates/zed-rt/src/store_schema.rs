//! Declarative store schema, typed columns, values, rows, and errors
//! (`design/03-06 §6.8`, `R5-01a/resilience`).

#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use thiserror::Error;

use crate::iter_drop::ResourceError;
use crate::port_types::CommitStrength;
use crate::store_handshake::compute_schema_fingerprint;
use crate::word::{CANON_NAN_BITS, Word, builtin_atom};

/// Backing store technology declared via `with store(...)` (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StoreKind {
    /// Relational PostgreSQL catalog (`with store(postgres(...))`).
    Postgres,
    /// Codec-backed file store (`with store(file(path, format))`).
    File,
    /// Key-value store (`with store(kv(endpoint))`).
    Kv,
}

/// Access mode checked during the startup catalog handshake (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StoreAccessMode {
    /// Read-only projection: enforces `StoreRow <: ProgramRow`.
    ReadOnly,
    /// Read-write store: enforces BOTH `StoreRow <: ProgramRow` AND `ProgramRow <: StoreRequiredCols`.
    ReadWrite,
}

/// Typed store column domain supporting structural width/range subtyping.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StoreColType {
    /// Boolean value (`bool`).
    Bool,
    /// Unbounded exact integer (`int`).
    Int,
    /// Signed 32-bit integer column (`int32`).
    Int32,
    /// Signed 64-bit integer column (`int64`).
    Int64,
    /// Canonical IEEE 754 `f64`.
    F64,
    /// UTF-8 text column with optional `varchar(max_len)` width bound.
    Utf8String {
        /// Optional maximum length (`None` = unbounded `text`).
        max_len: Option<u32>,
    },
    /// Raw byte sequence with optional maximum byte length.
    Bytes {
        /// Optional maximum length (`None` = unbounded `bytea`).
        max_len: Option<u32>,
    },
    /// Nanosecond UTC timestamp (`Timestamp`).
    Timestamp,
}

impl StoreColType {
    /// Returns `true` iff every value of `self` is a valid value of `target` (`self <: target`).
    #[must_use]
    pub const fn is_subtype_of(self, target: Self) -> bool {
        match (self, target) {
            (Self::Bool, Self::Bool)
            | (Self::F64, Self::F64)
            | (Self::Timestamp, Self::Timestamp)
            | (Self::Int, Self::Int)
            | (Self::Int64, Self::Int64 | Self::Int)
            | (Self::Int32, Self::Int32 | Self::Int64 | Self::Int) => true,
            (Self::Utf8String { max_len: a }, Self::Utf8String { max_len: b })
            | (Self::Bytes { max_len: a }, Self::Bytes { max_len: b }) => match (a, b) {
                (_, None) => true,
                (Some(la), Some(lb)) => la <= lb,
                (None, Some(_)) => false,
            },
            _ => false,
        }
    }

    /// Checks whether non-null `val` conforms to this column's type and width constraint.
    #[must_use]
    pub fn matches_value(self, val: &StoreValue) -> bool {
        match (self, val) {
            (Self::Bool, StoreValue::Bool(_))
            | (Self::Int | Self::Int64, StoreValue::Int(_))
            | (Self::F64, StoreValue::F64(_))
            | (Self::Timestamp, StoreValue::Timestamp(_)) => true,
            (Self::Int32, StoreValue::Int(n)) => i32::try_from(*n).is_ok(),
            (Self::Utf8String { max_len }, StoreValue::Utf8(s)) => max_len.is_none_or(|limit| {
                let lim = limit as usize;
                s.len() <= lim || s.chars().count() <= lim
            }),
            (Self::Bytes { max_len }, StoreValue::Bytes(b)) => {
                max_len.is_none_or(|limit| b.len() <= limit as usize)
            }
            _ => false,
        }
    }

    pub(crate) const fn discriminant_tag(self) -> u64 {
        match self {
            Self::Bool => 1,
            Self::Int => 2,
            Self::Int32 => 3,
            Self::Int64 => 4,
            Self::F64 => 5,
            Self::Utf8String { max_len: None } => 6,
            Self::Utf8String { max_len: Some(n) } => (6u64 << 32) | (n as u64),
            Self::Bytes { max_len: None } => 7,
            Self::Bytes { max_len: Some(n) } => (7u64 << 32) | (n as u64),
            Self::Timestamp => 8,
        }
    }
}

/// Column declaration inside a [`StoreSchema`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreColumn {
    /// Column name.
    pub name: String,
    /// Column value type and optional width bound.
    pub col_type: StoreColType,
    /// Whether SQL `NULL` (`StoreValue::Null`) is allowed.
    pub nullable: bool,
    /// Whether the backing store supplies a default value on omitted writes.
    pub has_default: bool,
    /// Whether this column participates in the mandatory non-null primary key.
    pub primary_key: bool,
    /// Whether non-null values in this column must be globally unique.
    pub unique: bool,
}

impl StoreColumn {
    /// Creates a required (`NOT NULL`, no default, non-PK, non-unique) column.
    #[must_use]
    pub fn new(name: impl Into<String>, col_type: StoreColType) -> Self {
        Self {
            name: name.into(),
            col_type,
            nullable: false,
            has_default: false,
            primary_key: false,
            unique: false,
        }
    }

    /// Marks this column nullable (`NULL` / `#none` permitted).
    #[must_use]
    pub const fn nullable(mut self) -> Self {
        self.nullable = true;
        self
    }

    /// Marks this column as having a store-side default value.
    #[must_use]
    pub const fn with_default(mut self) -> Self {
        self.has_default = true;
        self
    }

    /// Marks this column as part of the mandatory non-null primary key.
    #[must_use]
    pub const fn primary_key(mut self) -> Self {
        self.primary_key = true;
        self
    }

    /// Marks this column as enforcing a uniqueness constraint (`#collision`).
    #[must_use]
    pub const fn unique(mut self) -> Self {
        self.unique = true;
        self
    }

    /// Returns `true` iff writes must explicitly supply this column (`NOT NULL` with no default).
    #[must_use]
    pub const fn is_required_for_write(&self) -> bool {
        !self.nullable && !self.has_default
    }
}

/// Typed value stored in one column of a [`StoreRow`].
///
/// Distinguishes SQL `NULL` ([`Self::Null`]) from an absent row (`StoreError::NotFound`).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StoreValue {
    /// SQL `NULL` / stored `#none`.
    Null,
    /// Boolean column value.
    Bool(bool),
    /// Signed 64-bit integer column value.
    Int(i64),
    /// Canonical IEEE 754 `f64` bit pattern (NaN canonicalized to `CANON_NAN_BITS`).
    F64(u64),
    /// UTF-8 string value.
    Utf8(String),
    /// Raw bytes value.
    Bytes(Vec<u8>),
    /// UTC timestamp in nanoseconds.
    Timestamp(i64),
}

impl StoreValue {
    /// Constructs a canonicalized `f64` store value.
    #[must_use]
    pub fn f64(val: f64) -> Self {
        let bits = if val.is_nan() {
            CANON_NAN_BITS
        } else {
            val.to_bits()
        };
        Self::F64(bits)
    }

    /// Returns `true` iff this value is SQL `NULL`.
    #[must_use]
    pub const fn is_null(&self) -> bool {
        matches!(self, Self::Null)
    }
}

/// Structural row stored under a primary key in [`crate::store::Store`].
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct StoreRow {
    cols: BTreeMap<String, StoreValue>,
}

impl StoreRow {
    /// Creates an empty row.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            cols: BTreeMap::new(),
        }
    }

    /// Inserts or replaces column `name` with `val` and returns `self`.
    #[must_use]
    pub fn with_col(mut self, name: impl Into<String>, val: StoreValue) -> Self {
        self.cols.insert(name.into(), val);
        self
    }

    /// Inserts or replaces column `name` in place.
    pub fn set(&mut self, name: impl Into<String>, val: StoreValue) {
        self.cols.insert(name.into(), val);
    }

    /// Looks up column `name`.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&StoreValue> {
        self.cols.get(name)
    }

    /// Borrows all `(column_name, value)` entries in canonical sorted order.
    #[must_use]
    pub const fn columns(&self) -> &BTreeMap<String, StoreValue> {
        &self.cols
    }
}

/// Typed failures raised by declarative store schemas, catalog handshakes, and transactions.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum StoreError {
    /// Schema handshake or contract invariant failed (`#contractMismatch`).
    #[error("store contract mismatch: {detail}")]
    ContractMismatch {
        /// Detailed explanation of the schema or contract mismatch.
        detail: String,
    },
    /// Optimistic concurrent write or unique-index collision (`#collision`).
    #[error("store collision on key `{key}`: {detail}")]
    Collision {
        /// Primary key that triggered the collision.
        key: String,
        /// Explanation of the conflicting generation or unique constraint.
        detail: String,
    },
    /// Requested key is not present in the store (`#notFound`).
    #[error("store key not found: `{key}`")]
    NotFound {
        /// Missing primary key.
        key: String,
    },
    /// Schema definition itself was malformed (empty name, duplicate column, nullable PK, etc.).
    #[error("invalid store schema: {detail}")]
    InvalidSchema {
        /// Validation failure description.
        detail: String,
    },
    /// Row failed type, nullability, or width validation against the schema.
    #[error("invalid store row: {detail}")]
    InvalidRow {
        /// Row validation error detail.
        detail: String,
    },
    /// Attempted to use a [`crate::store::StoreTxn`] after commit, rollback, or Step-2 abort.
    #[error("transaction {txn_id} was already consumed or aborted")]
    TxnAlreadyConsumed {
        /// Consumed or aborted transaction identifier.
        txn_id: u64,
    },
    /// Commit generation counter reached `u64::MAX` and cannot advance safely (`#intOverflow`).
    #[error("store commit generation overflowed u64::MAX")]
    GenerationOverflow,
    /// Underlying explicit-resource finalizer registry error.
    #[error("resource finalizer error: {0}")]
    ResourceRegistry(#[from] ResourceError),
}

impl StoreError {
    /// Maps this error to its canonical built-in failure atom [`Word`].
    #[must_use]
    pub const fn to_atom_word(&self) -> Word {
        match self {
            Self::ContractMismatch { .. }
            | Self::InvalidSchema { .. }
            | Self::TxnAlreadyConsumed { .. }
            | Self::ResourceRegistry(_) => Word::atom(builtin_atom::CONTRACT_MISMATCH),
            Self::Collision { .. } => Word::atom(builtin_atom::COLLISION),
            Self::NotFound { .. } => Word::atom(builtin_atom::NOT_FOUND),
            Self::InvalidRow { .. } => Word::atom(builtin_atom::TYPE_MISMATCH),
            Self::GenerationOverflow => Word::atom(builtin_atom::INT_OVERFLOW),
        }
    }
}

/// Compile-time pinned declarative store schema (`design/03-06 §6.8`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreSchema {
    name: String,
    kind: StoreKind,
    commit_strength: CommitStrength,
    columns: BTreeMap<String, StoreColumn>,
    primary_key_cols: Vec<String>,
    unique_cols: Vec<String>,
    fingerprint: u64,
}

impl StoreSchema {
    /// Validates and constructs a pinned [`StoreSchema`].
    ///
    /// Enforces non-empty name, unique column names, at least one primary key column,
    /// and non-null primary keys (`design/03-06 §6.8`).
    pub fn new(
        name: impl Into<String>,
        kind: StoreKind,
        commit_strength: CommitStrength,
        cols: Vec<StoreColumn>,
    ) -> Result<Self, StoreError> {
        let name = name.into();
        if name.trim().is_empty() {
            return Err(StoreError::InvalidSchema {
                detail: "store schema name cannot be empty".to_owned(),
            });
        }
        let mut columns = BTreeMap::new();
        for col in cols {
            if col.name.trim().is_empty() {
                return Err(StoreError::InvalidSchema {
                    detail: "column name cannot be empty".to_owned(),
                });
            }
            if col.primary_key && col.nullable {
                return Err(StoreError::InvalidSchema {
                    detail: format!("primary key column `{}` must be NOT NULL", col.name),
                });
            }
            if columns.contains_key(&col.name) {
                return Err(StoreError::InvalidSchema {
                    detail: format!("duplicate column `{}` in schema `{name}`", col.name),
                });
            }
            columns.insert(col.name.clone(), col);
        }
        let mut primary_key_cols = Vec::new();
        let mut unique_cols = Vec::new();
        for (col_name, col) in &columns {
            if col.primary_key {
                primary_key_cols.push(col_name.clone());
            }
            if col.unique {
                unique_cols.push(col_name.clone());
            }
        }
        if primary_key_cols.is_empty() {
            return Err(StoreError::InvalidSchema {
                detail: format!("schema `{name}` must declare a primary key"),
            });
        }
        let fingerprint = compute_schema_fingerprint(kind, &columns, None);
        Ok(Self {
            name,
            kind,
            commit_strength,
            columns,
            primary_key_cols,
            unique_cols,
            fingerprint,
        })
    }

    /// Schema identifier.
    #[must_use]
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Backing store technology.
    #[must_use]
    pub const fn kind(&self) -> StoreKind {
        self.kind
    }

    /// Commit durability strength (`#transactional`, `#idempotent`, `#raw`).
    #[must_use]
    pub const fn commit_strength(&self) -> CommitStrength {
        self.commit_strength
    }

    /// Ordered map of columns by column name.
    #[must_use]
    pub const fn columns(&self) -> &BTreeMap<String, StoreColumn> {
        &self.columns
    }

    /// Sorted primary key column names.
    #[must_use]
    pub fn primary_key_cols(&self) -> &[String] {
        &self.primary_key_cols
    }

    /// Sorted unique-constrained column names.
    #[must_use]
    pub fn unique_cols(&self) -> &[String] {
        &self.unique_cols
    }

    /// Returns `true` iff this store's commit strength admits `#collision` discharge.
    #[must_use]
    pub const fn allows_collision_discharge(&self) -> bool {
        self.commit_strength.allows_collision_discharge()
    }

    /// Canonical order-independent schema fingerprint.
    #[must_use]
    pub const fn fingerprint(&self) -> u64 {
        self.fingerprint
    }

    /// Validates that `row` satisfies every required column, type, nullability, and width constraint.
    pub fn validate_row_for_write(&self, row: &StoreRow) -> Result<(), StoreError> {
        for (col_name, col) in &self.columns {
            match row.get(col_name) {
                None if col.is_required_for_write() => {
                    return Err(StoreError::InvalidRow {
                        detail: format!("missing required NOT NULL column `{col_name}`"),
                    });
                }
                None => {}
                Some(StoreValue::Null) if !col.nullable => {
                    return Err(StoreError::InvalidRow {
                        detail: format!("column `{col_name}` is NOT NULL"),
                    });
                }
                Some(StoreValue::Null) => {}
                Some(val) if !col.col_type.matches_value(val) => {
                    return Err(StoreError::InvalidRow {
                        detail: format!(
                            "value for column `{col_name}` violates {:?}",
                            col.col_type
                        ),
                    });
                }
                Some(_) => {}
            }
        }
        for col_name in row.columns().keys() {
            if !self.columns.contains_key(col_name) {
                return Err(StoreError::InvalidRow {
                    detail: format!("unknown column `{col_name}` not in schema `{}`", self.name),
                });
            }
        }
        Ok(())
    }
}
