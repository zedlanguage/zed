//! Core data model for typed `with store(...)` schema bindings and validated
//! zero-allocation query handles (`design/03-06 §6.8`).

#![forbid(unsafe_code)]

use zed_domains::{Bound, Interval};
use zed_hash::FastHashMap;
use zed_intern::{Interner, SymId};
use zed_num::Int;
use zed_span::Span;
use zed_types::{KeyValidity, TypeArena, TypeId, is_valid_key_type};

use crate::codec::CodecClass;
use crate::facet::ProofGrade;
use crate::ports::{Commutes, PortCommitStrength};

/// Backing store technology declared via `with store(...)` (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum StoreBackendKind {
    /// Relational PostgreSQL catalog (`with store(postgres(...))`).
    Postgres,
    /// Codec-backed file store (`with store(file(path, format))`).
    File,
    /// Key-value store (`with store(kv(endpoint))`).
    Kv,
}

impl StoreBackendKind {
    /// Canonical surface name matching `with store(<kind>(...))`.
    #[must_use]
    pub const fn as_name(self) -> &'static str {
        match self {
            Self::Postgres => "postgres",
            Self::File => "file",
            Self::Kv => "kv",
        }
    }

    pub(crate) const fn fingerprint_seed(self) -> u64 {
        match self {
            Self::Postgres => 0x5047_5351_0001,
            Self::File => 0x4649_4C45_0002,
            Self::Kv => 0x4B56_5354_0003,
        }
    }
}

/// Access direction enforced during bidirectional schema subtyping (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StoreAccessMode {
    /// Read-only projection: enforces `StoreRow <: ProgramRow`.
    ReadOnly,
    /// Read-write binding: enforces `StoreRow <: ProgramRow` AND `ProgramRow <: StoreRequiredCols`.
    ReadWrite,
}

/// Generation transaction commit policy (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StoreCommitMode {
    /// Wave-atomic commit at generation boundary (default).
    #[default]
    GenerationWave,
    /// Immediate per-write opt-out (`commit: #perWrite`).
    PerWrite,
}

/// Startup catalog drift check setting (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum StoreDriftCheckMode {
    /// Enforce startup fingerprint comparison on used columns (default).
    #[default]
    Enforced,
    /// Explicit opt-out (`check: #off`), graded as [`ProofGrade::Assumed`].
    OffAssumed,
}

/// Typed column domain inside a pinned `store(...)` schema.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum StoreFieldType {
    /// Boolean (`bool`).
    Bool,
    /// Unbounded exact integer (`int`).
    Int,
    /// Signed 32-bit integer (`int32`).
    Int32,
    /// Signed 64-bit integer (`int64`).
    Int64,
    /// IEEE-754 `f64` (disallowed in primary keys and unique indexes due to `NaN`).
    F64,
    /// UTF-8 string with optional `varchar(max_len)` width cap.
    Utf8String {
        /// Optional maximum character length (`None` = unbounded `text`).
        max_len: Option<u32>,
    },
    /// Raw bytes with optional maximum byte length.
    Bytes {
        /// Optional maximum byte length (`None` = unbounded `bytea`).
        max_len: Option<u32>,
    },
    /// UTC calendar timestamp (`Timestamp`).
    Timestamp,
    /// Semantic Zed type checked directly via [`zed_types::TypeArena`].
    Semantic(TypeId),
}

impl StoreFieldType {
    /// Returns `true` iff every value of `self` is a valid value of `target` (`self <: target`).
    #[must_use]
    pub fn is_subtype_of(self, target: Self, arena: &TypeArena) -> bool {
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
            (Self::Semantic(a), Self::Semantic(b)) => {
                matches!(zed_types::is_subtype(arena, a, b), Ok(true))
            }
            _ => false,
        }
    }

    /// Checks whether this column type is legal as a primary key or unique-index key.
    #[must_use]
    pub fn key_validity(self, arena: &TypeArena) -> KeyValidity {
        match self {
            Self::Bool
            | Self::Int
            | Self::Int32
            | Self::Int64
            | Self::Utf8String { .. }
            | Self::Bytes { .. }
            | Self::Timestamp => KeyValidity::Valid,
            Self::F64 => KeyValidity::MayContainNan(zed_types::FloatKind::F64),
            Self::Semantic(ty) => is_valid_key_type(arena, ty),
        }
    }

    /// Lowers this column domain into its semantic [`TypeId`] in `arena`.
    #[must_use]
    pub fn lower_to_type_id(self, arena: &mut TypeArena) -> TypeId {
        match self {
            Self::Bool => arena.bool_ty,
            Self::Int | Self::Timestamp => arena.int_ty,
            Self::Int32 => arena.int_interval(Interval::closed(
                Bound::Finite(Int::from(i32::MIN)),
                Bound::Finite(Int::from(i32::MAX)),
            )),
            Self::Int64 => arena.int_interval(Interval::closed(
                Bound::Finite(Int::from(i64::MIN)),
                Bound::Finite(Int::from(i64::MAX)),
            )),
            Self::F64 => arena.f64_ty,
            Self::Utf8String { .. } => arena.str_ty,
            Self::Bytes { .. } => arena.bytes_ty,
            Self::Semantic(ty) => ty,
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
            Self::Semantic(id) => (9u64 << 32) | (id.0 as u64),
        }
    }
}

/// Column declaration inside a [`VersionedStoreSchema`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreColumnSpec {
    /// Interned column name.
    pub name: SymId,
    /// Column type and optional width bound.
    pub field_type: StoreFieldType,
    /// Whether SQL `NULL` (`#none`) is permitted.
    pub nullable: bool,
    /// Whether the backing store provides a default value when omitted on write.
    pub has_default: bool,
    /// Whether this column participates in the mandatory non-null primary key.
    pub primary_key: bool,
    /// Whether non-null values in this column must be globally unique.
    pub unique: bool,
    /// Declaration source span.
    pub span: Span,
}

impl StoreColumnSpec {
    /// Constructs a required (`NOT NULL`, no default, non-PK, non-unique) column spec.
    #[must_use]
    pub const fn new(name: SymId, field_type: StoreFieldType, span: Span) -> Self {
        Self {
            name,
            field_type,
            nullable: false,
            has_default: false,
            primary_key: false,
            unique: false,
            span,
        }
    }

    /// Marks this column nullable.
    #[must_use]
    pub const fn nullable(mut self) -> Self {
        self.nullable = true;
        self
    }

    /// Marks this column as having a store-supplied default value.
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

    /// Marks this column as enforcing a single-column unique constraint.
    #[must_use]
    pub const fn unique(mut self) -> Self {
        self.unique = true;
        self
    }

    /// Returns `true` iff writes must explicitly supply this column (`NOT NULL` with no default).
    #[must_use]
    pub const fn is_required_for_write(self) -> bool {
        !self.nullable && !self.has_default
    }
}

/// Named single-column or composite unique index on a [`VersionedStoreSchema`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UniqueIndexSpec {
    /// Interned unique index name.
    pub name: SymId,
    /// Ordered list of indexed column names (non-empty, distinct).
    pub columns: Vec<SymId>,
    /// Declaration source span.
    pub span: Span,
}

/// Compile-time pinned versioned store schema (`design/03-06 §6.8`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VersionedStoreSchema {
    /// Interned table/store schema name.
    pub name: SymId,
    /// Strictly positive monotonic schema version (`>= 1`).
    pub version: u64,
    /// Backing store technology.
    pub kind: StoreBackendKind,
    /// Declared commit durability strength (`#transactional`, `#idempotent`, `#raw`).
    pub commit_strength: PortCommitStrength,
    /// Compile-time pinned schema artifact path (e.g. `"db/orders.sql"`), never a live DB URI.
    pub schema_artifact: String,
    /// Declared columns.
    pub columns: Vec<StoreColumnSpec>,
    /// Declared named unique indexes (single-column or composite).
    pub unique_indexes: Vec<UniqueIndexSpec>,
    /// Source span of the schema declaration.
    pub span: Span,
}

/// Compiler boundary facts attached to every elaborated `with store(...)` binding
/// (`design/03-06 §6.8`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StoreBoundaryMeta {
    /// Fusion always stops at the store boundary (`true`).
    pub stops_fusion: bool,
    /// Erasure always stops at the store boundary (`true`).
    pub stops_erasure: bool,
    /// Retention inference always stops at the store boundary (`true`).
    pub stops_retention: bool,
    /// The `store` facet never propagates to derived collections (`false`).
    pub propagates_to_derived: bool,
    /// Store operations commute across distinct keys (`Commutes::DistinctKeys`).
    pub commutes: Commutes,
    /// Missing-row lookup failure atom (`#notFound`).
    pub miss_atom: SymId,
}

/// Static declaration of a typed `with store(...)` collection binding.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct StoreBindingSpec {
    /// Interned collection binding name.
    pub binding_name: SymId,
    /// Compile-time pinned store schema.
    pub schema: VersionedStoreSchema,
    /// Program-side projected/written row columns.
    pub program_columns: Vec<StoreColumnSpec>,
    /// Access direction (`ReadOnly` vs `ReadWrite`).
    pub access_mode: StoreAccessMode,
    /// Codec protocol class attached to `store(file(path, format))` bindings.
    pub file_codec: Option<CodecClass>,
    /// Generation commit mode (`GenerationWave` default vs `PerWrite`).
    pub commit_mode: StoreCommitMode,
    /// Startup catalog drift check mode (`Enforced` vs `OffAssumed`).
    pub drift_check: StoreDriftCheckMode,
    /// Whether this binding relies on unique-constraint `#collision` remap discharge.
    pub uses_collision_discharge: bool,
    /// Whether `#collision` is handled or declared in the caller's return union.
    pub collision_handled: bool,
    /// Binding declaration source span.
    pub span: Span,
}

/// Validated, indexed store schema supporting `O(1)` zero-allocation steady-state queries.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ValidatedStoreSchema {
    pub(crate) raw: VersionedStoreSchema,
    pub(crate) col_index: FastHashMap<SymId, usize>,
    pub(crate) idx_index: FastHashMap<SymId, usize>,
    pub(crate) pk_indices: Vec<usize>,
    pub(crate) unique_col_indices: Vec<usize>,
    pub(crate) fingerprint: u64,
}

impl ValidatedStoreSchema {
    /// Original schema metadata.
    #[must_use]
    pub const fn schema(&self) -> &VersionedStoreSchema {
        &self.raw
    }

    /// Schema version (`>= 1`).
    #[must_use]
    pub const fn version(&self) -> u64 {
        self.raw.version
    }

    /// Order-independent canonical 64-bit schema fingerprint.
    #[must_use]
    pub const fn fingerprint(&self) -> u64 {
        self.fingerprint
    }

    /// Looks up column `name` in `O(1)` time with zero heap allocation.
    #[must_use]
    pub fn column(&self, name: SymId) -> Option<&StoreColumnSpec> {
        self.col_index
            .get(&name)
            .and_then(|&idx| self.raw.columns.get(idx))
    }

    /// Looks up a named composite/secondary unique index in `O(1)` time with zero allocation.
    #[must_use]
    pub fn unique_index(&self, name: SymId) -> Option<&UniqueIndexSpec> {
        self.idx_index
            .get(&name)
            .and_then(|&idx| self.raw.unique_indexes.get(idx))
    }

    /// Returns `true` iff `name` is part of the primary key (`O(1)`, zero allocation).
    #[must_use]
    pub fn is_primary_key(&self, name: SymId) -> bool {
        self.column(name).is_some_and(|c| c.primary_key)
    }

    /// Returns `true` iff `name` carries a single-column unique constraint (`O(1)`, zero allocation).
    #[must_use]
    pub fn is_unique_column(&self, name: SymId) -> bool {
        self.column(name).is_some_and(|c| c.unique)
    }

    /// Returns `true` iff `#collision` discharge is permitted (`#transactional` only).
    #[must_use]
    pub const fn allows_collision_discharge(&self) -> bool {
        self.raw.commit_strength.allows_collision_discharge()
    }

    /// Indices into `schema().columns` forming the primary key.
    #[must_use]
    pub fn primary_key_indices(&self) -> &[usize] {
        &self.pk_indices
    }

    /// Indices into `schema().columns` marked `unique`.
    #[must_use]
    pub fn unique_column_indices(&self) -> &[usize] {
        &self.unique_col_indices
    }

    /// Number of declared columns.
    #[must_use]
    pub fn column_count(&self) -> usize {
        self.raw.columns.len()
    }

    /// Number of declared named unique indexes.
    #[must_use]
    pub fn unique_index_count(&self) -> usize {
        self.raw.unique_indexes.len()
    }
}

/// Result of checking a typed `with store(...)` binding (`design/03-06 §6.8`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckedStoreBinding {
    /// Interned collection binding name.
    pub binding_name: SymId,
    /// Validated pinned schema.
    pub schema: ValidatedStoreSchema,
    /// Elaborated partial morphism type `K ->? V` in [`TypeArena`].
    pub elaborated_type: TypeId,
    /// Primary key type `K`.
    pub key_type: TypeId,
    /// Projected row record type `V` (with nullable columns as `T | #none`).
    pub row_type: TypeId,
    /// Store boundary metadata (fusion/erasure/retention stop, non-propagation).
    pub boundary: StoreBoundaryMeta,
    /// Proof grade of the startup drift check (`Proved` or `Assumed` when `check: #off`).
    pub drift_check_grade: ProofGrade,
    /// Access mode verified for this binding.
    pub access_mode: StoreAccessMode,
    /// Generation commit mode.
    pub commit_mode: StoreCommitMode,
}

impl CheckedStoreBinding {
    /// Looks up a column on the underlying validated schema with zero allocation.
    #[must_use]
    pub fn column(&self, name: SymId) -> Option<&StoreColumnSpec> {
        self.schema.column(name)
    }

    /// Returns `true` iff `check: #off` downgraded startup catalog drift checking to `Assumed`.
    #[must_use]
    pub const fn has_assumed_drift_check(&self) -> bool {
        matches!(self.drift_check_grade, ProofGrade::Assumed)
    }
}

pub(crate) fn sym_name(interner: &Interner, sym: SymId) -> &str {
    interner.resolve(sym).unwrap_or("?")
}

pub(crate) fn splitmix64(mut x: u64) -> u64 {
    x = x.wrapping_add(0x9e37_79b9_7f4a_7c15);
    let mut z = x;
    z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
    z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
    z ^ (z >> 31)
}
