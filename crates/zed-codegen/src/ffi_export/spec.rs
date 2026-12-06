//! Declarative `@export("c")` and `@export("dlpack")` export specification IR
//! and fail-closed signature / lifetime / identifier validators
//! (`design/05-06 §9`).

#![forbid(unsafe_code)]

use thiserror::Error;
use zed_rt::ffi_arena::{DLDataType, DLDevice};

use crate::c_abi::{AbiStandard, CAbiTarget, CLayoutError, CTypeId};

pub use super::spec_validate::is_valid_c_ident;

/// Maximum tensor rank supported by `@export("dlpack")` descriptors.
pub const MAX_DLPACK_RANK: u32 = zed_rt::ffi_arena::MAX_DLPACK_RANK as u32;

/// Export ABI surface kind (`@export("c")` vs `@export("dlpack")`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ExportKind {
    /// Standard C11/C++11 exported function (`@export("c")`).
    C,
    /// Zero-copy read-only DLPack v1.0 tensor exporter (`@export("dlpack")`).
    DlPack,
}

impl ExportKind {
    /// Stable discriminant tag for BLAKE3 manifest hashing.
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::C => 1,
            Self::DlPack => 2,
        }
    }
}

/// Entry-boundary validation and ownership contract for one exported C parameter (`design/05-06 §9.2`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportParamContract {
    /// Plain scalar, pointer, or fixed C struct passed by value (zero extra validation).
    ByValueScalarOrStruct,
    /// Lent `<prefix>_str`: validates non-NULL when `len > 0`, valid UTF-8, and trailing NUL.
    LentUtf8String,
    /// Lent `[T]` slice: validates `items != NULL` when `len > 0`.
    LentSlice,
    /// Lent `Set(T)`: validates `items != NULL` when `len > 0` and strictly ascending order.
    LentSet,
    /// Lent `Map(K, V)`: validates non-NULL `keys`/`values` when `len > 0` and strictly ascending keys.
    LentMap,
    /// Lent tagged union: validates discriminant matches one of `valid_tags`.
    LentTaggedUnion {
        /// Allowed discriminant tag values.
        valid_tags: Vec<i128>,
    },
    /// Borrowed/held DLPack v1.0 tensor input with optional `held(by:)` lifetime owner and alignment.
    HeldTensorInput {
        /// Whether the incoming tensor must carry `DLPACK_FLAG_BITMASK_READ_ONLY`.
        require_read_only: bool,
        /// Optional holder parameter name (`held(by: holder)`).
        held_by: Option<String>,
        /// Required buffer alignment in bytes (must be power of two, e.g. `64` or `4096`).
        aligned: u32,
    },
}

/// Return marshaling strategy for an exported function (`design/05-06 §§9.3, 9.5`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum ExportReturnMode {
    /// Plain scalar, void, or fixed-layout C struct returned via target psABI registers/sret.
    DirectValue,
    /// Heap-owning value serialized in one `O(N)` pass into a single contiguous `malloc` arena
    /// preserving shared DAGs and freed in `O(1)` via `<prefix>_free(root)`.
    ContiguousDagArena,
    /// Zero-copy read-only DLPack v1.0 `DLManagedTensorVersioned` capsule pinned via `held(by:)`.
    DlPackReadOnlyTensor {
        /// Element data type (`DLDataType`).
        dtype: DLDataType,
        /// Target device (`DLDevice`).
        device: DLDevice,
        /// Tensor rank (`<= MAX_DLPACK_RANK`).
        rank: u32,
        /// Must always be `true` (`DLPACK_FLAG_BITMASK_READ_ONLY`); `false` is rejected fail-closed.
        read_only: bool,
        /// Optional parameter name acting as the `held(by:)` pin holder.
        held_by_param: Option<String>,
    },
}

/// Single formal parameter of an exported C function.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportParam {
    /// C parameter identifier.
    pub name: String,
    /// Lowered C ABI type inside [`crate::c_abi::CTypeArena`].
    pub c_ty: CTypeId,
    /// Entry-boundary validation and lending contract.
    pub contract: ExportParamContract,
    /// `true` when the Zed parameter carries a computed default value (generates `<fn>_opts`).
    pub has_default: bool,
}

impl ExportParam {
    /// Creates a required plain-value exported parameter.
    #[must_use]
    pub fn plain(name: impl Into<String>, c_ty: CTypeId) -> Self {
        Self {
            name: name.into(),
            c_ty,
            contract: ExportParamContract::ByValueScalarOrStruct,
            has_default: false,
        }
    }

    /// Attaches an explicit [`ExportParamContract`].
    #[must_use]
    pub fn with_contract(mut self, contract: ExportParamContract) -> Self {
        self.contract = contract;
        self
    }

    /// Marks this parameter as optional with a Zed default (`<fn>_opts`).
    #[must_use]
    pub const fn with_default(mut self) -> Self {
        self.has_default = true;
        self
    }
}

/// Complete specification of one `@export("c")` or `@export("dlpack")` function.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct ExportFnSpec {
    /// Exported C symbol name (unique across the module).
    pub c_symbol: String,
    /// Source Zed declaration name.
    pub zed_name: String,
    /// Export kind (`C` or `DlPack`).
    pub kind: ExportKind,
    /// Ordered formal parameters.
    pub params: Vec<ExportParam>,
    /// Return value C type inside [`crate::c_abi::CTypeArena`] (`CPrim::Void` permitted for `DirectValue`).
    pub ret_c_ty: CTypeId,
    /// Return marshaling contract (direct value, contiguous `O(N)` DAG arena, or DLPack v1.0).
    pub ret_mode: ExportReturnMode,
    /// Explicit generic monomorphization bindings (`with: { S: i32, ... }`).
    pub monomorph_args: Vec<(String, String)>,
    /// Optional domain failure atom names mapped into `<fn>_result_tag`.
    pub failure_atoms: Vec<String>,
}

/// Complete package-level C library export specification (`zedc build --c-library`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExportModuleSpec {
    /// C identifier prefix for header guards, helper types, and `<prefix>_free` / `<prefix>_abi_hash`.
    pub prefix: String,
    /// Semantic version string emitted into `#define <PREFIX>_VERSION`.
    pub version: String,
    /// Target C psABI profile.
    pub target: CAbiTarget,
    /// Target header dialect (`C11` or `Cpp11`).
    pub standard: AbiStandard,
    /// Explicitly exported C aggregate/enum type IDs (in addition to types reachable from functions).
    pub exported_types: Vec<CTypeId>,
    /// Exported functions in declaration order.
    pub functions: Vec<ExportFnSpec>,
}

/// Fail-closed validation or planning error for `@export("c")` / `@export("dlpack")`.
#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum FfiExportError {
    /// Invalid or reserved C11/C++11 identifier.
    #[error("invalid C/C++ identifier for {role}: `{name}`")]
    InvalidIdentifier {
        /// Semantic role (`prefix`, `c_symbol`, `param`, `failure_atom`, `type_name`).
        role: &'static str,
        /// Offending identifier string.
        name: String,
    },
    /// Invalid semantic version string (empty or contains control/quote characters).
    #[error("invalid export version string: `{0}`")]
    InvalidVersion(String),
    /// Two `@export` declarations resolved to the same C symbol (`design/04-04`).
    #[error("duplicate exported C symbol `{0}`")]
    DuplicateExportSymbol(String),
    /// Duplicate parameter identifier within one exported function.
    #[error("duplicate parameter `{param}` in exported function `{symbol}`")]
    DuplicateParamName {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Repeated parameter name.
        param: String,
    },
    /// Duplicate failure atom variant name within one exported function result union.
    #[error("duplicate failure atom `{atom}` in exported function `{symbol}`")]
    DuplicateFailureAtom {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Repeated failure atom name.
        atom: String,
    },
    /// `held(by: holder)` names a parameter not present in the function signature (or self-referential).
    #[error("invalid held(by: `{holder}`) lifetime owner in exported function `{symbol}`")]
    UnknownHeldByHolder {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Unknown or invalid holder parameter name.
        holder: String,
    },
    /// Alignment constraint on a held tensor parameter is zero or not a power of two.
    #[error("invalid alignment {align} in exported function `{symbol}` (must be power of two)")]
    InvalidAlignment {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Invalid alignment value.
        align: u32,
    },
    /// `@export("dlpack")` attempted to export a writable (non-read-only) tensor (`design/05-06 §9.5(1)`).
    #[error("DLPack export `{symbol}` must set DLPACK_FLAG_BITMASK_READ_ONLY")]
    DlPackMustBeReadOnly {
        /// Enclosing exported C symbol.
        symbol: String,
    },
    /// `@export("dlpack")` tensor rank exceeded [`MAX_DLPACK_RANK`] or invalid dtype.
    #[error("invalid DLPack tensor metadata in `{symbol}`: {reason}")]
    InvalidDlPackSpec {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Validation failure detail.
        reason: &'static str,
    },
    /// Tagged-union contract provided an empty or duplicate tag allowlist.
    #[error("invalid tagged-union contract on `{param}` in `{symbol}`: {reason}")]
    InvalidUnionContract {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Parameter name.
        param: String,
        /// Detail string.
        reason: &'static str,
    },
    /// Opaque handle type passed or returned by value instead of behind a pointer.
    #[error("opaque type `{name}` cannot be passed by value in `{symbol}`")]
    OpaqueByValue {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Opaque type name.
        name: String,
    },
    /// Invalid parameter C type (e.g., `void` parameter).
    #[error("invalid parameter `{param}` type in `{symbol}`: {reason}")]
    InvalidParamType {
        /// Enclosing exported C symbol.
        symbol: String,
        /// Offending parameter name.
        param: String,
        /// Static diagnostic reason.
        reason: &'static str,
    },
    /// Two distinct composite types resolved to the same C tag name.
    #[error("duplicate exported C type name `{0}`")]
    DuplicateTypeName(String),
    /// Underlying C11/C++11 layout or ABI classification error.
    #[error("C ABI layout error during export planning: {0}")]
    CLayout(#[from] CLayoutError),
}
