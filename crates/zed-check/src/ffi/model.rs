//! Core data model and target psABI metrics for [`super`].

#![forbid(unsafe_code)]

use zed_intern::SymId;
use zed_span::Span;
use zed_types::TypeId;

pub use super::diag::FfiViolation;

/// Target psABI metrics visible to `zed-check` without depending on `zed-codegen`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FfiTargetAbi {
    /// x86-64 System V ABI (LP64).
    SysVAmd64,
    /// ARM64 AAPCS64 (LP64).
    Aarch64Aapcs64,
    /// Windows x64 ABI (LLP64).
    Win64,
    /// WebAssembly 32-bit linear-memory C ABI (ILP32).
    Wasm32,
    /// RISC-V RV32IM embedded ABI (ILP32).
    Rv32Im,
    /// ARM Cortex-M AAPCS32 embedded ABI (ILP32).
    CortexM,
}

impl FfiTargetAbi {
    /// Pointer width in bytes (`4` or `8`).
    #[inline]
    #[must_use]
    pub const fn ptr_size(self) -> u64 {
        match self {
            Self::SysVAmd64 | Self::Aarch64Aapcs64 | Self::Win64 => 8,
            Self::Wasm32 | Self::Rv32Im | Self::CortexM => 4,
        }
    }

    /// Natural pointer alignment in bytes (`4` or `8`).
    #[inline]
    #[must_use]
    pub const fn ptr_align(self) -> u64 {
        self.ptr_size()
    }

    /// Platform `sizeof(long)` in bytes (`8` on LP64, `4` on Win64/ILP32).
    #[inline]
    #[must_use]
    pub const fn c_long_size(self) -> u64 {
        match self {
            Self::SysVAmd64 | Self::Aarch64Aapcs64 => 8,
            Self::Win64 | Self::Wasm32 | Self::Rv32Im | Self::CortexM => 4,
        }
    }

    /// Maximum scalar alignment on this target (`8` on Cortex-M, `16` elsewhere).
    #[inline]
    #[must_use]
    pub const fn max_align(self) -> u64 {
        match self {
            Self::CortexM => 8,
            Self::SysVAmd64 | Self::Aarch64Aapcs64 | Self::Win64 | Self::Wasm32 | Self::Rv32Im => {
                16
            }
        }
    }

    /// Returns `true` iff this target uses MSVC/Win64 bit-field allocation
    /// rules (same storage-unit byte size required to share a unit).
    #[inline]
    #[must_use]
    pub const fn msvc_bitfield_rules(self) -> bool {
        matches!(self, Self::Win64)
    }

    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::SysVAmd64 => 1,
            Self::Aarch64Aapcs64 => 2,
            Self::Win64 => 3,
            Self::Wasm32 => 4,
            Self::Rv32Im => 5,
            Self::CortexM => 6,
        }
    }

    /// Canonical display name.
    #[inline]
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::SysVAmd64 => "sysv-amd64",
            Self::Aarch64Aapcs64 => "aarch64-aapcs64",
            Self::Win64 => "win64",
            Self::Wasm32 => "wasm32",
            Self::Rv32Im => "rv32im",
            Self::CortexM => "cortex-m",
        }
    }
}

/// Export marshaling regime for `@export("c")`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum FfiExportMode {
    /// Strict raw C11 ABI (fixed-width scalars, structs, pointers, fixed arrays, enums).
    RawCAbi,
    /// Symmetric `--c-library` arena export (`design/05-06 §9.1(5)`: adds `Utf8String`, `[T]`, `Set(T)`, `Map(K, V)`).
    CLibraryArena,
}

impl FfiExportMode {
    /// Stable discriminant tag for BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::RawCAbi => 1,
            Self::CLibraryArena => 2,
        }
    }
}

/// Direction and binding metadata of an FFI boundary declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FfiDirection {
    /// `@foreign("library", "symbol")` import from native C code.
    ForeignImport {
        /// Foreign library identifier (e.g. `"sqlite3"`, `"uringshim"`).
        library: String,
        /// C linker symbol name.
        symbol: String,
        /// `true` iff marked `with commutes(#all)` (pure stateless C helper).
        commutes_all: bool,
        /// `true` iff declared `isolate: true` (child-process isolated library).
        isolated: bool,
    },
    /// `@export("c", ...)` exported C symbol implemented in Zed.
    CExport {
        /// Exported C symbol name.
        export_name: String,
        /// Raw C11 ABI vs symmetric `--c-library` arena marshaling.
        mode: FfiExportMode,
    },
}

/// Closed ownership/lifetime facet set across FFI boundaries (`design/05-06 §3`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FfiOwnershipFacet {
    /// Plain value copy / no special ownership transfer.
    None,
    /// Return value attaches automatic release function `with release(fn)`.
    Release(SymId),
    /// Return value keeps parameter handles alive (`with keeps(x, ...)`).
    Keeps(Vec<SymId>),
    /// Parameter consumes caller handle unconditionally (`with consumes()`).
    Consumes,
    /// Parameter consumes caller handle unless call returns error atom `unless`.
    ConsumesUnless(SymId),
    /// Parameter is temporarily borrowed strictly for call duration (`@borrowed`).
    Borrowed,
    /// Parameter transfers ownership into foreign arena/allocator (`with transfer(a)`).
    Transfer(SymId),
    /// Parameter buffer is pinned at `aligned` and held by `holder` (`with held(by:, aligned:)`).
    HeldBy {
        /// Parameter name of the foreign holder.
        holder: SymId,
        /// Required alignment in bytes (must be power of two `>= alignof(T)`).
        aligned: u32,
    },
    /// Return value hands a previously `held` buffer back to Zed (`with handedBack()`).
    HandedBack,
    /// Parameter cancels/unregisters all buffers held by it (`with dropsHeld()`).
    DropsHeld,
}

/// Parameter descriptor inside an [`FfiSigSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiParamSpec {
    /// Parameter identifier.
    pub name: SymId,
    /// Semantic Zed type in [`zed_types::TypeArena`].
    pub ty: TypeId,
    /// Ownership/lifetime facet attached to this parameter.
    pub ownership: FfiOwnershipFacet,
    /// `true` iff this parameter carries `#secret` / `taint(#secret)` (directly or transitively).
    pub is_secret: bool,
    /// `true` iff an explicit `@declassify` boundary was attached.
    pub declassified: bool,
    /// `true` iff this parameter passes a foreign handle or resource token (`Ptr(Opaque)`).
    pub is_handle: bool,
    /// `true` iff this parameter passes a foreign callback.
    pub is_callback: bool,
    /// Source span of the parameter.
    pub span: Span,
}

/// Return descriptor inside an [`FfiSigSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiReturnSpec {
    /// Semantic Zed return type in [`zed_types::TypeArena`].
    pub ty: TypeId,
    /// Ownership/lifetime facet attached to the return value.
    pub ownership: FfiOwnershipFacet,
    /// `true` iff the return value carries `#secret` / `taint(#secret)`.
    pub is_secret: bool,
    /// `true` iff an explicit `@declassify` boundary was attached.
    pub declassified: bool,
    /// `true` iff the return value produces a foreign handle or resource token.
    pub is_handle: bool,
    /// Source span of the return type.
    pub span: Span,
}

/// Full typed signature specification verified by [`super::verify_ffi_signature`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiSigSpec {
    /// Zed declaration identifier.
    pub name: SymId,
    /// Import vs export direction metadata.
    pub direction: FfiDirection,
    /// Target ABI for layout/alignment verification.
    pub target: FfiTargetAbi,
    /// Ordered parameter specifications.
    pub params: Vec<FfiParamSpec>,
    /// Return specification.
    pub ret: FfiReturnSpec,
    /// `true` iff invoked/declared inside a `@cryptosafe` scope.
    pub in_cryptosafe_scope: bool,
    /// Source span of the declaration.
    pub span: Span,
}

/// One field specification inside an [`FfiStructSpec`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiFieldSpec {
    /// Field identifier.
    pub name: SymId,
    /// Field semantic Zed type (ignored for layout/FFI safety when `is_erased == true`).
    pub ty: TypeId,
    /// `true` iff declared `@erased` (stripped to 0 bytes before C ABI layout!).
    pub is_erased: bool,
    /// `true` iff marked `local`.
    pub is_local: bool,
    /// `true` iff this field carries `#secret` taint.
    pub is_secret: bool,
    /// Optional explicit byte offset (`with at(n)`).
    pub explicit_offset: Option<u64>,
    /// Optional per-field minimum alignment (`@align(n)`).
    pub explicit_align: Option<u32>,
    /// Optional bit-field width (`with bits(k)`).
    pub bit_width: Option<u8>,
    /// Source span of the field.
    pub span: Span,
}

/// Foreign or exported C struct specification checked by [`super::verify_ffi_struct`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FfiStructSpec {
    /// Struct name.
    pub name: SymId,
    /// Declared fields (runtime and `@erased` ghost fields).
    pub fields: Vec<FfiFieldSpec>,
    /// Optional `@packed(n)` cap.
    pub pack: Option<u32>,
    /// Optional `@align(n)` minimum alignment.
    pub min_align: Option<u32>,
    /// `true` for opaque handle declarations (`@foreign struct Ring {}`).
    pub is_opaque: bool,
    /// `true` iff the struct carries `#hint layout(...)` without an explicit FFI wire layout (`design/04-05 §8.4`).
    pub has_layout_hint_without_wire: bool,
    /// Source span of the struct declaration.
    pub span: Span,
}
