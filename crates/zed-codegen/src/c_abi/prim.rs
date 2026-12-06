//! C11/C++11 primitive scalar types and predicates.

#![forbid(unsafe_code)]

/// C11/C++11 primitive scalar types.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum CPrim {
    /// `void` (valid only as function return type or pointer pointee).
    Void,
    /// C11 `_Bool` / C++11 `bool`.
    Bool,
    /// `int8_t`.
    I8,
    /// `uint8_t`.
    U8,
    /// `int16_t`.
    I16,
    /// `uint16_t`.
    U16,
    /// `int32_t`.
    I32,
    /// `uint32_t`.
    U32,
    /// `int64_t`.
    I64,
    /// `uint64_t`.
    U64,
    /// GNU/Clang `__int128` (LP64 targets only).
    I128,
    /// GNU/Clang `unsigned __int128` (LP64 targets only).
    U128,
    /// Platform `long` (4B on Win64/ILP32, 8B on LP64).
    CLong,
    /// Platform `unsigned long`.
    CULong,
    /// Platform `size_t`.
    SizeT,
    /// Platform `ssize_t` / `intptr_t`.
    SSizeT,
    /// Platform `ptrdiff_t`.
    PtrDiffT,
    /// IEEE 754 binary32 (`float`).
    F32,
    /// IEEE 754 binary64 (`double`).
    F64,
    /// Platform `long double`.
    LongDouble,
}

impl CPrim {
    /// Returns the canonical C11 type spelling.
    #[inline]
    #[must_use]
    pub const fn c_name(self) -> &'static str {
        match self {
            Self::Void => "void",
            Self::Bool => "_Bool",
            Self::I8 => "int8_t",
            Self::U8 => "uint8_t",
            Self::I16 => "int16_t",
            Self::U16 => "uint16_t",
            Self::I32 => "int32_t",
            Self::U32 => "uint32_t",
            Self::I64 => "int64_t",
            Self::U64 => "uint64_t",
            Self::I128 => "__int128",
            Self::U128 => "unsigned __int128",
            Self::CLong => "long",
            Self::CULong => "unsigned long",
            Self::SizeT => "size_t",
            Self::SSizeT => "intptr_t",
            Self::PtrDiffT => "ptrdiff_t",
            Self::F32 => "float",
            Self::F64 => "double",
            Self::LongDouble => "long double",
        }
    }

    /// Returns `true` iff this primitive is an integer type (including `Bool`).
    #[inline]
    #[must_use]
    pub const fn is_integer(self) -> bool {
        matches!(
            self,
            Self::Bool
                | Self::I8
                | Self::U8
                | Self::I16
                | Self::U16
                | Self::I32
                | Self::U32
                | Self::I64
                | Self::U64
                | Self::I128
                | Self::U128
                | Self::CLong
                | Self::CULong
                | Self::SizeT
                | Self::SSizeT
                | Self::PtrDiffT
        )
    }

    /// Returns `true` iff this primitive is a signed integer type.
    #[inline]
    #[must_use]
    pub const fn is_signed_int(self) -> bool {
        matches!(
            self,
            Self::I8
                | Self::I16
                | Self::I32
                | Self::I64
                | Self::I128
                | Self::CLong
                | Self::SSizeT
                | Self::PtrDiffT
        )
    }

    /// Returns `true` iff this primitive is a floating-point type.
    #[inline]
    #[must_use]
    pub const fn is_float(self) -> bool {
        matches!(self, Self::F32 | Self::F64 | Self::LongDouble)
    }

    /// Stable integer discriminant for canonical BLAKE3 digests.
    #[inline]
    #[must_use]
    pub const fn tag(self) -> u8 {
        match self {
            Self::Void => 0,
            Self::Bool => 1,
            Self::I8 => 2,
            Self::U8 => 3,
            Self::I16 => 4,
            Self::U16 => 5,
            Self::I32 => 6,
            Self::U32 => 7,
            Self::I64 => 8,
            Self::U64 => 9,
            Self::I128 => 10,
            Self::U128 => 11,
            Self::CLong => 12,
            Self::CULong => 13,
            Self::SizeT => 14,
            Self::SSizeT => 15,
            Self::PtrDiffT => 16,
            Self::F32 => 17,
            Self::F64 => 18,
            Self::LongDouble => 19,
        }
    }
}
