//! Arena-backed C11/C++11 ABI type IR and declarative layout attributes
//! (`design/05-06 §2.1`).

#![forbid(unsafe_code)]

use std::fmt;

pub use super::error::CLayoutError;
pub use super::prim::CPrim;
use super::target::FieldEndian;

/// Compact `Copy` handle for a [`CType`] entry inside [`CTypeArena`].
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CTypeId(pub u32);

impl CTypeId {
    /// Returns the zero-based arena slot index.
    #[inline]
    #[must_use]
    pub const fn index(self) -> usize {
        self.0 as usize
    }
}

impl fmt::Display for CTypeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "ct{}", self.0)
    }
}

/// Declarative `#pragma pack(n)` / `@packed(n)` and `_Alignas(n)` / `@align(n)`
/// layout overrides on a composite C type (`design/05-06 §2.1`).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct LayoutAttr {
    /// Maximum member alignment cap (`@packed(n)` / `#pragma pack(n)`).
    pub pack: Option<u32>,
    /// Minimum overall aggregate alignment (`@align(n)` / `_Alignas(n)`).
    pub min_align: Option<u32>,
}

impl LayoutAttr {
    /// Default natural C ABI layout with no overrides.
    pub const DEFAULT: Self = Self {
        pack: None,
        min_align: None,
    };

    /// Creates a `@packed(n)` layout attribute.
    #[inline]
    #[must_use]
    pub const fn packed(n: u32) -> Self {
        Self {
            pack: Some(n),
            min_align: None,
        }
    }

    /// Creates an `@align(n)` layout attribute.
    #[inline]
    #[must_use]
    pub const fn aligned(n: u32) -> Self {
        Self {
            pack: None,
            min_align: Some(n),
        }
    }

    /// Creates a combined `@packed(pack)` + `@align(min_align)` attribute.
    #[inline]
    #[must_use]
    pub const fn packed_and_aligned(pack: u32, min_align: u32) -> Self {
        Self {
            pack: Some(pack),
            min_align: Some(min_align),
        }
    }
}

/// One field definition inside a C `struct` or `union`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CFieldDef {
    /// Field identifier.
    pub name: String,
    /// Field C type handle.
    pub ty: CTypeId,
    /// Optional fixed byte offset (`with at(n)`).
    pub explicit_offset: Option<u64>,
    /// Optional per-field minimum alignment (`_Alignas(n)`).
    pub explicit_align: Option<u32>,
    /// Optional bit-field width (`with bits(k)`).
    pub bit_width: Option<u8>,
    /// Explicit byte order (`with endian(#big|#little)`).
    pub endian: FieldEndian,
}

impl CFieldDef {
    /// Creates a plain naturally aligned native-endian field.
    #[must_use]
    pub fn new(name: impl Into<String>, ty: CTypeId) -> Self {
        Self {
            name: name.into(),
            ty,
            explicit_offset: None,
            explicit_align: None,
            bit_width: None,
            endian: FieldEndian::Native,
        }
    }

    /// Attaches an explicit byte offset (`with at(offset)`).
    #[must_use]
    pub const fn with_offset(mut self, offset: u64) -> Self {
        self.explicit_offset = Some(offset);
        self
    }

    /// Attaches an explicit per-field minimum alignment (`_Alignas(align)`).
    #[must_use]
    pub const fn with_align(mut self, align: u32) -> Self {
        self.explicit_align = Some(align);
        self
    }

    /// Attaches a bit-field width (`with bits(bits)`).
    #[must_use]
    pub const fn with_bits(mut self, bits: u8) -> Self {
        self.bit_width = Some(bits);
        self
    }

    /// Attaches an explicit wire/MMIO endianness (`with endian(...)`).
    #[must_use]
    pub const fn with_endian(mut self, endian: FieldEndian) -> Self {
        self.endian = endian;
        self
    }
}

/// C `struct` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CStructDef {
    /// Struct tag name.
    pub name: String,
    /// Ordered field declarations.
    pub fields: Vec<CFieldDef>,
    /// Optional `@packed` / `@align` overrides.
    pub attr: LayoutAttr,
}

/// Untagged C `union` declaration.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CUnionDef {
    /// Union tag name.
    pub name: String,
    /// Union member alternatives (all placed at byte offset `0`).
    pub fields: Vec<CFieldDef>,
    /// Optional `@packed` / `@align` overrides.
    pub attr: LayoutAttr,
}

/// Single named enumerator inside a [`CEnumDef`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CEnumVariant {
    /// Enumerator name.
    pub name: String,
    /// Explicit integer discriminant value.
    pub value: i128,
}

/// C `enum` with explicit integer representation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CEnumDef {
    /// Enum tag name.
    pub name: String,
    /// Underlying C integer primitive (e.g. `CPrim::I32`, `CPrim::U8`).
    pub repr: CPrim,
    /// Named enumerators.
    pub variants: Vec<CEnumVariant>,
}

/// Single arm of a C tagged union (`design/05-06 §2.2(3)`).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CTaggedVariant {
    /// Variant arm name.
    pub name: String,
    /// Explicit discriminant value stored in the `tag` field.
    pub tag: i128,
    /// Optional payload type (`None` for tag-only unit arms).
    pub payload: Option<CTypeId>,
}

/// Foreign tagged union lowered as `struct { <tag_repr> tag; union { ... } payload; }`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CTaggedUnionDef {
    /// Tagged union struct name.
    pub name: String,
    /// Discriminant integer primitive.
    pub tag_repr: CPrim,
    /// Ordered variant arms with unique discriminant tags.
    pub variants: Vec<CTaggedVariant>,
    /// Optional `@packed` / `@align` overrides.
    pub attr: LayoutAttr,
}

/// C function pointer signature `ret (*)(params...)`.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CFnPtrSig {
    /// Parameter C types.
    pub params: Vec<CTypeId>,
    /// Return C type (`CPrim::Void` allowed).
    pub ret: CTypeId,
    /// `true` for C variadic functions (`...`).
    pub variadic: bool,
}

/// Structural C ABI type node stored in [`CTypeArena`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum CType {
    /// Primitive scalar type.
    Prim(CPrim),
    /// Typed pointer (`T *` or `const T *`), optionally nullable.
    Pointer {
        /// Pointed-to C type (may be `Opaque` or `Void`).
        pointee: CTypeId,
        /// Whether pointer target is `const`.
        is_const: bool,
        /// Whether `NULL` is permitted (`Ptr(T) | #none`).
        nullable: bool,
    },
    /// Function pointer (`ret (*)(params...)`).
    FnPtr(CFnPtrSig),
    /// Fixed-length inline array `T[len]`.
    Array {
        /// Element C type.
        elem: CTypeId,
        /// Constant positive element count.
        len: u64,
    },
    /// C `enum` with explicit integer representation.
    Enum(CEnumDef),
    /// C `struct`.
    Struct(CStructDef),
    /// Untagged C `union`.
    Union(CUnionDef),
    /// Foreign tagged union (`struct { tag; union payload; }`).
    TaggedUnion(CTaggedUnionDef),
    /// Nominal opaque foreign handle (`@foreign struct Ring {}`), valid only behind pointers.
    Opaque {
        /// Opaque struct name.
        name: String,
    },
}

/// Flat owning arena storing [`CType`] nodes indexed by [`CTypeId`].
#[derive(Clone, Debug, Default)]
pub struct CTypeArena {
    types: Vec<CType>,
}

impl CTypeArena {
    /// Creates an empty C type arena.
    #[must_use]
    pub const fn new() -> Self {
        Self { types: Vec::new() }
    }

    /// Allocates a [`CType`] node and returns its [`CTypeId`].
    pub fn alloc(&mut self, ty: CType) -> CTypeId {
        let id = CTypeId(u32::try_from(self.types.len()).unwrap_or(u32::MAX));
        self.types.push(ty);
        id
    }

    /// Borrows the [`CType`] at `id`, if valid.
    #[inline]
    #[must_use]
    pub fn get(&self, id: CTypeId) -> Option<&CType> {
        self.types.get(id.index())
    }

    /// Total number of allocated types in the arena.
    #[inline]
    #[must_use]
    pub const fn len(&self) -> usize {
        self.types.len()
    }

    /// Returns `true` iff no types have been allocated.
    #[inline]
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.types.is_empty()
    }

    /// Convenience helper allocating a [`CPrim`].
    pub fn prim(&mut self, prim: CPrim) -> CTypeId {
        self.alloc(CType::Prim(prim))
    }

    /// Convenience helper allocating a pointer `T *` / `const T *`.
    pub fn ptr(&mut self, pointee: CTypeId, is_const: bool, nullable: bool) -> CTypeId {
        self.alloc(CType::Pointer {
            pointee,
            is_const,
            nullable,
        })
    }

    /// Convenience helper allocating a function pointer.
    pub fn fn_ptr(&mut self, params: Vec<CTypeId>, ret: CTypeId, variadic: bool) -> CTypeId {
        self.alloc(CType::FnPtr(CFnPtrSig {
            params,
            ret,
            variadic,
        }))
    }

    /// Convenience helper allocating a fixed array `T[len]`.
    pub fn array(&mut self, elem: CTypeId, len: u64) -> CTypeId {
        self.alloc(CType::Array { elem, len })
    }

    /// Convenience helper allocating a struct definition.
    pub fn c_struct(
        &mut self,
        name: impl Into<String>,
        fields: Vec<CFieldDef>,
        attr: LayoutAttr,
    ) -> CTypeId {
        self.alloc(CType::Struct(CStructDef {
            name: name.into(),
            fields,
            attr,
        }))
    }

    /// Convenience helper allocating an untagged union definition.
    pub fn c_union(
        &mut self,
        name: impl Into<String>,
        fields: Vec<CFieldDef>,
        attr: LayoutAttr,
    ) -> CTypeId {
        self.alloc(CType::Union(CUnionDef {
            name: name.into(),
            fields,
            attr,
        }))
    }

    /// Convenience helper allocating a tagged union definition.
    pub fn tagged_union(
        &mut self,
        name: impl Into<String>,
        tag_repr: CPrim,
        variants: Vec<CTaggedVariant>,
        attr: LayoutAttr,
    ) -> CTypeId {
        self.alloc(CType::TaggedUnion(CTaggedUnionDef {
            name: name.into(),
            tag_repr,
            variants,
            attr,
        }))
    }

    /// Convenience helper allocating an enum definition.
    pub fn c_enum(
        &mut self,
        name: impl Into<String>,
        repr: CPrim,
        variants: Vec<CEnumVariant>,
    ) -> CTypeId {
        self.alloc(CType::Enum(CEnumDef {
            name: name.into(),
            repr,
            variants,
        }))
    }

    /// Convenience helper allocating a nominal opaque struct handle.
    pub fn opaque(&mut self, name: impl Into<String>) -> CTypeId {
        self.alloc(CType::Opaque { name: name.into() })
    }
}
