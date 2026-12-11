//! Constant literals, primitive arity rules, and compact ID-list helpers for ZIR.

#![forbid(unsafe_code)]

use zed_ds::Id;
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use crate::ir::FuncId;

/// Constant literal payload pooled in [`crate::ZirModule::consts`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstVal {
    /// Unit literal `()`.
    Unit,
    /// Boolean literal.
    Bool(bool),
    /// Exact arbitrary-precision integer literal.
    Int(Int),
    /// Exact canonical rational literal.
    Rat(Rat),
    /// Canonical IEEE 754 `f64` literal.
    F64(CanonF64),
    /// Canonical IEEE 754 `f32` literal.
    F32(CanonF32),
    /// UTF-8 string literal (`Utf8String`).
    Str(String),
    /// Raw byte sequence literal (`Bytes`).
    Bytes(Vec<u8>),
    /// Interned atom literal (`#name`).
    Atom(SymId),
}

/// Input arity specification for a [`crate::PrimOp`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PrimArity {
    /// Exact required number of inputs.
    Exact(usize),
    /// Minimum required number of inputs (variadic).
    AtLeast(usize),
}

impl PrimArity {
    /// Returns `true` when `got` satisfies this arity requirement.
    #[must_use]
    pub const fn matches(self, got: usize) -> bool {
        match self {
            Self::Exact(n) => got == n,
            Self::AtLeast(min) => got >= min,
        }
    }

    /// Returns the nominal expected input count for diagnostics.
    #[must_use]
    pub const fn expected_count(self) -> usize {
        match self {
            Self::Exact(n) | Self::AtLeast(n) => n,
        }
    }
}

pub(crate) fn mix_memoized_digest(base: zed_hash::Digest, funcs: &[FuncId]) -> zed_hash::Digest {
    if funcs.is_empty() {
        return base;
    }
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Zir);
    h.write_tag(0xA8);
    h.write_digest(base);
    h.write_u64(funcs.len() as u64);
    for &fid in funcs {
        h.write_u32(fid.0);
    }
    h.finish()
}

pub(crate) fn remap_func_id_list(
    src: &[FuncId],
    func_remap: &[Option<FuncId>],
    dst: &mut Vec<FuncId>,
) {
    for &fid in src {
        if let Some(new_fid) = func_remap.get(fid.index()).copied().flatten() {
            dst.push(new_fid);
        }
    }
}
