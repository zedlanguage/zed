//! Constant literals, primitive arity rules, and compact ID-list helpers for ZIR.

#![forbid(unsafe_code)]

use zed_ds::{DenseMap, Id};
use zed_intern::SymId;
use zed_num::{CanonF32, CanonF64, Int, Rat};

use crate::ir::{FuncId, ZirModule};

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

pub(crate) fn mix_intrinsics_and_memoized_digest(
    mut base: zed_hash::Digest,
    module: &ZirModule,
    func_digests: &DenseMap<FuncId, zed_hash::Digest>,
) -> zed_hash::Digest {
    if !(module.intrinsics.is_empty()
        && module.cryptosafe_funcs.is_empty()
        && module.cpu_tiers.is_empty()
        && module.tier_variants.is_empty())
    {
        let mut h = zed_hash::Hasher::new(zed_hash::Domain::Zir);
        h.write_tag(0xA7);
        h.write_digest(base);
        write_sorted_digests(
            &mut h,
            module.intrinsics.iter().map(|tag| {
                let mut eh = zed_hash::Hasher::new(zed_hash::Domain::Zir);
                eh.write_tag(0x5B);
                let fd = func_digests.get(tag.func).copied();
                eh.write_option(fd.as_ref(), |eh, &d| eh.write_digest(d));
                eh.write_u32(u32::from(tag.id.to_u16()));
                eh.finish()
            }),
        );
        let mut cs: Vec<Option<zed_hash::Digest>> = module
            .cryptosafe_funcs
            .iter()
            .map(|&fid| func_digests.get(fid).copied())
            .collect();
        cs.sort_unstable();
        h.write_u64(cs.len() as u64);
        for d in cs {
            h.write_option(d.as_ref(), |h, &dig| h.write_digest(dig));
        }
        h.write_u64(module.cpu_tiers.len() as u64);
        for tier in &module.cpu_tiers {
            h.write_tag(tier.arch.tag());
            h.write_str(&tier.name);
            h.write_u64(tier.req_mask);
            h.write_u32(u32::from(tier.vector_width_bits));
            h.write_bool(tier.ct_dit_active);
        }
        write_sorted_digests(
            &mut h,
            module.tier_variants.iter().map(|tv| {
                let mut eh = zed_hash::Hasher::new(zed_hash::Domain::Zir);
                eh.write_tag(0x5C);
                let bd = func_digests.get(tv.base_func).copied();
                let vd = func_digests.get(tv.variant_func).copied();
                eh.write_option(bd.as_ref(), |eh, &d| eh.write_digest(d));
                eh.write_u32(u32::from(tv.tier_idx));
                eh.write_option(vd.as_ref(), |eh, &d| eh.write_digest(d));
                eh.finish()
            }),
        );
        base = h.finish();
    }
    mix_memoized_digest(base, &module.memoized_funcs, func_digests)
}

fn write_sorted_digests(h: &mut zed_hash::Hasher, iter: impl Iterator<Item = zed_hash::Digest>) {
    let mut entries: Vec<zed_hash::Digest> = iter.collect();
    entries.sort_unstable();
    h.write_u64(entries.len() as u64);
    for d in entries {
        h.write_digest(d);
    }
}

pub(crate) fn mix_memoized_digest(
    base: zed_hash::Digest,
    funcs: &[FuncId],
    func_digests: &DenseMap<FuncId, zed_hash::Digest>,
) -> zed_hash::Digest {
    if funcs.is_empty() {
        return base;
    }
    let mut entries: Vec<Option<zed_hash::Digest>> = funcs
        .iter()
        .map(|&fid| func_digests.get(fid).copied())
        .collect();
    entries.sort_unstable();
    let mut h = zed_hash::Hasher::new(zed_hash::Domain::Zir);
    h.write_tag(0xA8);
    h.write_digest(base);
    h.write_u64(entries.len() as u64);
    for d in entries {
        h.write_option(d.as_ref(), |h, &dig| h.write_digest(dig));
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
