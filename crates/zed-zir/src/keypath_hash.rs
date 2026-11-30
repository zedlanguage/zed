//! α-invariant BLAKE3 hashing, validation, and diagnostic formatting helpers for ZIR keypaths.

use std::fmt::Write as _;

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Hasher};
use zed_intern::Interner;

use crate::error::ZirError;
use crate::hash_facts::hash_const;
use crate::ir::{ConstVal, ValueId, ValueOrigin, ZirModule};
use crate::keypath::{KeyStep, LineageTransform, ValueKeyPath};

const TAG_VALUE_KEYPATH: u8 = 0x60;

/// Builds a `ValueId -> index` lookup table over `module.keypaths`.
///
/// Allocates zero heap memory when `module.keypaths` is empty.
pub(crate) fn build_keypath_index(module: &ZirModule) -> DenseMap<ValueId, usize> {
    if module.keypaths.is_empty() {
        return DenseMap::new();
    }
    let mut index = DenseMap::with_capacity(module.values.len());
    for (idx, kp) in module.keypaths.iter().enumerate() {
        index.insert(kp.value, idx);
    }
    index
}

/// Invokes `f` on every SSA value referenced by `kp` (`source` and `DynamicKey` steps).
pub(crate) fn for_each_keypath_dep(kp: &ValueKeyPath, mut f: impl FnMut(ValueId)) {
    if let Some(src) = kp.source {
        f(src);
    }
    for step in kp.keypath.as_slice() {
        if let Some(dep) = step.dynamic_value() {
            f(dep);
        }
    }
}

/// Invokes `f` on every keypath dependency attached to any value in `outputs`.
pub(crate) fn for_each_outputs_keypath_dep(
    module: &ZirModule,
    keypath_index: &DenseMap<ValueId, usize>,
    outputs: &[ValueId],
    mut f: impl FnMut(ValueId),
) {
    if keypath_index.is_empty() {
        return;
    }
    for &out_vid in outputs {
        if let Some(&idx) = keypath_index.get(out_vid)
            && let Some(kp) = module.keypaths.get(idx)
        {
            for_each_keypath_dep(kp, &mut f);
        }
    }
}

/// Validates local bounds, self-reference, root-source, and bijection invariants on one entry.
pub(crate) fn validate_keypath_entry(
    kp: &ValueKeyPath,
    value_count: usize,
) -> Result<(), ZirError> {
    if kp.value.index() >= value_count {
        return Err(ZirError::ValueOutOfBounds {
            value: kp.value,
            count: value_count,
        });
    }
    if let Some(src) = kp.source {
        if src.index() >= value_count {
            return Err(ZirError::ValueOutOfBounds {
                value: src,
                count: value_count,
            });
        }
        if src == kp.value {
            return Err(ZirError::InvalidKeyPath {
                value: kp.value,
                reason: "keypath source cannot reference itself",
            });
        }
    }
    if matches!(kp.transform, LineageTransform::Root) && kp.source.is_some() {
        return Err(ZirError::InvalidKeyPath {
            value: kp.value,
            reason: "root keypath transform cannot carry an upstream source",
        });
    }
    if let LineageTransform::Repack(perm) = &kp.transform
        && !LineageTransform::is_valid_bijection(perm)
    {
        return Err(ZirError::InvalidKeyPath {
            value: kp.value,
            reason: "repack permutation is not a valid bijection",
        });
    }
    for step in kp.keypath.as_slice() {
        if let Some(dep) = step.dynamic_value() {
            if dep.index() >= value_count {
                return Err(ZirError::ValueOutOfBounds {
                    value: dep,
                    count: value_count,
                });
            }
            if dep == kp.value {
                return Err(ZirError::InvalidKeyPath {
                    value: kp.value,
                    reason: "dynamic keypath step cannot reference itself",
                });
            }
        }
    }
    Ok(())
}

/// Hashes a [`KeyStep`], delegating [`KeyStep::DynamicKey`] to `on_dynamic`.
pub(crate) fn hash_key_step<E>(
    h: &mut Hasher,
    step: &KeyStep,
    interner: &Interner,
    mut on_dynamic: impl FnMut(&mut Hasher, ValueId) -> Result<(), E>,
) -> Result<(), E> {
    match step {
        KeyStep::ConstKey(val) => h.write_variant(0, |h| hash_const(h, val, interner)),
        KeyStep::DynamicKey(vid) => on_dynamic(h, *vid)?,
        KeyStep::Rank(rank) => h.write_variant(2, |h| h.write_u64(*rank)),
        KeyStep::Gen(step_idx) => h.write_variant(3, |h| h.write_i64(*step_idx)),
        KeyStep::Wave { epoch, coords } => h.write_variant(4, |h| {
            h.write_u64(*epoch);
            h.write_slice(coords, |h, &c| h.write_u64(c));
        }),
        KeyStep::Field(sym) => {
            h.write_variant(5, |h| h.write_str(interner.resolve_or_empty(*sym)));
        }
        KeyStep::SiteRank(rank) => h.write_variant(6, |h| h.write_u32(*rank)),
        KeyStep::SeqKey(idx) => h.write_variant(7, |h| h.write_u64(*idx)),
    }
    Ok(())
}

/// Hashes a [`ValueKeyPath`] α-invariantly using memoized `value_digests` and interned UTF-8.
///
/// Excludes `kp.origin` (`label` and `span`) so diagnostic metadata never perturbs hashes.
pub(crate) fn hash_value_keypath(
    h: &mut Hasher,
    module: &ZirModule,
    kp: &ValueKeyPath,
    value_digests: &DenseMap<ValueId, Digest>,
    interner: &Interner,
) -> Result<(), ZirError> {
    h.write_tag(TAG_VALUE_KEYPATH);
    hash_transform(h, &kp.transform);
    match kp.source {
        None => h.write_tag(0),
        Some(src) => {
            let src_digest = lookup_dep_digest(module, value_digests, kp.value, src)?;
            h.write_variant(1, |h| h.write_digest(src_digest));
        }
    }
    let steps = kp.keypath.as_slice();
    h.write_u64(steps.len() as u64);
    for step in steps {
        hash_key_step(h, step, interner, |h, vid| {
            let dep_digest = lookup_dep_digest(module, value_digests, kp.value, vid)?;
            h.write_variant(1, |h| h.write_digest(dep_digest));
            Ok(())
        })?;
    }
    Ok(())
}

pub(crate) fn hash_transform(h: &mut Hasher, transform: &LineageTransform) {
    match transform {
        LineageTransform::Root => h.write_tag(0),
        LineageTransform::Preserve => h.write_tag(1),
        LineageTransform::Widen => h.write_tag(2),
        LineageTransform::Repack(perm) => {
            h.write_variant(3, |h| h.write_slice(perm, |h, &idx| h.write_u32(idx)));
        }
        LineageTransform::Truncate { kept_levels } => {
            h.write_variant(4, |h| h.write_u32(*kept_levels));
        }
        LineageTransform::GenStep => h.write_tag(5),
    }
}

fn lookup_dep_digest(
    module: &ZirModule,
    value_digests: &DenseMap<ValueId, Digest>,
    owner: ValueId,
    dep: ValueId,
) -> Result<Digest, ZirError> {
    if let Some(&d) = value_digests.get(dep) {
        return Ok(d);
    }
    let owner_def = module.values.get(owner).ok_or(ZirError::ValueOutOfBounds {
        value: owner,
        count: module.values.len(),
    })?;
    let dep_def = module.values.get(dep).ok_or(ZirError::ValueOutOfBounds {
        value: dep,
        count: module.values.len(),
    })?;
    let use_node = match owner_def.origin {
        ValueOrigin::NodeOutput { node, .. } => Some(node),
        ValueOrigin::RegionParam { .. } => None,
    };
    Err(ZirError::ScopeViolation {
        value: dep,
        def_region: dep_def.region,
        use_region: owner_def.region,
        use_node,
    })
}

/// Formats a [`ConstVal`] for human-readable keypath diagnostic display.
pub(crate) fn write_const_diag(out: &mut String, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => out.push_str("()"),
        ConstVal::Bool(b) => {
            let _ = write!(out, "{b}");
        }
        ConstVal::Int(i) => {
            let _ = write!(out, "{i}");
        }
        ConstVal::Rat(r) => {
            let _ = write!(out, "{}/{}", r.num_ref(), r.den_ref());
        }
        ConstVal::F64(f) => {
            let _ = write!(out, "{}", f.get());
        }
        ConstVal::F32(f) => {
            let _ = write!(out, "{}f32", f.get());
        }
        ConstVal::Str(s) => {
            let _ = write!(out, "{s:?}");
        }
        ConstVal::Bytes(b) => {
            out.push_str("#x");
            for byte in b {
                let _ = write!(out, "{byte:02x}");
            }
        }
        ConstVal::Atom(sym) => {
            out.push('#');
            out.push_str(interner.resolve_or_empty(*sym));
        }
    }
}
