//! Constant-map key extraction (scalars and nested constant tuples) and
//! `MapMake` / `MapInverse` entry decoding for [`crate::const_map_lower`].

#![forbid(unsafe_code)]

use zed_hash::{FastHashMap, FastHashSet};
use zed_intern::SymId;
use zed_num::Int;
use zed_zir::{ConstId, ConstVal, NodeId, NodeKind, PrimOp, ValueId, ValueOrigin, ZirModule};

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub(crate) enum ConstKey {
    Int(Int),
    Bool(bool),
    Atom(SymId),
    Str(String),
    Tuple(Vec<Self>),
}

impl ConstKey {
    pub(crate) fn from_const_val(val: &ConstVal) -> Option<Self> {
        match val {
            ConstVal::Int(n) => Some(Self::Int(n.clone())),
            ConstVal::Bool(b) => Some(Self::Bool(*b)),
            ConstVal::Atom(sym) => Some(Self::Atom(*sym)),
            ConstVal::Str(s) => Some(Self::Str(s.clone())),
            _ => None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct ConstMapEntry {
    pub(crate) key: ConstKey,
    pub(crate) key_cid: Option<ConstId>,
    pub(crate) val_cid: ConstId,
}

pub(crate) type ConstMapEntries = Vec<ConstMapEntry>;

pub(crate) fn value_const_id(module: &ZirModule, vid: ValueId) -> Option<ConstId> {
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Const(cid) => Some(cid),
        _ => None,
    }
}

fn value_const_key_bounded(
    module: &ZirModule,
    vid: ValueId,
    depth: u8,
) -> Option<(ConstKey, Option<ConstId>)> {
    if depth == 0 {
        return None;
    }
    let ValueOrigin::NodeOutput { node, index: 0 } = module.values.get(vid)?.origin else {
        return None;
    };
    match module.nodes.get(node)?.kind {
        NodeKind::Const(cid) => Some((
            ConstKey::from_const_val(module.consts.get(cid)?)?,
            Some(cid),
        )),
        NodeKind::Prim(PrimOp::TupleMake) => {
            let mut elems = Vec::new();
            for &inp in module.node_inputs(node)? {
                elems.push(value_const_key_bounded(module, inp, depth - 1)?.0);
            }
            Some((ConstKey::Tuple(elems), None))
        }
        _ => None,
    }
}

pub(crate) fn value_const_key(
    module: &ZirModule,
    vid: ValueId,
) -> Option<(ConstKey, Option<ConstId>)> {
    value_const_key_bounded(module, vid, 8)
}

pub(crate) fn extract_map_make_entries(module: &ZirModule, nid: NodeId) -> Option<ConstMapEntries> {
    if module.nodes.get(nid)?.kind != NodeKind::Prim(PrimOp::MapMake) {
        return None;
    }
    let inputs = module.node_inputs(nid)?;
    if !inputs.len().is_multiple_of(2) {
        return None;
    }
    let cap = inputs.len() / 2;
    let mut entries: ConstMapEntries = Vec::with_capacity(cap);
    let mut seen: FastHashMap<ConstKey, usize> =
        FastHashMap::with_capacity_and_hasher(cap, Default::default());
    for pair in inputs.as_chunks::<2>().0 {
        let (key, key_cid) = value_const_key(module, pair[0])?;
        let val_cid = value_const_id(module, pair[1])?;
        if let Some(&idx) = seen.get(&key) {
            entries[idx].key_cid = key_cid;
            entries[idx].val_cid = val_cid;
        } else {
            seen.insert(key.clone(), entries.len());
            entries.push(ConstMapEntry {
                key,
                key_cid,
                val_cid,
            });
        }
    }
    Some(entries)
}

/// Inverts `(k, v) -> (v, k)` on a constant map, returning `None` if any value
/// is unsupported or duplicated (preserving runtime `#collision` semantics).
pub(crate) fn invert_const_entries(
    module: &ZirModule,
    entries: &[ConstMapEntry],
) -> Option<ConstMapEntries> {
    let mut out = Vec::with_capacity(entries.len());
    let mut seen: FastHashSet<ConstKey> =
        FastHashSet::with_capacity_and_hasher(entries.len(), Default::default());
    for e in entries {
        let inv_key = ConstKey::from_const_val(module.consts.get(e.val_cid)?)?;
        if !seen.insert(inv_key.clone()) {
            return None;
        }
        let key_cid = e.key_cid?;
        out.push(ConstMapEntry {
            key: inv_key,
            key_cid: Some(e.val_cid),
            val_cid: key_cid,
        });
    }
    Some(out)
}
