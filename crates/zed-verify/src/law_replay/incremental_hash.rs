//! Exact α-invariant BLAKE3 Merkle hashing helpers for Tier-1 incremental
//! law replay, bit-for-bit identical to `zed_zir::alpha_hash_module`.

use std::collections::BTreeMap;

use zed_ds::Id;
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_num::Int;
use zed_zir::{
    AliasClass, ApplyTarget, ConstVal, CostHint, DomainSummary, EdgeFact, EmptyLevelPolicy,
    LineageTransform, Node, NodeId, NodeKind, NodeRemapInfo, PrimOp, Purity, RegionId, RegionKind,
    RemapMoveKind, ZirClassesMode, ZirEdgeInvertibility, ZirInjectivityCert, ZirModule, ZirRemapOp,
    ZirType, ZirWitnessDetail,
};

use super::index::ReplayIndex;

const TAG_MODULE: u8 = 0x10;
const TAG_REGION: u8 = 0x20;
const TAG_PARAM: u8 = 0x30;
const TAG_NODE: u8 = 0x40;
const TAG_OUTPUT: u8 = 0x50;
const TAG_NODE_REMAP: u8 = 0x68;

#[rustfmt::skip]
const PRIM_SIMPLE_TAGS: &[(PrimOp, u8)] = &[
    (PrimOp::Add, 0), (PrimOp::Sub, 1), (PrimOp::Mul, 2), (PrimOp::Div, 3), (PrimOp::Mod, 4), (PrimOp::Neg, 5), (PrimOp::Abs, 6), (PrimOp::Pow, 7), (PrimOp::Eq, 8), (PrimOp::Ne, 9), (PrimOp::Lt, 10), (PrimOp::Le, 11),
    (PrimOp::Gt, 12), (PrimOp::Ge, 13), (PrimOp::And, 14), (PrimOp::Or, 15), (PrimOp::Not, 16), (PrimOp::Xor, 17), (PrimOp::BitAnd, 18), (PrimOp::BitOr, 19), (PrimOp::BitXor, 20), (PrimOp::BitNot, 21), (PrimOp::Shl, 22), (PrimOp::Shr, 23),
    (PrimOp::TupleMake, 24), (PrimOp::ArrayMake, 26), (PrimOp::ArrayGet, 27), (PrimOp::ArrayLen, 28), (PrimOp::ArraySlice, 29), (PrimOp::AtomTag, 31), (PrimOp::AtomPayload, 32), (PrimOp::RecordMake, 34), (PrimOp::IsAnyAtom, 37), (PrimOp::ArrayPush, 38), (PrimOp::ArrayPop, 39), (PrimOp::ArraySet, 40),
    (PrimOp::ArrayConcat, 41), (PrimOp::MapMake, 42), (PrimOp::MapGet, 43), (PrimOp::MapSet, 44), (PrimOp::MapRemove, 45), (PrimOp::MapLen, 46), (PrimOp::MapContains, 47), (PrimOp::MapKeys, 48), (PrimOp::MapValues, 49), (PrimOp::SetMake, 50), (PrimOp::SetInsert, 51), (PrimOp::SetRemove, 52),
    (PrimOp::SetContains, 53), (PrimOp::SetLen, 54), (PrimOp::SetUnion, 55), (PrimOp::SetInter, 56), (PrimOp::SetDiff, 57), (PrimOp::BytesMake, 58), (PrimOp::BytesLen, 59), (PrimOp::BytesGet, 60), (PrimOp::BytesSlice, 61), (PrimOp::BytesConcat, 62), (PrimOp::RangeMake { inclusive: true }, 63), (PrimOp::RangeMake { inclusive: false }, 64),
    (PrimOp::RangeMakeOpen, 65), (PrimOp::RangeLen, 66), (PrimOp::RangeGet, 67), (PrimOp::RangeContains, 68), (PrimOp::RangeSlice, 69), (PrimOp::Reindex, 70), (PrimOp::Group, 71), (PrimOp::Discard, 72), (PrimOp::MapInverse, 73), (PrimOp::MapImage, 74), (PrimOp::Classes, 75), (PrimOp::SeqMake, 76),
    (PrimOp::SeqConcat, 77), (PrimOp::SeqSlice, 78), (PrimOp::SeqSliceByKey, 79), (PrimOp::SeqSort, 80), (PrimOp::SeqChunkBy, 81), (PrimOp::SeqRangeSummary, 82), (PrimOp::SeqOrderedValues, 83), (PrimOp::PrefixScan, 84), (PrimOp::Join3, 85), (PrimOp::JoinDiff, 86), (PrimOp::JoinNWay, 87),
];

pub(crate) fn is_order_sensitive(module: &ZirModule, nid: NodeId) -> bool {
    module.nodes.get(nid).is_some_and(|node| {
        matches!(node.kind, NodeKind::PortCall { .. } | NodeKind::Return)
            || module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
                module
                    .edge_fact(v)
                    .is_some_and(|f| f.purity == Purity::Impure)
            })
    })
}

pub(crate) fn combine_module_digest(module: &ZirModule, func_digests: &[Digest]) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_MODULE);
    let entry_d = module
        .entry
        .and_then(|fid| func_digests.get(fid.index()).copied());
    h.write_option(entry_d.as_ref(), |h, &d| h.write_digest(d));
    let mut entries: Vec<(bool, Digest)> = module
        .funcs
        .iter_enumerated()
        .filter_map(|(fid, f)| func_digests.get(fid.index()).map(|&d| (f.exported, d)))
        .collect();
    entries.sort_unstable();
    h.write_slice(&entries, |h, &(exp, d)| {
        h.write_bool(exp);
        h.write_digest(d);
    });
    h.finish()
}

pub(crate) fn hash_param_digest(
    depth: u32,
    param_idx: u32,
    fact: &EdgeFact,
    interner: &Interner,
) -> Option<Digest> {
    if matches!(fact.alias, AliasClass::Region(_)) {
        return None;
    }
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_PARAM);
    h.write_u32(depth);
    h.write_u32(param_idx);
    hash_edge_fact(&mut h, fact, interner)?;
    Some(h.finish())
}

pub(crate) fn hash_node_and_outputs(
    module: &ZirModule,
    idx: &ReplayIndex,
    nid: NodeId,
    value_digests: &[Option<Digest>],
    region_digests: &[Option<Digest>],
    interner: &Interner,
) -> Option<(Digest, Vec<Digest>)> {
    let node = *module.nodes.get(nid)?;
    let inputs = module.node_inputs(nid)?;
    let outputs = module.node_outputs(nid)?;
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_NODE);
    hash_node_kind(
        &mut h,
        module,
        node,
        value_digests,
        region_digests,
        interner,
    )?;
    if let Some(info) = idx.remap_of(module, nid) {
        hash_simple_remap(&mut h, info)?;
    }
    h.write_u64(inputs.len() as u64);
    for &inp in inputs {
        h.write_digest(value_digests.get(inp.index()).copied().flatten()?);
    }
    h.write_u64(outputs.len() as u64);
    for &out_vid in outputs {
        if idx.keypath_of(module, out_vid).is_some() {
            return None;
        }
        hash_edge_fact(&mut h, module.edge_fact(out_vid)?, interner)?;
    }
    let nd = h.finish();
    let mut out_digests = Vec::with_capacity(outputs.len());
    for (slot, &out_vid) in outputs.iter().enumerate() {
        let mut vh = Hasher::new(Domain::Zir);
        vh.write_tag(TAG_OUTPUT);
        vh.write_digest(nd);
        vh.write_u32(u32::try_from(slot).unwrap_or(u32::MAX));
        hash_edge_fact(&mut vh, module.edge_fact(out_vid)?, interner)?;
        out_digests.push(vh.finish());
    }
    Some((nd, out_digests))
}

pub(crate) fn finalize_region_digest(
    module: &ZirModule,
    rid: RegionId,
    value_digests: &[Option<Digest>],
    node_digests: &[Option<Digest>],
    effect_nodes: &[NodeId],
    unreached: &BTreeMap<Digest, u32>,
    interner: &Interner,
) -> Option<Digest> {
    let reg = module.regions.get(rid)?;
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_REGION);
    h.write_tag(match reg.kind {
        RegionKind::Function => 0,
        RegionKind::Lambda => 1,
        RegionKind::GammaBranch => 2,
        RegionKind::ThetaBody => 3,
        RegionKind::ElseBody => 4,
        RegionKind::ElseHandler => 5,
    });
    h.write_u64(reg.params.len() as u64);
    for &p in &reg.params {
        hash_edge_fact(&mut h, module.edge_fact(p)?, interner)?;
    }
    h.write_u64(reg.results.len() as u64);
    for &res in &reg.results {
        h.write_digest(value_digests.get(res.index()).copied().flatten()?);
    }
    let mut effect_ds = Vec::with_capacity(effect_nodes.len());
    for &enid in effect_nodes {
        effect_ds.push(node_digests.get(enid.index()).copied().flatten()?);
    }
    h.write_slice(&effect_ds, |h, &d| h.write_digest(d));
    let unreached_ds: Vec<Digest> = unreached
        .iter()
        .flat_map(|(&d, &c)| std::iter::repeat_n(d, c as usize))
        .collect();
    h.write_slice(&unreached_ds, |h, &d| h.write_digest(d));
    Some(h.finish())
}

fn hash_node_kind(
    h: &mut Hasher,
    module: &ZirModule,
    node: Node,
    value_digests: &[Option<Digest>],
    region_digests: &[Option<Digest>],
    interner: &Interner,
) -> Option<()> {
    let mut ok = true;
    match node.kind {
        NodeKind::Const(cid) => {
            let c = module.consts.get(cid)?;
            h.write_variant(0, |h| hash_const(h, c, interner));
        }
        NodeKind::Prim(op) => {
            h.write_variant(1, |h| ok = hash_prim_op(h, op, interner).is_some());
            if !ok {
                return None;
            }
        }
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => {
            let bd = region_digests.get(body.index()).copied().flatten()?;
            h.write_variant(2, |h| {
                h.write_digest(bd);
                h.write_u32(param_count);
                h.write_u32(result_count);
            });
        }
        NodeKind::Apply {
            target: ApplyTarget::Indirect,
        } => h.write_tag(5),
        NodeKind::Gamma { branches } => {
            let slice = module.gamma_branches(branches)?;
            h.write_tag(6);
            h.write_u64(slice.len() as u64);
            for &br in slice {
                h.write_digest(region_digests.get(br.index()).copied().flatten()?);
            }
        }
        NodeKind::Theta { body } => {
            let bd = region_digests.get(body.index()).copied().flatten()?;
            h.write_variant(7, |h| h.write_digest(bd));
        }
        NodeKind::LoadParam { index } => {
            let param_vid = *module
                .regions
                .get(node.region)?
                .params
                .get(index as usize)?;
            let pd = value_digests.get(param_vid.index()).copied().flatten()?;
            h.write_variant(10, |h| {
                h.write_u32(index);
                h.write_digest(pd);
            });
        }
        NodeKind::Return => h.write_tag(11),
        NodeKind::Apply {
            target: ApplyTarget::Direct(_),
        }
        | NodeKind::ElseHandle { .. }
        | NodeKind::PortCall { .. } => return None,
    }
    Some(())
}

fn hash_simple_remap(h: &mut Hasher, info: &NodeRemapInfo) -> Option<()> {
    h.write_tag(TAG_NODE_REMAP);
    match info.op {
        ZirRemapOp::Reindex {
            move_kind,
            has_val_fn,
        } => {
            h.write_tag(0);
            match move_kind {
                RemapMoveKind::Repack => h.write_tag(0),
                RemapMoveKind::Widen => h.write_tag(1),
                RemapMoveKind::Truncate { reduced } => {
                    h.write_tag(2);
                    h.write_bool(reduced);
                }
            }
            h.write_bool(has_val_fn);
        }
        ZirRemapOp::Group => h.write_tag(1),
        ZirRemapOp::Discard { top_down } => {
            h.write_tag(2);
            h.write_bool(top_down);
        }
        ZirRemapOp::Inverse => h.write_tag(3),
        ZirRemapOp::Image => h.write_tag(4),
        ZirRemapOp::Classes(mode) => {
            h.write_tag(5);
            h.write_tag(match mode {
                ZirClassesMode::PairSeq => 0,
                ZirClassesMode::PairSet => 1,
                ZirClassesMode::LinkMap => 2,
                ZirClassesMode::AdjMap => 3,
            });
        }
    }
    match &info.lineage {
        LineageTransform::Root => h.write_tag(0),
        LineageTransform::Preserve => h.write_tag(1),
        LineageTransform::Widen => h.write_tag(2),
        LineageTransform::Repack(perm) => {
            h.write_variant(3, |h| h.write_slice(perm, |h, &i| h.write_u32(i)));
        }
        LineageTransform::Truncate { kept_levels } => {
            h.write_variant(4, |h| h.write_u32(*kept_levels));
        }
        LineageTransform::GenStep => h.write_tag(5),
    }
    h.write_tag(usize::from(matches!(
        info.empty_level_policy,
        EmptyLevelPolicy::DropExplicit
    )) as u8);
    h.write_bool(info.may_collide);
    match &info.cert {
        None => h.write_tag(0),
        Some(cert) => hash_simple_cert(h, cert)?,
    }
    Some(())
}

fn hash_simple_cert(h: &mut Hasher, cert: &ZirInjectivityCert) -> Option<()> {
    if !cert.sub_witnesses.is_empty()
        || !matches!(
            cert.detail,
            ZirWitnessDetail::Identity | ZirWitnessDetail::MonotoneIntAffine { .. }
        )
    {
        return None;
    }
    h.write_tag(1);
    h.write_u32(cert.catalog_version);
    h.write_tag(cert.entry.number());
    h.write_tag(match cert.invertibility {
        ZirEdgeInvertibility::Bijective => 1,
        ZirEdgeInvertibility::Injective => 2,
        ZirEdgeInvertibility::FinitelyInvertible => 3,
        ZirEdgeInvertibility::Backlinked => 4,
    });
    h.write_bool(cert.requires_collision_atom);
    h.write_digest(cert.digest);
    match &cert.detail {
        ZirWitnessDetail::Identity => h.write_tag(1),
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => {
            h.write_tag(6);
            hash_int(h, slope);
            hash_int(h, offset);
        }
        _ => return None,
    }
    h.write_u64(0);
    Some(())
}

fn hash_prim_op(h: &mut Hasher, op: PrimOp, interner: &Interner) -> Option<()> {
    if let Some(&(_, tag)) = PRIM_SIMPLE_TAGS.iter().find(|&&(p, _)| p == op) {
        h.write_tag(tag);
        return Some(());
    }
    match op {
        PrimOp::TupleGet(i) => h.write_variant(25, |h| h.write_u32(i)),
        PrimOp::AtomWrap(s) => h.write_variant(30, |h| h.write_str(interner.resolve_or_empty(s))),
        PrimOp::AtomIs(s) => h.write_variant(33, |h| h.write_str(interner.resolve_or_empty(s))),
        PrimOp::RecordGet(s) => h.write_variant(35, |h| h.write_str(interner.resolve_or_empty(s))),
        PrimOp::RecordWith(s) => h.write_variant(36, |h| h.write_str(interner.resolve_or_empty(s))),
        _ => return None,
    }
    Some(())
}

fn hash_int(h: &mut Hasher, value: &Int) {
    if let Some(small) = value.to_i64() {
        let mut buf = small.to_le_bytes();
        let mut len = buf.len();
        if small >= 0 {
            while len > 1 && buf[len - 1] == 0 && (buf[len - 2] & 0x80) == 0 {
                len -= 1;
            }
        } else {
            while len > 1 && buf[len - 1] == 0xff && (buf[len - 2] & 0x80) != 0 {
                len -= 1;
            }
        }
        if small == 0 {
            buf[0] = 0;
            len = 1;
        }
        h.write_bytes(&buf[..len]);
    } else {
        let bytes = value.to_bigint().to_signed_bytes_le();
        h.write_bytes(&bytes);
    }
}

fn hash_const(h: &mut Hasher, val: &ConstVal, interner: &Interner) {
    match val {
        ConstVal::Unit => h.write_tag(0),
        ConstVal::Bool(b) => h.write_variant(1, |h| h.write_bool(*b)),
        ConstVal::Int(i) => h.write_variant(2, |h| hash_int(h, i)),
        ConstVal::Rat(r) => h.write_variant(3, |h| {
            hash_int(h, r.num_ref());
            hash_int(h, r.den_ref());
        }),
        ConstVal::F64(f) => h.write_variant(4, |h| h.write_u64(f.to_bits())),
        ConstVal::F32(f) => h.write_variant(5, |h| h.write_u32(f.to_bits())),
        ConstVal::Str(s) => h.write_variant(6, |h| h.write_str(s)),
        ConstVal::Bytes(b) => h.write_variant(7, |h| h.write_bytes(b)),
        ConstVal::Atom(sym) => h.write_variant(8, |h| h.write_str(interner.resolve_or_empty(*sym))),
    }
}

fn hash_type(h: &mut Hasher, root: &ZirType, interner: &Interner) {
    let mut stack = vec![root];
    while let Some(ty) = stack.pop() {
        match ty {
            ZirType::Unknown => h.write_tag(0),
            ZirType::Unit => h.write_tag(1),
            ZirType::Bool => h.write_tag(2),
            ZirType::Int => h.write_tag(3),
            ZirType::Rat => h.write_tag(4),
            ZirType::F64 => h.write_tag(5),
            ZirType::F32 => h.write_tag(6),
            ZirType::Str => h.write_tag(7),
            ZirType::Bytes => h.write_tag(8),
            ZirType::Atom(opt) => h.write_variant(9, |h| {
                h.write_option(opt.as_ref(), |h, &s| {
                    h.write_str(interner.resolve_or_empty(s));
                });
            }),
            ZirType::State(sym) => {
                h.write_variant(10, |h| h.write_str(interner.resolve_or_empty(*sym)));
            }
            ZirType::Tuple(elems) => {
                h.write_tag(11);
                h.write_u64(elems.len() as u64);
                elems.iter().rev().for_each(|e| stack.push(e));
            }
            ZirType::Array(e) | ZirType::Set(e) | ZirType::Range(e) => {
                h.write_tag(match ty {
                    ZirType::Array(_) => 12,
                    ZirType::Set(_) => 17,
                    _ => 18,
                });
                stack.push(e);
            }
            ZirType::Function { params, results } => {
                h.write_tag(13);
                h.write_u64(params.len() as u64);
                h.write_u64(results.len() as u64);
                results.iter().rev().for_each(|r| stack.push(r));
                params.iter().rev().for_each(|p| stack.push(p));
            }
            ZirType::Union(alts) => {
                h.write_tag(14);
                h.write_u64(alts.len() as u64);
                alts.iter().rev().for_each(|a| stack.push(a));
            }
            ZirType::Record(fields) => {
                h.write_tag(15);
                h.write_u64(fields.len() as u64);
                let mut ordered: Vec<(&str, &ZirType)> = fields
                    .iter()
                    .map(|(n, f)| (interner.resolve_or_empty(*n), f))
                    .collect();
                ordered.sort_by(|a, b| a.0.cmp(b.0));
                ordered.iter().for_each(|(n, _)| h.write_str(n));
                ordered.into_iter().rev().for_each(|(_, f)| stack.push(f));
            }
            ZirType::Map(k, v) => {
                h.write_tag(16);
                stack.push(v);
                stack.push(k);
            }
        }
    }
}

fn hash_edge_fact(h: &mut Hasher, fact: &EdgeFact, interner: &Interner) -> Option<()> {
    hash_type(h, &fact.ty, interner);
    h.write_option(fact.domain.as_ref(), hash_domain);
    match fact.alias {
        AliasClass::Unknown => h.write_tag(0),
        AliasClass::Unique => h.write_tag(1),
        AliasClass::Shared => h.write_tag(2),
        AliasClass::Borrowed => h.write_tag(3),
        AliasClass::Region(_) => return None,
    }
    h.write_tag(match fact.purity {
        Purity::Pure => 0,
        Purity::ReadOnly => 1,
        Purity::Impure => 2,
    });
    match fact.cost {
        CostHint::Unknown => h.write_tag(0),
        CostHint::Constant(c) => h.write_variant(1, |h| h.write_u64(c)),
        CostHint::Linear => h.write_tag(2),
        CostHint::LinearLog => h.write_tag(3),
        CostHint::Bounded { work, alloc_bytes } => {
            h.write_variant(4, |h| {
                h.write_u64(work);
                h.write_u64(alloc_bytes);
            });
        }
    }
    h.write_option(fact.fact_addr.as_ref(), |h, addr| h.write_digest(addr.0));
    Some(())
}

fn hash_domain(h: &mut Hasher, dom: &DomainSummary) {
    h.write_bool(dom.is_bottom);
    h.write_option(dom.interval.as_ref(), |h, iv| {
        h.write_option(iv.lo.as_ref(), hash_int);
        h.write_option(iv.hi.as_ref(), hash_int);
    });
    h.write_option(dom.congruence.as_ref(), |h, c| {
        hash_int(h, &c.rem);
        hash_int(h, &c.modulus);
    });
    h.write_option(dom.finite_set.as_ref(), |h, s| h.write_slice(s, hash_int));
}
