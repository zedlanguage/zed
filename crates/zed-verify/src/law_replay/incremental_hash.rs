//! Exact α-invariant BLAKE3 Merkle hashing helpers for Tier-1 incremental
//! law replay, bit-for-bit identical to `zed_zir::alpha_hash_module`.

use std::collections::BTreeMap;

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{
    FuncDigestTrie, combine_module_digest_with_trie, hash_const,
    hash_edge_fact as zir_hash_edge_fact, hash_int, hash_prim_op, hash_region_kind,
};
use zed_zir::{
    AliasClass, ApplyTarget, EdgeFact, EmptyLevelPolicy, LineageTransform, Node, NodeId, NodeKind,
    NodeRemapInfo, Purity, RegionId, RemapMoveKind, ZirClassesMode, ZirEdgeInvertibility,
    ZirInjectivityCert, ZirModule, ZirRemapOp, ZirWitnessDetail,
};

use super::index::ReplayIndex;

const TAG_REGION: u8 = 0x20;
const TAG_PARAM: u8 = 0x30;
const TAG_NODE: u8 = 0x40;
const TAG_OUTPUT: u8 = 0x50;
const TAG_NODE_REMAP: u8 = 0x68;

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

pub(crate) fn module_digest_from_trie(
    module: &ZirModule,
    func_digests: &[Digest],
    trie: &FuncDigestTrie,
) -> Digest {
    let entry_d = module
        .entry
        .and_then(|fid| func_digests.get(fid.index()).copied());
    combine_module_digest_with_trie(entry_d, trie.root_digest())
}

pub(crate) fn hash_param_digest(
    depth: u32,
    param_idx: u32,
    fact: &EdgeFact,
    interner: &Interner,
) -> Option<Digest> {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_PARAM);
    h.write_u32(depth);
    h.write_u32(param_idx);
    hash_edge_fact_no_region(&mut h, fact, interner)?;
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
    let mut out_facts = Vec::with_capacity(outputs.len());
    for &out_vid in outputs {
        if idx.keypath_of(module, out_vid).is_some() {
            return None;
        }
        let fact = module.edge_fact(out_vid)?;
        hash_edge_fact_no_region(&mut h, fact, interner)?;
        out_facts.push(fact);
    }
    let nd = h.finish();
    let mut out_digests = Vec::with_capacity(outputs.len());
    let empty_depths = DenseMap::new();
    for (slot, fact) in out_facts.into_iter().enumerate() {
        let mut vh = Hasher::new(Domain::Zir);
        vh.write_tag(TAG_OUTPUT);
        vh.write_digest(nd);
        vh.write_u32(u32::try_from(slot).unwrap_or(u32::MAX));
        zir_hash_edge_fact(&mut vh, fact, interner, &empty_depths);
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
    hash_region_kind(&mut h, reg.kind);
    h.write_u64(reg.params.len() as u64);
    for &p in &reg.params {
        hash_edge_fact_no_region(&mut h, module.edge_fact(p)?, interner)?;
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
    match node.kind {
        NodeKind::Const(cid) => {
            let c = module.consts.get(cid)?;
            h.write_variant(0, |h| hash_const(h, c, interner));
        }
        NodeKind::Prim(op) => {
            h.write_variant(1, |h| hash_prim_op(h, op, interner));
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
        | NodeKind::ParBool { .. }
        | NodeKind::ParFork { .. }
        | NodeKind::DagSchedule { .. }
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
    if !cert.sub_witnesses.is_empty() {
        return None;
    }
    let affine = match &cert.detail {
        ZirWitnessDetail::Identity => None,
        ZirWitnessDetail::MonotoneIntAffine { slope, offset } => Some((slope, offset)),
        _ => return None,
    };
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
    if let Some((slope, offset)) = affine {
        h.write_tag(6);
        hash_int(h, slope);
        hash_int(h, offset);
    } else {
        h.write_tag(1);
    }
    h.write_u64(0);
    Some(())
}

fn hash_edge_fact_no_region(h: &mut Hasher, fact: &EdgeFact, interner: &Interner) -> Option<()> {
    if matches!(fact.alias, AliasClass::Region(_)) {
        return None;
    }
    zir_hash_edge_fact(h, fact, interner, &DenseMap::new());
    Some(())
}
