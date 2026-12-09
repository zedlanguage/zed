//! Iterative `O(V + E)` α-invariant BLAKE3 content addressing for [`ZirModule`].
//!
//! Uses `zed_hash::Hasher::new(Domain::Zir)` with de Bruijn region-depth binder
//! coordinates and `DenseMap<RegionId, Digest>` + `DenseMap<ValueId, Digest>`
//! memoization so shared diamond DAGs, deep region trees, and large multi-function
//! modules hash strictly in `O(V + E)` time and memory without ever depending on
//! binder `SymId`s, arena ID numbering, or the order of independent pure defs.

pub(crate) mod captures;
/// Canonical `O(log F)` order-independent prefix Merkle multiset trie for module function digests.
pub mod merkle;
mod scc;
mod scc_canon;
mod scc_fast;
mod scc_part;

pub use crate::hash_facts::{
    hash_const, hash_edge_fact, hash_int, hash_prim_op, hash_region_kind, hash_type,
};
pub use merkle::FuncDigestTrie;

use zed_ds::{DenseMap, DiGraph, DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;

use crate::ddg_hash::mix_ddg_and_attached_plans_digest;
use crate::error::ZirError;
use crate::facts::{EdgeFact, Purity};
use crate::hash::captures::find_detached_root_region;
use crate::hash_region::RegionHasher;
use crate::ir::{ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ValueDef, ValueId, ZirModule};
use crate::remap::ZirInjectivityCert;
use crate::remap_hash::hash_cert_canonical;
use crate::validate::for_each_child_region;

const TAG_MODULE: u8 = 0x10;
const TAG_SCC_GROUP: u8 = 0x11;
const TAG_SCC_MEMBER: u8 = 0x12;

/// Combines an optional entry function digest and a canonical [`FuncDigestTrie`]
/// root digest into the α-invariant BLAKE3-256 [`ZirModule`] digest.
#[must_use]
pub fn combine_module_digest_with_trie(entry_digest: Option<Digest>, trie_root: Digest) -> Digest {
    let mut h = Hasher::new(Domain::Zir);
    h.write_tag(TAG_MODULE);
    h.write_option(entry_digest.as_ref(), |h, &d| h.write_digest(d));
    h.write_digest(trie_root);
    h.finish()
}

/// Computes the α-invariant BLAKE3-256 content address of an entire [`ZirModule`].
///
/// Independent of binder names, `SymId` integers, arena ID numbering, and the
/// order of independent pure nodes or top-level functions.
pub fn alpha_hash_module(module: &ZirModule, interner: &Interner) -> Result<Digest, ZirError> {
    alpha_hash_module_with_funcs(module, interner).map(|(digest, _)| digest)
}

/// Computes both the α-invariant BLAKE3-256 module digest and every per-function
/// digest (`DenseMap<FuncId, Digest>`) in a single `O(V + E)` pass.
pub fn alpha_hash_module_with_funcs(
    module: &ZirModule,
    interner: &Interner,
) -> Result<(Digest, DenseMap<FuncId, Digest>), ZirError> {
    let (func_digests, hasher) = compute_all_func_digests_with_hasher(module, interner)?;
    let entry_digest = match module.entry {
        Some(fid) => {
            let d = func_digests
                .get(fid)
                .copied()
                .ok_or(ZirError::FuncOutOfBounds {
                    func: fid,
                    count: module.funcs.len(),
                })?;
            Some(d)
        }
        None => None,
    };
    let mut entries: Vec<(bool, Digest)> = Vec::with_capacity(module.funcs.len());
    for (fid, func) in module.funcs.iter_enumerated() {
        let d = func_digests
            .get(fid)
            .copied()
            .ok_or(ZirError::FuncOutOfBounds {
                func: fid,
                count: module.funcs.len(),
            })?;
        entries.push((func.exported, d));
    }
    let trie = FuncDigestTrie::from_entries(entries);
    let base = combine_module_digest_with_trie(entry_digest, trie.root_digest());
    let value_digests = hasher.into_value_digests();
    let digest =
        mix_ddg_and_attached_plans_digest(base, module, interner, &value_digests, &func_digests);
    Ok((digest, func_digests))
}

/// Computes the α-invariant BLAKE3-256 content address of a single [`FuncId`].
///
/// Costs `O(V + E)` of the whole module per call; to hash many functions of one
/// module use [`alpha_hash_funcs`] once.
pub fn alpha_hash_func(
    module: &ZirModule,
    func: FuncId,
    interner: &Interner,
) -> Result<Digest, ZirError> {
    let func_digests = compute_all_func_digests(module, interner)?;
    func_digests
        .get(func)
        .copied()
        .ok_or(ZirError::FuncOutOfBounds {
            func,
            count: module.funcs.len(),
        })
}

/// Computes the α-invariant BLAKE3-256 content address of every function of
/// `module` in one `O(V + E)` pass, indexed by [`FuncId`].
pub fn alpha_hash_funcs(
    module: &ZirModule,
    interner: &Interner,
) -> Result<DenseMap<FuncId, Digest>, ZirError> {
    compute_all_func_digests(module, interner)
}

/// Computes the α-invariant BLAKE3-256 content address of a [`RegionId`].
///
/// For nested regions inside a function or detached parent region, ancestor
/// parameters and dominating outer definitions are hashed in canonical lexical
/// order so outer captures resolve α-invariantly.
pub fn alpha_hash_region(
    module: &ZirModule,
    region: RegionId,
    interner: &Interner,
) -> Result<Digest, ZirError> {
    if region.index() >= module.regions.len() {
        return Err(ZirError::RegionOutOfBounds {
            region,
            count: module.regions.len(),
        });
    }
    let (func_digests, mut hasher) = compute_all_func_digests_with_hasher(module, interner)?;
    if let Some(digest) = hasher.region_digest(region) {
        return Ok(digest);
    }
    let root = find_detached_root_region(module, region)?;
    let root_digest = hasher.hash_region_tree(root, &func_digests, None, None)?;
    Ok(hasher.region_digest(region).unwrap_or(root_digest))
}

/// Computes a canonical, interning-order-independent `Domain::Cert` BLAKE3-256
/// digest for a [`ZirInjectivityCert`].
///
/// Resolves interned symbol payloads to canonical UTF-8 text and hashes exact
/// integer and rational parameters as canonical little-endian signed bytes.
#[must_use]
pub fn alpha_hash_cert(cert: &ZirInjectivityCert, interner: &Interner) -> Digest {
    hash_cert_canonical(cert, interner)
}

/// Computes α-invariant BLAKE3 digests for every [`ValueId`] across all functions
/// in a validated `module`.
pub(crate) fn compute_module_value_digests(
    module: &ZirModule,
    interner: &Interner,
) -> Result<DenseMap<ValueId, Digest>, ZirError> {
    let (_func_digests, hasher) = compute_all_func_digests_with_hasher(module, interner)?;
    Ok(hasher.into_value_digests())
}

fn compute_all_func_digests(
    module: &ZirModule,
    interner: &Interner,
) -> Result<DenseMap<FuncId, Digest>, ZirError> {
    let (digests, _) = compute_all_func_digests_with_hasher(module, interner)?;
    Ok(digests)
}

fn compute_all_func_digests_with_hasher<'a>(
    module: &'a ZirModule,
    interner: &'a Interner,
) -> Result<(DenseMap<FuncId, Digest>, RegionHasher<'a>), ZirError> {
    let f_count = module.funcs.len();
    let mut digests: DenseMap<FuncId, Digest> = DenseMap::with_capacity(f_count);
    let mut hasher = RegionHasher::new(module, interner);
    if f_count == 0 {
        return Ok((digests, hasher));
    }

    let call_graph = build_call_graph(module)?;
    let sccs = tarjan_scc(&call_graph);
    let mut ranks: DenseMap<FuncId, u32> = DenseMap::new();
    let mut tied_scratch = scc::TiedSccScratch::default();

    for comp in &sccs.components {
        let is_recursive = comp.len() > 1
            || comp
                .first()
                .is_some_and(|&u| call_graph.successors(u).contains(&u));

        if !is_recursive {
            let fid = FuncId(comp[0].0);
            let body = func_body(module, fid)?;
            let d = hasher.hash_region_tree(body, &digests, None, Some(fid))?;
            digests.insert(fid, d);
        } else {
            hash_recursive_scc(
                module,
                interner,
                comp,
                &mut hasher,
                &mut digests,
                &mut ranks,
                &mut tied_scratch,
            )?;
        }
    }
    Ok((digests, hasher))
}

fn hash_recursive_scc(
    module: &ZirModule,
    interner: &Interner,
    comp: &[DsNodeId],
    hasher: &mut RegionHasher<'_>,
    digests: &mut DenseMap<FuncId, Digest>,
    ranks: &mut DenseMap<FuncId, u32>,
    tied_scratch: &mut scc::TiedSccScratch,
) -> Result<(), ZirError> {
    // 1-WL color refinement: self-calls use a dedicated self tag while peer SCC
    // calls use canonical rank classes. When refinement leaves tied peers,
    // rooted canonical peer labeling breaks ties α-invariantly without ever
    // inspecting raw `FuncId`s or independent pure node order.
    for &u in comp {
        ranks.insert(FuncId(u.0), 0);
    }
    let mut round: Vec<(Digest, FuncId, RegionId)> = Vec::with_capacity(comp.len());
    let mut prev_distinct: usize = 1;

    loop {
        round.clear();
        for &u in comp {
            let fid = FuncId(u.0);
            let body = func_body(module, fid)?;
            let d = hasher.hash_region_tree_fresh(body, digests, Some(ranks), Some(fid))?;
            round.push((d, fid, body));
        }
        round.sort_unstable_by_key(|&(d, _, _)| d);

        let mut new_distinct: usize = 0;
        let mut prev_digest: Option<Digest> = None;
        let mut current_rank: u32 = 0;
        for &(d, fid, _) in &round {
            if prev_digest != Some(d) {
                current_rank = u32::try_from(new_distinct).unwrap_or(u32::MAX);
                new_distinct += 1;
                prev_digest = Some(d);
            }
            ranks.insert(fid, current_rank);
        }

        if new_distinct <= prev_distinct {
            if new_distinct < comp.len() {
                scc::canonicalize_tied_scc(
                    module,
                    interner,
                    comp,
                    ranks,
                    hasher,
                    digests,
                    tied_scratch,
                    &mut round,
                )?;
            }
            finalize_scc_digests(&round, hasher, digests)?;
            for &u in comp {
                ranks.remove(FuncId(u.0));
            }
            return Ok(());
        }
        prev_distinct = new_distinct;
    }
}

fn finalize_scc_digests(
    round: &[(Digest, FuncId, RegionId)],
    hasher: &mut RegionHasher<'_>,
    digests: &mut DenseMap<FuncId, Digest>,
) -> Result<(), ZirError> {
    // Mix every sorted member digest into a single α-invariant group digest
    // before finalizing each member, so editing ANY peer body in the SCC
    // changes every member's digest and every downstream caller's digest.
    let mut gh = Hasher::new(Domain::Zir);
    gh.write_tag(TAG_SCC_GROUP);
    gh.write_u64(round.len() as u64);
    for &(d, _, _) in round {
        gh.write_digest(d);
    }
    let group_digest = gh.finish();
    for &(d, fid, _) in round {
        let mut mh = Hasher::new(Domain::Zir);
        mh.write_tag(TAG_SCC_MEMBER);
        mh.write_digest(group_digest);
        mh.write_digest(d);
        digests.insert(fid, mh.finish());
    }
    // Re-hash every member region tree using finalized SCC function digests so
    // per-value digests and nested region digests distinguish recursive calls
    // across distinct SCCs while staying strictly α-invariant.
    for &(_, _, body) in round {
        let _ = hasher.hash_region_tree(body, digests, None, None)?;
    }
    Ok(())
}

pub(crate) fn func_body(module: &ZirModule, fid: FuncId) -> Result<RegionId, ZirError> {
    module
        .funcs
        .get(fid)
        .map(|f| f.body)
        .ok_or(ZirError::FuncOutOfBounds {
            func: fid,
            count: module.funcs.len(),
        })
}

fn build_call_graph(module: &ZirModule) -> Result<DiGraph, ZirError> {
    let f_count = module.funcs.len();
    let mut gb = DiGraphBuilder::with_nodes(f_count);
    let mut seen_stamp = vec![0u32; module.regions.len()];
    let mut work: Vec<RegionId> = Vec::new();

    for (fid, func) in module.funcs.iter_enumerated() {
        let stamp = fid.0.saturating_add(1);
        work.clear();
        work.push(func.body);
        while let Some(rid) = work.pop() {
            let slot = seen_stamp
                .get_mut(rid.index())
                .ok_or(ZirError::RegionOutOfBounds {
                    region: rid,
                    count: module.regions.len(),
                })?;
            if *slot == stamp {
                continue;
            }
            *slot = stamp;
            let reg = module.regions.get(rid).ok_or(ZirError::RegionOutOfBounds {
                region: rid,
                count: module.regions.len(),
            })?;
            for &nid in &reg.nodes {
                let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
                    node: nid,
                    count: module.nodes.len(),
                })?;
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = node.kind
                {
                    if callee.index() >= f_count {
                        return Err(ZirError::FuncOutOfBounds {
                            func: callee,
                            count: f_count,
                        });
                    }
                    gb.add_edge(DsNodeId(fid.0), DsNodeId(callee.0));
                }
                for_each_child_region(module, node.kind, |child, _| {
                    work.push(child);
                    Ok(())
                })?;
            }
        }
    }
    Ok(gb.build())
}

pub(crate) fn is_order_sensitive(module: &ZirModule, nid: NodeId) -> bool {
    let Some(node) = module.nodes.get(nid) else {
        return false;
    };
    if matches!(node.kind, NodeKind::PortCall { .. } | NodeKind::Return) {
        return true;
    }
    module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Impure)
    })
}

pub(crate) fn module_inputs(module: &ZirModule, nid: NodeId) -> Result<&[ValueId], ZirError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    module
        .node_inputs(nid)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "value_pool",
            start: node.inputs.start,
            len: node.inputs.len,
            pool_len: module.value_pool.len(),
        })
}

pub(crate) fn module_outputs(module: &ZirModule, nid: NodeId) -> Result<&[ValueId], ZirError> {
    let node = module.nodes.get(nid).ok_or(ZirError::NodeOutOfBounds {
        node: nid,
        count: module.nodes.len(),
    })?;
    module
        .node_outputs(nid)
        .ok_or(ZirError::PoolRangeOutOfBounds {
            pool: "value_pool",
            start: node.outputs.start,
            len: node.outputs.len,
            pool_len: module.value_pool.len(),
        })
}

pub(crate) fn module_value(module: &ZirModule, vid: ValueId) -> Result<&ValueDef, ZirError> {
    module.values.get(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })
}

pub(crate) fn module_fact(module: &ZirModule, vid: ValueId) -> Result<&EdgeFact, ZirError> {
    module.edge_fact(vid).ok_or(ZirError::ValueOutOfBounds {
        value: vid,
        count: module.values.len(),
    })
}

/// Returns the `idx`-th direct child region of `kind` in `O(1)` time.
pub(crate) fn nth_child_region(module: &ZirModule, kind: NodeKind, idx: usize) -> Option<RegionId> {
    match kind {
        NodeKind::Lambda { body, .. } | NodeKind::Theta { body } => (idx == 0).then_some(body),
        NodeKind::Gamma { branches }
        | NodeKind::ParBool { branches, .. }
        | NodeKind::ParFork { branches, .. }
        | NodeKind::DagSchedule {
            chunks: branches, ..
        } => module.gamma_branches(branches)?.get(idx).copied(),
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => {
            if idx == 0 {
                return Some(body);
            }
            let slice = module.else_arms(arms).unwrap_or(&[]);
            if let Some(arm) = slice.get(idx - 1) {
                Some(arm.handler)
            } else if idx == slice.len() + 1 {
                default_arm
            } else {
                None
            }
        }
        _ => None,
    }
}
