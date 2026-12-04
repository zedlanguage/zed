//! Incremental `O(|changed_func| + log F)` α-invariant BLAKE3 module hasher
//! backed by [`zed_zir::hash::FuncDigestTrie`].

use std::collections::BTreeSet;

use zed_ds::{DiGraphBuilder, Id, NodeId as DsNodeId, tarjan_scc};
use zed_hash::{Digest, Domain, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{FuncDigestTrie, combine_module_digest_with_trie};
use zed_zir::{
    ApplyTarget, FuncId, NodeId, NodeKind, RegionId, ZirError, ZirModule, alpha_hash_func,
    alpha_hash_module,
};

use super::emit::collect_kind_children;
use super::hash_region::RegionTreeHasher;
use super::splice::{compact_live_module, extract_leaf_func_module};

const TAG_SCC_GROUP: u8 = 0x11;
const TAG_SCC_MEMBER: u8 = 0x12;

/// Incremental α-invariant module hasher updating one rewritten function in
/// `O(|changed_func| + log F)` time using [`FuncDigestTrie`].
pub struct RecFuseModuleHasher {
    incremental_active: bool,
    func_digests: Vec<Digest>,
    trie: FuncDigestTrie,
    rev_callers: Vec<Vec<FuncId>>,
    topo_rank: Vec<usize>,
    region_hasher: RegionTreeHasher,
}

impl RecFuseModuleHasher {
    /// Initializes incremental α-invariant hashing over `before`, cross-checking
    /// the resulting root digest against `expected_before_digest`.
    pub fn new(
        before: &ZirModule,
        region_orders: &[Vec<NodeId>],
        remap_index: &[Option<usize>],
        keypath_index: &[Option<usize>],
        expected_before_digest: Digest,
        interner: &Interner,
    ) -> Result<Self, ZirError> {
        let fcount = before.funcs.len();
        let (call_graph, rev_callers) = build_call_graph_and_rev(before);
        let sccs = tarjan_scc(&call_graph);
        let (topo_rank, has_multi_scc) = index_scc_ranks(fcount, &sccs.components);
        let mut this = Self {
            incremental_active: false,
            func_digests: vec![Digest::from_bytes([0u8; 32]); fcount],
            trie: FuncDigestTrie::with_capacity(fcount),
            rev_callers,
            topo_rank,
            region_hasher: RegionTreeHasher::with_regions(before.regions.len()),
        };
        if has_multi_scc {
            return Ok(this);
        }
        for comp in &sccs.components {
            let fid = FuncId(comp[0].0);
            let Some(d) = this.hash_one_func(
                before,
                fid,
                region_orders,
                remap_index,
                keypath_index,
                interner,
            )?
            else {
                return Ok(this);
            };
            this.func_digests[fid.index()] = d;
        }
        let entries = before
            .funcs
            .iter_enumerated()
            .map(|(fid, f)| (f.exported, this.func_digests[fid.index()]));
        this.trie = FuncDigestTrie::from_entries(entries);
        if this.current_module_digest(before) == expected_before_digest {
            this.incremental_active = true;
        }
        Ok(this)
    }

    /// Recomputes the exact α-invariant module digest after `changed_fid` was rewritten.
    pub fn update_func(
        &mut self,
        module: &ZirModule,
        region_orders: &[Vec<NodeId>],
        remap_index: &[Option<usize>],
        keypath_index: &[Option<usize>],
        changed_fid: FuncId,
        interner: &Interner,
    ) -> Result<Digest, ZirError> {
        if !self.incremental_active {
            return fallback_compacted_hash(
                module,
                region_orders,
                remap_index,
                keypath_index,
                interner,
            );
        }
        let mut queue: BTreeSet<(usize, FuncId)> = BTreeSet::new();
        queue.insert((self.topo_rank[changed_fid.index()], changed_fid));
        while let Some((_, fid)) = queue.pop_first() {
            let Some(new_d) = self.hash_one_func(
                module,
                fid,
                region_orders,
                remap_index,
                keypath_index,
                interner,
            )?
            else {
                self.incremental_active = false;
                return fallback_compacted_hash(
                    module,
                    region_orders,
                    remap_index,
                    keypath_index,
                    interner,
                );
            };
            let old_d = self.func_digests[fid.index()];
            if new_d != old_d {
                let exported = module.funcs.as_slice()[fid.index()].exported;
                let _ = self.trie.remove(exported, old_d);
                self.trie.insert(exported, new_d);
                self.func_digests[fid.index()] = new_d;
                for &caller in &self.rev_callers[fid.index()] {
                    queue.insert((self.topo_rank[caller.index()], caller));
                }
            }
        }
        Ok(self.current_module_digest(module))
    }

    fn current_module_digest(&self, module: &ZirModule) -> Digest {
        let entry_digest = module.entry.map(|fid| self.func_digests[fid.index()]);
        combine_module_digest_with_trie(entry_digest, self.trie.root_digest())
    }

    fn hash_one_func(
        &mut self,
        module: &ZirModule,
        fid: FuncId,
        region_orders: &[Vec<NodeId>],
        remap_index: &[Option<usize>],
        keypath_index: &[Option<usize>],
        interner: &Interner,
    ) -> Result<Option<Digest>, ZirError> {
        let body = module.funcs.as_slice()[fid.index()].body;
        let props = inspect_func_props(module, fid, body, remap_index, keypath_index);
        if props.has_meta {
            if props.has_other_direct_call {
                return Ok(None);
            }
            let mini =
                extract_leaf_func_module(module, fid, region_orders, remap_index, keypath_index)?;
            return Ok(Some(alpha_hash_func(&mini, FuncId(0), interner)?));
        }
        let raw = self.region_hasher.hash_region_tree(
            module,
            body,
            region_orders,
            &self.func_digests,
            fid,
            props.is_self_rec,
            interner,
        );
        Ok(Some(if props.is_self_rec {
            wrap_self_scc_digest(raw)
        } else {
            raw
        }))
    }
}

fn wrap_self_scc_digest(raw: Digest) -> Digest {
    let mut gh = Hasher::new(Domain::Zir);
    gh.write_tag(TAG_SCC_GROUP);
    gh.write_u64(1);
    gh.write_digest(raw);
    let group_digest = gh.finish();
    let mut mh = Hasher::new(Domain::Zir);
    mh.write_tag(TAG_SCC_MEMBER);
    mh.write_digest(group_digest);
    mh.write_digest(raw);
    mh.finish()
}

fn index_scc_ranks(fcount: usize, comps: &[Vec<DsNodeId>]) -> (Vec<usize>, bool) {
    let mut topo_rank = vec![0usize; fcount];
    let mut has_multi_scc = false;
    for (rank, comp) in comps.iter().enumerate() {
        if comp.len() > 1 {
            has_multi_scc = true;
        }
        for &u in comp {
            topo_rank[u.index()] = rank;
        }
    }
    (topo_rank, has_multi_scc)
}

struct FuncProps {
    is_self_rec: bool,
    has_other_direct_call: bool,
    has_meta: bool,
}

fn inspect_func_props(
    module: &ZirModule,
    fid: FuncId,
    body: RegionId,
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
) -> FuncProps {
    let mut props = FuncProps {
        is_self_rec: false,
        has_other_direct_call: false,
        has_meta: false,
    };
    let mut stack = vec![body];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        if reg
            .params
            .iter()
            .any(|&pv| keypath_index.get(pv.index()).copied().flatten().is_some())
        {
            props.has_meta = true;
        }
        for &nid in &reg.nodes {
            if remap_index.get(nid.index()).copied().flatten().is_some()
                || module
                    .node_outputs(nid)
                    .unwrap_or(&[])
                    .iter()
                    .any(|&ov| keypath_index.get(ov.index()).copied().flatten().is_some())
            {
                props.has_meta = true;
            }
            let kind = module.nodes.as_slice()[nid.index()].kind;
            if let NodeKind::Apply {
                target: ApplyTarget::Direct(c),
            } = kind
            {
                if c == fid {
                    props.is_self_rec = true;
                } else {
                    props.has_other_direct_call = true;
                }
            }
            child_buf.clear();
            collect_kind_children(module, kind, &mut child_buf);
            stack.extend_from_slice(&child_buf);
        }
    }
    props
}

fn build_call_graph_and_rev(module: &ZirModule) -> (zed_ds::DiGraph, Vec<Vec<FuncId>>) {
    let fcount = module.funcs.len();
    let mut gb = DiGraphBuilder::with_nodes(fcount);
    let mut rev_callers = vec![Vec::new(); fcount];
    let mut stack = Vec::new();
    let mut child_buf = Vec::new();
    for (fid, func) in module.funcs.iter_enumerated() {
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            for &nid in &module.regions.as_slice()[rid.index()].nodes {
                let kind = module.nodes.as_slice()[nid.index()].kind;
                if let NodeKind::Apply {
                    target: ApplyTarget::Direct(callee),
                } = kind
                {
                    gb.add_edge(DsNodeId(fid.0), DsNodeId(callee.0));
                    if callee != fid {
                        rev_callers[callee.index()].push(fid);
                    }
                }
                child_buf.clear();
                collect_kind_children(module, kind, &mut child_buf);
                stack.extend_from_slice(&child_buf);
            }
        }
    }
    (gb.build(), rev_callers)
}

fn fallback_compacted_hash(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
    interner: &Interner,
) -> Result<Digest, ZirError> {
    let compact = compact_live_module(module, region_orders, remap_index, keypath_index)?;
    alpha_hash_module(&compact, interner)
}
