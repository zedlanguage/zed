//! Single-function `O(|func|)` iterative α-invariant region-tree BLAKE3 hasher
//! matching `zed_zir::hash_region` wire tags bit-for-bit.

use zed_ds::{DenseMap, Id};
use zed_hash::{Digest, Domain, FastHashSet, FxHashMap, Hasher};
use zed_intern::Interner;
use zed_zir::hash::{hash_const, hash_edge_fact, hash_prim_op, hash_region_kind};
use zed_zir::{
    ApplyTarget, FuncId, IdSpan, NodeId, NodeKind, PortOp, Purity, RegionId, ValueId, ValueOrigin,
    ZirModule,
};

use super::emit::{collect_kind_children, topo_nodes};

const TAG_REGION: u8 = 0x20;
const TAG_PARAM: u8 = 0x30;
const TAG_NODE: u8 = 0x40;
const TAG_OUTPUT: u8 = 0x50;

/// Reusable scratch state for strictly `O(|func|)` single-function α-hashing.
pub(crate) struct RegionTreeHasher {
    region_depths: DenseMap<RegionId, u32>,
    region_digests: FxHashMap<RegionId, Digest>,
    value_digests: FxHashMap<ValueId, Digest>,
    node_digests: FxHashMap<NodeId, Digest>,
    used_nodes: FastHashSet<NodeId>,
}

impl RegionTreeHasher {
    pub(crate) fn with_regions(region_cap: usize) -> Self {
        Self {
            region_depths: DenseMap::with_capacity(region_cap),
            region_digests: FxHashMap::default(),
            value_digests: FxHashMap::default(),
            node_digests: FxHashMap::default(),
            used_nodes: FastHashSet::default(),
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "hashes one function region tree using precomputed callee digests"
    )]
    pub(crate) fn hash_region_tree(
        &mut self,
        module: &ZirModule,
        root: RegionId,
        region_orders: &[Vec<NodeId>],
        func_digests: &[Digest],
        current_func: FuncId,
        is_self_rec: bool,
        interner: &Interner,
    ) -> Digest {
        self.region_digests.clear();
        self.value_digests.clear();
        self.node_digests.clear();
        let mut stack: Vec<(RegionId, u32, usize)> = Vec::new();
        self.push_frame(module, root, 0, &mut stack, interner);
        let mut child_buf = Vec::new();

        while let Some((rid, depth, cursor)) = stack.last_mut() {
            let (rid, depth) = (*rid, *depth);
            let order = topo_nodes(region_orders, rid);
            if *cursor < order.len() {
                let nid = order[*cursor];
                child_buf.clear();
                collect_kind_children(
                    module,
                    module.nodes.as_slice()[nid.index()].kind,
                    &mut child_buf,
                );
                if let Some(&child) = child_buf
                    .iter()
                    .find(|&&c| !self.region_digests.contains_key(&c))
                {
                    self.push_frame(module, child, depth + 1, &mut stack, interner);
                    continue;
                }
                self.hash_node(
                    module,
                    nid,
                    func_digests,
                    current_func,
                    is_self_rec,
                    interner,
                );
                *cursor += 1;
            } else {
                stack.pop();
                let d = self.finalize_region(module, rid, order, interner);
                self.region_digests.insert(rid, d);
                self.region_depths.remove(rid);
            }
        }
        self.region_digests
            .get(&root)
            .copied()
            .unwrap_or(Digest::ZERO)
    }

    fn push_frame(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        depth: u32,
        stack: &mut Vec<(RegionId, u32, usize)>,
        interner: &Interner,
    ) {
        let reg = &module.regions.as_slice()[rid.index()];
        self.region_depths.insert(rid, depth);
        for (idx, &param_vid) in reg.params.iter().enumerate() {
            let mut h = Hasher::new(Domain::Zir);
            h.write_tag(TAG_PARAM);
            h.write_u32(depth);
            h.write_u32(u32::try_from(idx).unwrap_or(u32::MAX));
            if let Some(fact) = module.edge_fact(param_vid) {
                hash_edge_fact(&mut h, fact, interner, &self.region_depths);
            }
            self.value_digests.insert(param_vid, h.finish());
        }
        stack.push((rid, depth, 0));
    }

    fn hash_node(
        &mut self,
        module: &ZirModule,
        nid: NodeId,
        func_digests: &[Digest],
        current_func: FuncId,
        is_self_rec: bool,
        interner: &Interner,
    ) {
        let node = module.nodes.as_slice()[nid.index()];
        let inputs = module.node_inputs(nid).unwrap_or(&[]);
        let outputs = module.node_outputs(nid).unwrap_or(&[]);
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_NODE);
        self.hash_node_kind(
            &mut h,
            module,
            node.region,
            node.kind,
            func_digests,
            current_func,
            is_self_rec,
            interner,
        );
        h.write_u64(inputs.len() as u64);
        for &inp in inputs {
            let d = self
                .value_digests
                .get(&inp)
                .copied()
                .unwrap_or(Digest::ZERO);
            h.write_digest(d);
        }
        h.write_u64(outputs.len() as u64);
        for &out_vid in outputs {
            if let Some(fact) = module.edge_fact(out_vid) {
                hash_edge_fact(&mut h, fact, interner, &self.region_depths);
            }
        }
        let nd = h.finish();
        self.node_digests.insert(nid, nd);
        for (slot, &out_vid) in outputs.iter().enumerate() {
            let mut vh = Hasher::new(Domain::Zir);
            vh.write_tag(TAG_OUTPUT);
            vh.write_digest(nd);
            vh.write_u32(u32::try_from(slot).unwrap_or(u32::MAX));
            if let Some(fact) = module.edge_fact(out_vid) {
                hash_edge_fact(&mut vh, fact, interner, &self.region_depths);
            }
            self.value_digests.insert(out_vid, vh.finish());
        }
    }

    #[expect(
        clippy::too_many_arguments,
        reason = "mirrors zed_zir::hash_facts::hash_node_kind exact wire tags"
    )]
    fn hash_node_kind(
        &self,
        h: &mut Hasher,
        module: &ZirModule,
        region: RegionId,
        kind: NodeKind,
        func_digests: &[Digest],
        current_func: FuncId,
        is_self_rec: bool,
        interner: &Interner,
    ) {
        match kind {
            NodeKind::Const(cid) => {
                let c = &module.consts.as_slice()[cid.index()];
                h.write_variant(0, |h| hash_const(h, c, interner));
            }
            NodeKind::Prim(op) => h.write_variant(1, |h| hash_prim_op(h, op, interner)),
            NodeKind::Lambda {
                body,
                param_count,
                result_count,
            } => {
                let bd = self.child_digest(body);
                h.write_variant(2, |h| {
                    h.write_digest(bd);
                    h.write_u32(param_count);
                    h.write_u32(result_count);
                });
            }
            NodeKind::Apply {
                target: ApplyTarget::Direct(callee),
            } => {
                if is_self_rec && callee == current_func {
                    h.write_tag(4);
                } else {
                    h.write_variant(3, |h| h.write_digest(func_digests[callee.index()]));
                }
            }
            NodeKind::Apply {
                target: ApplyTarget::Indirect,
            } => h.write_tag(5),
            NodeKind::Gamma { branches }
            | NodeKind::ParFork { branches, .. }
            | NodeKind::DagSchedule {
                chunks: branches, ..
            } => {
                let tag = match kind {
                    NodeKind::Gamma { .. } => 6,
                    NodeKind::ParFork { .. } => 14,
                    _ => 15,
                };
                self.hash_branch_list(h, module, tag, branches);
            }
            NodeKind::Theta { body } => {
                let bd = self.child_digest(body);
                h.write_variant(7, |h| h.write_digest(bd));
            }
            NodeKind::ElseHandle {
                body,
                arms,
                default_arm,
            } => self.hash_else_handle(h, module, interner, body, arms, default_arm),
            NodeKind::PortCall { port, op } => {
                hash_port_call(h, port, op, interner);
            }
            NodeKind::LoadParam { index } => self.hash_load_param(h, module, region, index),
            NodeKind::Return => h.write_tag(11),
            NodeKind::ParBool {
                op,
                full_scan,
                branches,
            } => {
                h.write_tag(13);
                h.write_tag(op.to_tag());
                h.write_bool(full_scan);
                self.hash_branch_list(h, module, 13, branches);
            }
        }
    }

    fn hash_branch_list(
        &self,
        h: &mut Hasher,
        module: &ZirModule,
        tag: u8,
        branches: zed_zir::IdSpan,
    ) {
        let brs = module.gamma_branches(branches).unwrap_or(&[]);
        h.write_tag(tag);
        h.write_u64(brs.len() as u64);
        for &br in brs {
            h.write_digest(self.child_digest(br));
        }
    }

    fn hash_load_param(&self, h: &mut Hasher, module: &ZirModule, region: RegionId, index: u32) {
        let param_vid = module.regions.as_slice()[region.index()].params[index as usize];
        let pd = self
            .value_digests
            .get(&param_vid)
            .copied()
            .unwrap_or(Digest::ZERO);
        h.write_variant(10, |h| {
            h.write_u32(index);
            h.write_digest(pd);
        });
    }

    fn hash_else_handle(
        &self,
        h: &mut Hasher,
        module: &ZirModule,
        interner: &Interner,
        body: RegionId,
        arms: IdSpan,
        default_arm: Option<RegionId>,
    ) {
        let bd = self.child_digest(body);
        let arm_slice = module.else_arms(arms).unwrap_or(&[]);
        let mut sorted_arms: Vec<(&str, Digest)> = Vec::with_capacity(arm_slice.len());
        for arm in arm_slice {
            sorted_arms.push((
                interner.resolve_or_empty(arm.atom),
                self.child_digest(arm.handler),
            ));
        }
        sorted_arms.sort_unstable();
        let def_d = default_arm.map(|def| self.child_digest(def));
        h.write_variant(8, |h| {
            h.write_digest(bd);
            h.write_slice(&sorted_arms, |h, &(atom, hd)| {
                h.write_str(atom);
                h.write_digest(hd);
            });
            h.write_option(def_d.as_ref(), |h, &d| h.write_digest(d));
        });
    }

    fn child_digest(&self, child: RegionId) -> Digest {
        self.region_digests
            .get(&child)
            .copied()
            .unwrap_or(Digest::ZERO)
    }

    fn finalize_region(
        &mut self,
        module: &ZirModule,
        rid: RegionId,
        order: &[NodeId],
        interner: &Interner,
    ) -> Digest {
        let reg = &module.regions.as_slice()[rid.index()];
        let mut h = Hasher::new(Domain::Zir);
        h.write_tag(TAG_REGION);
        hash_region_kind(&mut h, reg.kind);
        h.write_u64(reg.params.len() as u64);
        for &param in &reg.params {
            if let Some(fact) = module.edge_fact(param) {
                hash_edge_fact(&mut h, fact, interner, &self.region_depths);
            }
        }
        h.write_u64(reg.results.len() as u64);
        for &res in &reg.results {
            let d = self
                .value_digests
                .get(&res)
                .copied()
                .unwrap_or(Digest::ZERO);
            h.write_digest(d);
        }
        self.hash_effects_and_unreached(&mut h, module, rid, order);
        h.finish()
    }

    fn hash_effects_and_unreached(
        &mut self,
        h: &mut Hasher,
        module: &ZirModule,
        rid: RegionId,
        order: &[NodeId],
    ) {
        let reg = &module.regions.as_slice()[rid.index()];
        self.used_nodes.clear();
        let mut work = reg.results.clone();
        let mut effect_hashes = Vec::new();
        for &nid in order {
            if is_order_sensitive(module, nid) {
                if let Some(&nd) = self.node_digests.get(&nid) {
                    effect_hashes.push(nd);
                }
                self.used_nodes.insert(nid);
                work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
            }
        }
        while let Some(vid) = work.pop() {
            let def = module.values.as_slice()[vid.index()];
            if def.region == rid
                && let ValueOrigin::NodeOutput { node: nid, .. } = def.origin
                && self.used_nodes.insert(nid)
            {
                work.extend_from_slice(module.node_inputs(nid).unwrap_or(&[]));
            }
        }
        h.write_slice(&effect_hashes, |h, &d| h.write_digest(d));
        let mut unreached = Vec::new();
        for &nid in order {
            if !self.used_nodes.contains(&nid)
                && let Some(&nd) = self.node_digests.get(&nid)
            {
                unreached.push(nd);
            }
        }
        unreached.sort_unstable();
        h.write_slice(&unreached, |h, &d| h.write_digest(d));
    }
}

fn hash_port_call(h: &mut Hasher, port: zed_intern::SymId, op: PortOp, interner: &Interner) {
    h.write_variant(9, |h| {
        h.write_str(interner.resolve_or_empty(port));
        h.write_tag(match op {
            PortOp::Read => 0,
            PortOp::Push => 1,
            PortOp::Sync => 2,
        });
    });
}

fn is_order_sensitive(module: &ZirModule, nid: NodeId) -> bool {
    let kind = module.nodes.as_slice()[nid.index()].kind;
    if matches!(kind, NodeKind::PortCall { .. } | NodeKind::Return) {
        return true;
    }
    module.node_outputs(nid).unwrap_or(&[]).iter().any(|&v| {
        module
            .edge_fact(v)
            .is_some_and(|f| f.purity == Purity::Impure)
    })
}
