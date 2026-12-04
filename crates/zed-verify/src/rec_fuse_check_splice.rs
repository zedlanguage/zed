//! Incremental single-function RVSDG arena splicing and `O(log F)` Fenwick prefix
//! sums for canonical compacted [`NodeId`] coordinates (`R4-02b`).

use zed_ds::Id;
use zed_zir::rc_liveness::analyze_liveness;
use zed_zir::{
    AliasClass, ConstId, ElseArm, FuncId, IdSpan, KeyPath, KeyStep, Node, NodeId, NodeKind, Region,
    RegionId, ValueDef, ValueId, ValueKeyPath, ValueOrigin, ZirError, ZirModule,
};

use super::emit::{
    VerifyCloneScratch, VerifyEmitter, attach_func_metadata, clone_region_iterative,
    collect_kind_children, finish_remapped_aliases,
};

/// 1-indexed binary indexed tree over per-function live node counts (`O(log F)`).
#[derive(Clone, Debug)]
pub struct FuncNodeFenwick {
    counts: Vec<usize>,
    tree: Vec<u64>,
}

impl FuncNodeFenwick {
    /// Builds a Fenwick tree over `counts` in `O(F)` time.
    #[must_use]
    pub fn new(counts: Vec<usize>) -> Self {
        let n = counts.len();
        let mut tree = vec![0u64; n + 1];
        for (i, &c) in counts.iter().enumerate() {
            let mut j = i + 1;
            let delta = c as u64;
            while j <= n {
                tree[j] = tree[j].wrapping_add(delta);
                j += j.isolate_lowest_one();
            }
        }
        Self { counts, tree }
    }

    /// Returns the sum of live node counts across functions `0..func_idx` in `O(log F)`.
    #[must_use]
    pub fn prefix_sum(&self, func_idx: usize) -> u64 {
        let mut sum = 0u64;
        let mut i = func_idx.min(self.counts.len());
        while i > 0 {
            sum = sum.wrapping_add(self.tree[i]);
            i &= i - 1;
        }
        sum
    }

    /// Updates function `func_idx`'s live node count to `new_count` in `O(log F)`.
    pub fn set(&mut self, func_idx: usize, new_count: usize) {
        if func_idx >= self.counts.len() {
            return;
        }
        let old = self.counts[func_idx] as u64;
        let next = new_count as u64;
        self.counts[func_idx] = new_count;
        let delta = next.wrapping_sub(old);
        let n = self.counts.len();
        let mut i = func_idx + 1;
        while i <= n {
            self.tree[i] = self.tree[i].wrapping_add(delta);
            i += i.isolate_lowest_one();
        }
    }
}

/// Counts live nodes owned by each function in `module` in `O(V + E)` time.
#[must_use]
pub fn compute_func_node_counts(module: &ZirModule) -> Vec<usize> {
    let mut counts = Vec::with_capacity(module.funcs.len());
    let (mut stack, mut child_buf) = (Vec::new(), Vec::new());
    for (_, func) in module.funcs.iter_enumerated() {
        let mut n = 0usize;
        stack.clear();
        stack.push(func.body);
        while let Some(rid) = stack.pop() {
            let reg = &module.regions.as_slice()[rid.index()];
            n += reg.nodes.len();
            for &nid in &reg.nodes {
                child_buf.clear();
                collect_kind_children(
                    module,
                    module.nodes.as_slice()[nid.index()].kind,
                    &mut child_buf,
                );
                stack.extend_from_slice(&child_buf);
            }
        }
        counts.push(n);
    }
    counts
}

/// Extracts per-region topological schedules (`region_orders[rid.index()]`) in `O(V + E)`.
pub fn compute_module_region_orders(module: &ZirModule) -> Result<Vec<Vec<NodeId>>, ZirError> {
    let liv = analyze_liveness(module)?;
    let mut orders = vec![Vec::new(); module.regions.len()];
    for (rid, _) in module.regions.iter_enumerated() {
        if let Some(rl) = liv.region(rid) {
            orders[rid.index()] = rl.node_order.clone();
        }
    }
    Ok(orders)
}

/// Mutable incremental index state maintained across `O(|patch| + log F)` splices.
pub struct SpliceIndexState<'a> {
    /// Per-region topological node orders.
    pub region_orders: &'a mut Vec<Vec<NodeId>>,
    /// Per-value live use counts.
    pub use_counts: &'a mut Vec<u32>,
    /// `NodeId -> index in module.remaps` for live remap entries.
    pub remap_index: &'a mut Vec<Option<usize>>,
    /// `ValueId -> index in module.keypaths` for live keypath entries.
    pub keypath_index: &'a mut Vec<Option<usize>>,
    /// Per-region flag indicating whether any value in the region carries a keypath.
    pub keypath_regions: &'a mut Vec<bool>,
}

struct ArenaOffsets {
    r: u32,
    n: u32,
    v: u32,
    c: u32,
    vp: u32,
    rp: u32,
    ep: u32,
}

/// Splices single-function `patch` into `current`, replacing `caller_func`'s body
/// in strictly `O(|old_func| + |patch|)` time without touching any other function.
///
/// Returns the new live node count of `caller_func`.
pub fn splice_func_patch(
    current: &mut ZirModule,
    caller_func: FuncId,
    old_body: RegionId,
    patch: ZirModule,
    idx: &mut SpliceIndexState<'_>,
) -> Result<usize, ZirError> {
    let patch_orders = compute_module_region_orders(&patch)?;
    clear_dead_func_metadata(current, old_body, idx.remap_index, idx.keypath_index);

    let off = ArenaOffsets {
        r: current.regions.len() as u32,
        n: current.nodes.len() as u32,
        v: current.values.len() as u32,
        c: current.consts.len() as u32,
        vp: current.value_pool.len() as u32,
        rp: current.region_pool.len() as u32,
        ep: current.else_arm_pool.len() as u32,
    };
    let patch_nodes = patch.nodes.len();
    let patch_body = patch.funcs.as_slice()[0].body;
    append_patch_arenas(current, patch, &patch_orders, &off, idx);
    if let Some(fdef) = current.funcs.get_mut(caller_func) {
        fdef.body = RegionId(off.r + patch_body.0);
    }
    Ok(patch_nodes)
}

fn clear_dead_func_metadata(
    module: &ZirModule,
    old_body: RegionId,
    remap_index: &mut [Option<usize>],
    keypath_index: &mut [Option<usize>],
) {
    let mut stack = vec![old_body];
    let mut child_buf = Vec::new();
    while let Some(rid) = stack.pop() {
        let reg = &module.regions.as_slice()[rid.index()];
        for &pv in &reg.params {
            if let Some(slot) = keypath_index.get_mut(pv.index()) {
                *slot = None;
            }
        }
        for &nid in &reg.nodes {
            if let Some(slot) = remap_index.get_mut(nid.index()) {
                *slot = None;
            }
            for &ov in module.node_outputs(nid).unwrap_or(&[]) {
                if let Some(slot) = keypath_index.get_mut(ov.index()) {
                    *slot = None;
                }
            }
            child_buf.clear();
            collect_kind_children(
                module,
                module.nodes.as_slice()[nid.index()].kind,
                &mut child_buf,
            );
            stack.extend_from_slice(&child_buf);
        }
    }
}

fn append_patch_arenas(
    current: &mut ZirModule,
    patch: ZirModule,
    patch_orders: &[Vec<NodeId>],
    off: &ArenaOffsets,
    idx: &mut SpliceIndexState<'_>,
) {
    for (_, cv) in patch.consts.iter_enumerated() {
        current.consts.push(cv.clone());
    }
    current
        .value_pool
        .extend(patch.value_pool.iter().map(|&v| ValueId(off.v + v.0)));
    current
        .region_pool
        .extend(patch.region_pool.iter().map(|&r| RegionId(off.r + r.0)));
    current
        .else_arm_pool
        .extend(patch.else_arm_pool.iter().map(|a| ElseArm {
            atom: a.atom,
            handler: RegionId(off.r + a.handler.0),
        }));

    idx.use_counts
        .resize(current.values.len() + patch.values.len(), 0);
    idx.remap_index
        .resize(current.nodes.len() + patch.nodes.len(), None);
    idx.keypath_index
        .resize(current.values.len() + patch.values.len(), None);
    idx.keypath_regions
        .resize(current.regions.len() + patch.regions.len(), false);

    append_patch_regions_nodes(current, &patch, patch_orders, off, idx);
    append_patch_values_meta(current, patch, off, idx);
}

fn append_patch_regions_nodes(
    current: &mut ZirModule,
    patch: &ZirModule,
    patch_orders: &[Vec<NodeId>],
    off: &ArenaOffsets,
    idx: &mut SpliceIndexState<'_>,
) {
    for (rid, reg) in patch.regions.iter_enumerated() {
        let shifted = Region {
            kind: reg.kind,
            params: reg.params.iter().map(|&v| ValueId(off.v + v.0)).collect(),
            nodes: reg.nodes.iter().map(|&n| NodeId(off.n + n.0)).collect(),
            results: reg.results.iter().map(|&v| ValueId(off.v + v.0)).collect(),
        };
        for &rv in &shifted.results {
            idx.use_counts[rv.index()] = idx.use_counts[rv.index()].saturating_add(1);
        }
        current.regions.push(shifted);
        idx.region_orders.push(
            patch_orders[rid.index()]
                .iter()
                .map(|&n| NodeId(off.n + n.0))
                .collect(),
        );
    }
    for (nid, node) in patch.nodes.iter_enumerated() {
        let shifted = Node {
            region: RegionId(off.r + node.region.0),
            kind: shift_node_kind(node.kind, off),
            inputs: IdSpan::new(off.vp + node.inputs.start, node.inputs.len),
            outputs: IdSpan::new(off.vp + node.outputs.start, node.outputs.len),
        };
        for &iv in patch.node_inputs(nid).unwrap_or(&[]) {
            let sv = (off.v + iv.0) as usize;
            idx.use_counts[sv] = idx.use_counts[sv].saturating_add(1);
        }
        current.nodes.push(shifted);
    }
    current.node_spans.extend_from_slice(&patch.node_spans);
}

fn append_patch_values_meta(
    current: &mut ZirModule,
    patch: ZirModule,
    off: &ArenaOffsets,
    idx: &mut SpliceIndexState<'_>,
) {
    for (_, vd) in patch.values.iter_enumerated() {
        let origin = match vd.origin {
            ValueOrigin::RegionParam { region, index } => ValueOrigin::RegionParam {
                region: RegionId(off.r + region.0),
                index,
            },
            ValueOrigin::NodeOutput { node, index } => ValueOrigin::NodeOutput {
                node: NodeId(off.n + node.0),
                index,
            },
        };
        current.values.push(ValueDef {
            region: RegionId(off.r + vd.region.0),
            origin,
            name: vd.name,
        });
    }
    for mut ef in patch.edge_facts {
        if let AliasClass::Region(r) = ef.alias {
            ef.alias = AliasClass::Region(RegionId(off.r + r.0));
        }
        current.edge_facts.push(ef);
    }
    for mut info in patch.remaps {
        info.node = NodeId(off.n + info.node.0);
        let r_idx = current.remaps.len();
        idx.remap_index[info.node.index()] = Some(r_idx);
        current.remaps.push(info);
    }
    for kp in patch.keypaths {
        let shifted = shift_keypath(kp, off.v);
        tally_keypath_uses(&shifted, idx.use_counts);
        let v_reg = current.values.as_slice()[shifted.value.index()].region;
        idx.keypath_regions[v_reg.index()] = true;
        let k_idx = current.keypaths.len();
        idx.keypath_index[shifted.value.index()] = Some(k_idx);
        current.keypaths.push(shifted);
    }
}

const fn shift_node_kind(kind: NodeKind, off: &ArenaOffsets) -> NodeKind {
    match kind {
        NodeKind::Const(c) => NodeKind::Const(ConstId(off.c + c.0)),
        NodeKind::Lambda {
            body,
            param_count,
            result_count,
        } => NodeKind::Lambda {
            body: RegionId(off.r + body.0),
            param_count,
            result_count,
        },
        NodeKind::Gamma { branches } => NodeKind::Gamma {
            branches: IdSpan::new(off.rp + branches.start, branches.len),
        },
        NodeKind::Theta { body } => NodeKind::Theta {
            body: RegionId(off.r + body.0),
        },
        NodeKind::ElseHandle {
            body,
            arms,
            default_arm,
        } => NodeKind::ElseHandle {
            body: RegionId(off.r + body.0),
            arms: IdSpan::new(off.ep + arms.start, arms.len),
            default_arm: match default_arm {
                Some(d) => Some(RegionId(off.r + d.0)),
                None => None,
            },
        },
        other => other,
    }
}

fn shift_keypath(kp: ValueKeyPath, base_v: u32) -> ValueKeyPath {
    let steps: Vec<KeyStep> = kp
        .keypath
        .as_slice()
        .iter()
        .map(|step| match step {
            KeyStep::DynamicKey(dv) => KeyStep::DynamicKey(ValueId(base_v + dv.0)),
            other => other.clone(),
        })
        .collect();
    ValueKeyPath {
        value: ValueId(base_v + kp.value.0),
        source: kp.source.map(|s| ValueId(base_v + s.0)),
        transform: kp.transform,
        keypath: KeyPath::from_steps(steps),
        origin: kp.origin,
    }
}

/// Counts every reference to each [`ValueId`] across all node inputs, region results,
/// and `module.keypaths` (`O(V + E)`).
pub(crate) fn compute_value_use_counts(module: &ZirModule) -> Vec<u32> {
    let mut counts = vec![0u32; module.values.len()];
    for (_, reg) in module.regions.iter_enumerated() {
        for &rv in &reg.results {
            counts[rv.index()] = counts[rv.index()].saturating_add(1);
        }
    }
    for (nid, _) in module.nodes.iter_enumerated() {
        for &iv in module.node_inputs(nid).unwrap_or(&[]) {
            counts[iv.index()] = counts[iv.index()].saturating_add(1);
        }
    }
    for kp in &module.keypaths {
        tally_keypath_uses(kp, &mut counts);
    }
    counts
}

/// Builds `O(1)` lookup indices for remaps, keypaths, and keypath-bearing regions.
pub(crate) fn compute_metadata_indices(
    module: &ZirModule,
) -> (Vec<Option<usize>>, Vec<Option<usize>>, Vec<bool>) {
    let mut remap_index = vec![None; module.nodes.len()];
    for (idx, info) in module.remaps.iter().enumerate() {
        remap_index[info.node.index()] = Some(idx);
    }
    let mut keypath_index = vec![None; module.values.len()];
    let mut keypath_regions = vec![false; module.regions.len()];
    for (idx, kp) in module.keypaths.iter().enumerate() {
        keypath_index[kp.value.index()] = Some(idx);
        keypath_regions[module.values.as_slice()[kp.value.index()].region.index()] = true;
    }
    (remap_index, keypath_index, keypath_regions)
}

/// Extracts a standalone 1-function [`ZirModule`] containing only live function `fid`
/// (with its live remaps and keypaths) in `O(|fid|)` time.
pub(crate) fn extract_leaf_func_module(
    module: &ZirModule,
    fid: FuncId,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
) -> Result<ZirModule, ZirError> {
    let mut e = VerifyEmitter::new();
    let mut scratch = VerifyCloneScratch::new();
    let func = &module.funcs.as_slice()[fid.index()];
    clone_func_into_emitter(module, region_orders, func, &mut e, &mut scratch);
    attach_func_metadata(
        module,
        func.body,
        &mut e,
        &scratch,
        remap_index,
        keypath_index,
        None,
    );
    finish_remapped_aliases(e, &scratch)
}

/// Compacts all live functions in `module` into a dead-region-free [`ZirModule`]
/// in strictly `O(V + E)` time (preserving all live remaps, keypaths, and region aliases).
pub fn compact_live_module(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    remap_index: &[Option<usize>],
    keypath_index: &[Option<usize>],
) -> Result<ZirModule, ZirError> {
    let (mut e, mut scratch) = (VerifyEmitter::new(), VerifyCloneScratch::new());
    for (fid, func) in module.funcs.iter_enumerated() {
        let new_fid = clone_func_into_emitter(module, region_orders, func, &mut e, &mut scratch);
        if module.entry == Some(fid) {
            e.set_entry(new_fid);
        }
        attach_func_metadata(
            module,
            func.body,
            &mut e,
            &scratch,
            remap_index,
            keypath_index,
            None,
        );
    }
    finish_remapped_aliases(e, &scratch)
}

fn clone_func_into_emitter(
    module: &ZirModule,
    region_orders: &[Vec<NodeId>],
    func: &zed_zir::FuncDef,
    e: &mut VerifyEmitter,
    scratch: &mut VerifyCloneScratch,
) -> FuncId {
    let orig_reg = &module.regions.as_slice()[func.body.index()];
    let specs: Vec<zed_zir::ParamSpec> = orig_reg
        .params
        .iter()
        .map(|&pv| zed_zir::ParamSpec::new(module.edge_fact(pv).cloned().unwrap_or_default()))
        .collect();
    let (nfid, nbody, nps) = e.begin_function(func.name, &specs, func.exported, func.span);
    scratch.rmap.insert(func.body, nbody);
    for (&op, &np) in orig_reg.params.iter().zip(nps.iter()) {
        scratch.vmap.insert(op, np);
    }
    clone_region_iterative(module, region_orders, e, func.body, nbody, scratch);
    nfid
}

fn tally_keypath_uses(kp: &ValueKeyPath, use_counts: &mut [u32]) {
    use_counts[kp.value.index()] = use_counts[kp.value.index()].saturating_add(1);
    if let Some(src) = kp.source {
        use_counts[src.index()] = use_counts[src.index()].saturating_add(1);
    }
    for step in kp.keypath.as_slice() {
        if let Some(dv) = step.dynamic_value() {
            use_counts[dv.index()] = use_counts[dv.index()].saturating_add(1);
        }
    }
}
